import os, datetime, time, requests, threading, hmac, secrets
from flask import Flask, request, redirect, render_template_string, jsonify, session as web_session
from SmartApi.smartConnect import SmartConnect
from SmartApi.smartWebSocketV2 import SmartWebSocketV2
import pyotp
import logging

# ═══════════════════════════════════════════════════════
#  NIFTY VWAP + 9-EMA PULLBACK/REJECTION SCALPER  v1.0
#  ─────────────────────────────────────────────────────
#  STRATEGY — on 3-minute NIFTY SPOT candles:
#
#   BULLISH (CE bias):
#     1. Context:  spot close is ABOVE VWAP
#     2. Setup:    a candle's LOW touches/dips to the 9-EMA while that
#                  context holds ("pullback")
#     3. Trigger:  the NEXT closed candle is GREEN and closes back ABOVE
#                  the 9-EMA (still above VWAP) → CE bias fires
#     4. Filter:   skipped if RSI(14) >= 65 (overbought / exhaustion)
#
#   BEARISH (PE bias): mirror image below VWAP, skip if RSI(14) <= 35.
#
#  Target/SL: the plan specifies +10-15 / -5-7 NIFTY *index* points, and
#  that's exactly what's tracked here — trade_manager watches the live
#  NIFTY SPOT price against an index-point target/SL (SL anchored to the
#  trigger candle's low/high, same as the plan), while the option itself
#  is what's actually bought/sold and what P&L is booked on. The trailing
#  logic (breakeven, trail offset, tightened trail) is unchanged in
#  structure — it just ratchets against spot points instead of premium
#  points now. Adjust TARGET_POINTS / SL_POINTS for a different value
#  inside the 10-15 / 5-7 bands.
#
#  ⚠️ Trades real capital via a live broker API. Test in
#  PAPER_MODE first. Nothing here is investment advice.
#
#  NOTE: the API_KEY / CLIENT_ID / MPIN / TOTP_SECRET below are plaintext
#  credentials for a LIVE broker account. Strongly recommended to move
#  these to environment variables (os.environ) instead of hardcoding.
# ═══════════════════════════════════════════════════════

app = Flask(__name__)

# ─── Dashboard PIN lock ──────────────────────────────────────────
# Set DASHBOARD_PIN env var, or change the default below (4 digits).
DASHBOARD_PIN   = os.environ.get("DASHBOARD_PIN")
PIN_MAX_TRIES   = 5          # wrong attempts before lockout
PIN_LOCKOUT_SEC = 60         # lockout duration
IDLE_TIMEOUT_SEC = 300       # auto-lock after 5 min with no mouse/scroll/keys/touch
app.secret_key  = secrets.token_hex(32)   # new key each restart → PIN asked again after restart
# Own cookie name so this bot and your other bots on the same IP don't log each other out
app.config["SESSION_COOKIE_NAME"] = "vwap_ema9_bot_session"
pin_fails       = {"count": 0, "until": 0.0}

if not (DASHBOARD_PIN.isdigit() and len(DASHBOARD_PIN) == 4):
    raise SystemExit("DASHBOARD_PIN must be exactly 4 digits")

# ─── Global State ───────────────────────────────────────
WATCHLIST        = []
bot_running      = False
logs             = []
trade_history    = []
daily_pnl        = 0.0
active_position  = False
cooldown_until   = None
tokens           = []
symbol_map       = {}
token_cache      = {}
ltp_data         = {}
candles          = {}          # 3-min candles, keyed by token
nifty_spot       = None
atm_strike       = None
trades_today     = 0
vwap_data        = {}

CANDLE_MINUTES = 3   # size of each candle, in minutes (strategy spec: 3-min)

# ── Strategy signal state ────────────────────────────────
pa_last_signal_ce       = None   # {"pattern": str, "bucket": int}
pa_last_signal_pe       = None
pa_inside_pending        = False   # True whenever EITHER pullback below is pending (dashboard flag)
pa_pullback_bull         = False   # bullish pullback recorded, waiting for rejection candle
pa_pullback_bear         = False   # bearish pullback recorded, waiting for rejection candle
pa_inside_mother_high    = None    # most recent bearish trigger-candle high (SL reference)
pa_inside_mother_low     = None    # most recent bullish trigger-candle low  (SL reference)
pa_last_pattern_bucket   = None    # ensures signal check runs once per closed candle
pa_ema20_trend           = None    # "UP"/"DOWN"/"FLAT" — VWAP context (spot vs VWAP), for dashboard
pa_last_atr              = None    # repurposed: holds latest spot RSI(14), for dashboard

# ── Strategy tuning ───────────────────────────────────────
EMA_PERIOD            = 9
RSI_PERIOD            = 14
RSI_OVERBOUGHT        = 65
RSI_OVERSOLD          = 35
SIGNAL_VALID_CANDLES  = 2      # a fired signal stays tradeable for this many closed candles
ENABLE_RSI_FILTER     = True   # skip bullish rejection if RSI>=65, bearish if RSI<=35

# ── Target/SL — tracked on the live NIFTY SPOT price (see header note) ───
TARGET_POINTS = 10.0  # NIFTY index points from entry spot
SL_POINTS     = 5.0   # NIFTY index points from entry spot
TRAIL_POINTS  = 2.0   # after target hit, SL trails this many NIFTY points behind spot

# ─── Config ─────────────────────────────────────────────
API_KEY     = os.environ.get("API_KEY")
CLIENT_ID   = os.environ.get("CLIENT_ID")
MPIN        = os.environ.get("MPIN")
TOTP_SECRET = os.environ.get("TOTP_SECRET")

LOT_SIZE    = 65
CAPITAL     = 100000
expiry_date = "13OCT26"   # ← update each week

# ── Premium filters ──────────────────────────────────────
MIN_PREMIUM        = 30
MAX_PREMIUM        = 100
MIN_PREMIUM_EXPIRY = 30
MAX_PREMIUM_EXPIRY = 80

MAX_DAILY_LOSS   = -3000
MAX_DAILY_PROFIT = 8000
MAX_TRADES_DAY   = 8
COOLDOWN_MINS    = 3
OTM_LEVELS       = 10
STRIKE_STEP      = 50

TRADE_WINDOW_START = datetime.time(9, 45)
TRADE_WINDOW_END   = datetime.time(15, 15)
EOD_EXIT            = datetime.time(15, 15)

PAPER_MODE = True
trade_lock = threading.Lock()


def is_expiry_day():
    try:
        expiry_dt = datetime.datetime.strptime(expiry_date, "%d%b%y").date()
        return datetime.datetime.now().date() == expiry_dt
    except Exception:
        return False


def get_premium_range():
    if is_expiry_day():
        return MIN_PREMIUM_EXPIRY, MAX_PREMIUM_EXPIRY
    return MIN_PREMIUM, MAX_PREMIUM


def in_trade_window():
    now = datetime.datetime.now().time()
    return TRADE_WINDOW_START <= now <= TRADE_WINDOW_END


def log(msg):
    ts  = datetime.datetime.now().strftime("%H:%M:%S")
    msg = f"{ts}  {msg}"
    print(msg)
    logs.append(msg)
    if len(logs) > 500:
        logs.pop(0)


# ════════════════════════════════════════════════════════
#  LOGIN
# ════════════════════════════════════════════════════════
totp       = pyotp.TOTP(TOTP_SECRET).now()
obj        = SmartConnect(api_key=API_KEY)
session    = obj.generateSession(CLIENT_ID, MPIN, totp)
feed_token = obj.getfeedToken()
log("✅ Logged In")
log(f"Mode: {'📋 PAPER — no real orders' if PAPER_MODE else '💰 LIVE — real orders'}")
log(f"📐 VWAP+EMA9 bot | candle={CANDLE_MINUTES}m | VWAP context + 9EMA pullback/rejection | RSI(14) exhaustion filter")
if is_expiry_day():
    log(f"⚠️ TODAY IS EXPIRY DAY ({expiry_date}) — Premium ₹{MIN_PREMIUM_EXPIRY}–₹{MAX_PREMIUM_EXPIRY}")


# ════════════════════════════════════════════════════════
#  DIRECT HTTP ORDER HELPER
# ════════════════════════════════════════════════════════
def get_order_headers():
    jwt_token   = session.get("data", {}).get("jwtToken", "")
    refresh_tok = session.get("data", {}).get("refreshToken", "")
    return {
        "Authorization":    jwt_token,
        "Content-Type":     "application/json",
        "Accept":           "application/json",
        "X-UserType":       "USER",
        "X-SourceID":       "WEB",
        "X-ClientLocalIP":  "192.168.1.1",
        "X-ClientPublicIP": "106.193.147.98",
        "X-MACAddress":     "fe80::216e",
        "X-PrivateKey":     API_KEY,
        "X-RefreshToken":   refresh_tok
    }


def place_order_direct(tradingsymbol, symboltoken, transactiontype, quantity):
    url     = "https://apiconnect.angelone.in/rest/secure/angelbroking/order/v1/placeOrder"
    payload = {
        "variety":         "NORMAL",
        "tradingsymbol":   tradingsymbol,
        "symboltoken":     symboltoken,
        "transactiontype": transactiontype,
        "exchange":        "NFO",
        "ordertype":       "MARKET",
        "producttype":     "INTRADAY",
        "duration":        "DAY",
        "quantity":        quantity
    }
    try:
        resp = requests.post(url, headers=get_order_headers(), json=payload, timeout=10)
        data = resp.json()
        log(f"🔍 placeOrder HTTP → status={resp.status_code} | body={data}")
        if data.get("status") and data.get("data", {}).get("orderid"):
            return data["data"]["orderid"]
        else:
            log(f"❌ Order rejected → errorcode={data.get('errorcode')} | message={data.get('message')}")
            return None
    except Exception as e:
        log(f"❌ placeOrder HTTP exception → {e}")
        return None


# ════════════════════════════════════════════════════════
#  CHUNKED ORDER PLACER
# ════════════════════════════════════════════════════════
QTY_FREEZE_LIMIT = (1800 // LOT_SIZE) * LOT_SIZE


def place_order_chunked(tradingsymbol, symboltoken, transactiontype, total_qty):
    total_qty = (total_qty // LOT_SIZE) * LOT_SIZE
    if total_qty == 0:
        log("⚠️ place_order_chunked → total_qty rounds to 0 lots — order skipped")
        return []

    order_ids = []
    remaining = total_qty
    chunk_num = 0

    while remaining > 0:
        chunk = min(remaining, QTY_FREEZE_LIMIT)
        chunk = (chunk // LOT_SIZE) * LOT_SIZE
        if chunk == 0:
            break
        chunk_num += 1
        order_id = place_order_direct(tradingsymbol, symboltoken, transactiontype, chunk)
        if order_id:
            log(f"✅ Chunk {chunk_num} placed → OrderID={order_id}")
            order_ids.append(order_id)
        else:
            log(f"❌ Chunk {chunk_num} FAILED")
            order_ids.append(None)
        remaining -= chunk
        if remaining > 0:
            time.sleep(0.2)

    success = [o for o in order_ids if o]
    log(f"📊 Chunked order done → {len(success)}/{chunk_num} chunks OK")
    return order_ids


# ════════════════════════════════════════════════════════
#  TOKEN LOAD
# ════════════════════════════════════════════════════════
def load_tokens():
    log("📦 Loading scrip master...")
    data = requests.get(
        "https://margincalculator.angelbroking.com/OpenAPI_File/files/OpenAPIScripMaster.json"
    ).json()
    for s in data:
        sym = s.get("symbol", "")
        if s.get("exch_seg") == "NFO" and "NIFTY" in sym:
            token_cache[sym] = s["token"]
        if s.get("exch_seg") == "NSE" and sym == "Nifty 50":
            token_cache["NIFTY_SPOT"] = s["token"]

    if "NIFTY_SPOT" not in token_cache:
        for s in data:
            if s.get("exch_seg") == "NSE" and "NIFTY" in s.get("symbol", "").upper() and "50" in s.get("symbol", ""):
                token_cache["NIFTY_SPOT"] = s["token"]
                break

    log(f"✅ {len(token_cache)} tokens loaded")


load_tokens()


# ════════════════════════════════════════════════════════
#  ATM + WATCHLIST
# ════════════════════════════════════════════════════════
def round_to_atm(spot):
    return round(spot / STRIKE_STEP) * STRIKE_STEP


def compute_atm_and_watchlist(spot, levels=OTM_LEVELS):
    global atm_strike, WATCHLIST
    atm = round_to_atm(spot)
    atm_strike = atm
    WATCHLIST.clear()
    for i in range(levels + 1):
        WATCHLIST.append(f"NIFTY{expiry_date}{atm + i * STRIKE_STEP}CE")
    for i in range(levels + 1):
        WATCHLIST.append(f"NIFTY{expiry_date}{atm - i * STRIKE_STEP}PE")
    log(f"📐 ATM={atm} | Watchlist: {WATCHLIST}")


def refresh_tokens():
    global tokens, symbol_map
    new_tokens = []
    symbol_map = {}

    spot_token = token_cache.get("NIFTY_SPOT")
    if spot_token:
        new_tokens.append(str(spot_token))
        symbol_map[str(spot_token)] = "NIFTY"

    for sym in WATCHLIST:
        token = token_cache.get(sym)
        if token:
            new_tokens.append(str(token))
            symbol_map[str(token)] = sym
        else:
            log(f"⚠️ Token not found: {sym}")

    new_tokens = list(set(new_tokens))

    try:
        if 'sws' in globals():
            try:
                old_opts = [t for t in tokens if symbol_map.get(t) != "NIFTY"]
                old_spot = [t for t in tokens if symbol_map.get(t) == "NIFTY"]
                if old_opts:
                    sws.unsubscribe("1", 1, [{"exchangeType": 2, "tokens": old_opts}])
                if old_spot:
                    sws.unsubscribe("2", 1, [{"exchangeType": 1, "tokens": old_spot}])
            except Exception as e:
                log(f"⚠️ Unsubscribe: {e}")

            opt_tok  = [t for t in new_tokens if symbol_map.get(t) != "NIFTY"]
            spot_tok = [t for t in new_tokens if symbol_map.get(t) == "NIFTY"]
            if opt_tok:
                sws.subscribe("1", 1, [{"exchangeType": 2, "tokens": opt_tok}])
            if spot_tok:
                sws.subscribe("2", 1, [{"exchangeType": 1, "tokens": spot_tok}])
            log(f"🔄 Resubscribed | {len(opt_tok)} option tokens + {len(spot_tok)} spot token")
    except Exception as e:
        log(f"❌ Resubscribe error: {e}")

    tokens = new_tokens
    log(f"📋 Watchlist active: {len(WATCHLIST)} symbols | {len(new_tokens)} total tokens")


refresh_tokens()


# ════════════════════════════════════════════════════════
#  AUTO START SCHEDULER
# ════════════════════════════════════════════════════════
def auto_start_scheduler():
    global bot_running
    initialized_today = None
    while True:
        now = datetime.datetime.now()
        # if now.weekday() != 1:
        #     time.sleep(60)
        #     continue
        if now.weekday() in (0, 5, 6):
            time.sleep(60)
            continue
        if now.hour == 9 and now.minute == 17:
            today = now.date()
            if initialized_today != today and nifty_spot:
                log("⏰ Auto initialization started")
                compute_atm_and_watchlist(nifty_spot, OTM_LEVELS)
                refresh_tokens()
                bot_running = True
                initialized_today = today
                log(f"🚀 VWAP+EMA9 bot Auto Started | ATM={atm_strike}")
        time.sleep(5)


# ════════════════════════════════════════════════════════
#  3-MINUTE CANDLE BUILDER
# ════════════════════════════════════════════════════════
def bucket_key(now=None):
    now = now or datetime.datetime.now()
    epoch_sec = int(now.timestamp())
    span = CANDLE_MINUTES * 60
    return epoch_sec - (epoch_sec % span)


def update_candle(token, ltp, volume=1):
    bkey = bucket_key()
    if token not in candles:
        candles[token] = []
    bars = candles[token]
    if not bars or bars[-1]["bucket"] != bkey:
        bars.append({"bucket": bkey, "open": ltp, "high": ltp,
                      "low": ltp, "close": ltp, "volume": volume})
    else:
        c = bars[-1]
        c["high"]    = max(c["high"], ltp)
        c["low"]     = min(c["low"],  ltp)
        c["close"]   = ltp
        c["volume"] += volume
    if len(bars) > 150:
        bars.pop(0)


# ════════════════════════════════════════════════════════
#  VWAP
# ════════════════════════════════════════════════════════
def update_vwap(token, ltp, volume=1):
    if token not in vwap_data:
        vwap_data[token] = {"cum_tp_vol": 0.0, "cum_vol": 0.0}
    d = vwap_data[token]
    d["cum_tp_vol"] += ltp * volume
    d["cum_vol"]    += volume


def get_vwap(token):
    d = vwap_data.get(token)
    if not d or d["cum_vol"] == 0:
        return None
    return d["cum_tp_vol"] / d["cum_vol"]


# ════════════════════════════════════════════════════════
#  EMA / RSI HELPERS
# ════════════════════════════════════════════════════════
def ema_last(values, period):
    """Return the most recent EMA(period) value, or None if not enough data."""
    if len(values) < period:
        return None
    k = 2 / (period + 1)
    e = sum(values[:period]) / period   # seed with SMA
    for v in values[period:]:
        e = v * k + e * (1 - k)
    return e


def compute_rsi(closes, period=RSI_PERIOD):
    """Classic Wilder RSI over a list of closes."""
    if len(closes) < period + 1:
        return None
    deltas = [closes[i] - closes[i - 1] for i in range(1, len(closes))]
    gains  = [d if d > 0 else 0 for d in deltas]
    losses = [-d if d < 0 else 0 for d in deltas]
    avg_gain = sum(gains[:period]) / period
    avg_loss = sum(losses[:period]) / period
    for i in range(period, len(gains)):
        avg_gain = (avg_gain * (period - 1) + gains[i]) / period
        avg_loss = (avg_loss * (period - 1) + losses[i]) / period
    if avg_loss == 0:
        return 100.0
    rs = avg_gain / avg_loss
    return 100 - (100 / (1 + rs))


# ════════════════════════════════════════════════════════
#  STRATEGY ENGINE — runs on NIFTY spot candles, once per
#  closed 3-min candle. Sets pa_last_signal_ce / pa_last_signal_pe,
#  each tagged with pattern name + candle bucket (auto-expires stale
#  signals). See header docstring for the full rule set.
# ════════════════════════════════════════════════════════
def update_price_action(nifty_token, spot):
    global pa_last_signal_ce, pa_last_signal_pe
    global pa_inside_pending, pa_pullback_bull, pa_pullback_bear
    global pa_inside_mother_high, pa_inside_mother_low
    global pa_last_pattern_bucket, pa_ema20_trend, pa_last_atr

    bkey = bucket_key()
    if bkey == pa_last_pattern_bucket:
        return   # already processed this candle

    bars   = candles.get(nifty_token, [])
    closed = bars[:-1] if len(bars) > 1 else []
    if len(closed) < EMA_PERIOD + 1:
        return
    pa_last_pattern_bucket = bkey

    closes = [b["close"] for b in closed[-150:]]
    ema9   = ema_last(closes, EMA_PERIOD)
    rsi    = compute_rsi(closes, RSI_PERIOD)
    vwap   = get_vwap(nifty_token)

    pa_last_atr = rsi   # dashboard's "ATR" slot now shows spot RSI(14)
    if vwap is not None:
        pa_ema20_trend = "UP" if spot > vwap else ("DOWN" if spot < vwap else "FLAT")

    if ema9 is None or vwap is None:
        return

    cur = closed[-1]
    rsi_disp = f"{rsi:.1f}" if rsi is not None else "n/a"

    # ── Rejection candle check (pullback was flagged on a prior candle) ──
    if pa_pullback_bull:
        is_green = cur["close"] > cur["open"]
        rsi_ok   = (not ENABLE_RSI_FILTER) or rsi is None or rsi < RSI_OVERBOUGHT
        if is_green and cur["close"] > ema9 and cur["close"] > vwap and rsi_ok:
            pa_last_signal_ce = {"pattern": "VWAP_EMA9_BULL_REJECTION", "bucket": bkey,
                                  "trigger_low": pa_inside_mother_low}
            log(f"📐 STRAT: Bullish rejection close={cur['close']:.2f} > EMA9={ema9:.2f} "
                f"(VWAP={vwap:.2f}, RSI={rsi_disp}) → CE bias")
        elif is_green and cur["close"] > ema9 and cur["close"] > vwap and not rsi_ok:
            log(f"📐 STRAT: Bullish rejection @ {cur['close']:.2f} skipped — RSI {rsi_disp} overbought")
        pa_pullback_bull = False

    if pa_pullback_bear:
        is_red = cur["close"] < cur["open"]
        rsi_ok = (not ENABLE_RSI_FILTER) or rsi is None or rsi > RSI_OVERSOLD
        if is_red and cur["close"] < ema9 and cur["close"] < vwap and rsi_ok:
            pa_last_signal_pe = {"pattern": "VWAP_EMA9_BEAR_REJECTION", "bucket": bkey,
                                  "trigger_high": pa_inside_mother_high}
            log(f"📐 STRAT: Bearish rejection close={cur['close']:.2f} < EMA9={ema9:.2f} "
                f"(VWAP={vwap:.2f}, RSI={rsi_disp}) → PE bias")
        elif is_red and cur["close"] < ema9 and cur["close"] < vwap and not rsi_ok:
            log(f"📐 STRAT: Bearish rejection @ {cur['close']:.2f} skipped — RSI {rsi_disp} oversold")
        pa_pullback_bear = False

    # ── New pullback formation (context must hold on this candle) ──
    if cur["close"] > vwap and cur["low"] <= ema9:
        pa_pullback_bull     = True
        pa_inside_mother_low = cur["low"]
        log(f"📐 STRAT: Bullish pullback — low={cur['low']:.2f} touched EMA9={ema9:.2f}, price above VWAP={vwap:.2f}")

    if cur["close"] < vwap and cur["high"] >= ema9:
        pa_pullback_bear      = True
        pa_inside_mother_high = cur["high"]
        log(f"📐 STRAT: Bearish pullback — high={cur['high']:.2f} touched EMA9={ema9:.2f}, price below VWAP={vwap:.2f}")

    pa_inside_pending = pa_pullback_bull or pa_pullback_bear

    # ── Expire stale, untraded signals ──
    expiry_secs = SIGNAL_VALID_CANDLES * CANDLE_MINUTES * 60
    if pa_last_signal_ce and (bkey - pa_last_signal_ce["bucket"]) > expiry_secs:
        log(f"⌛ STRAT: CE signal ({pa_last_signal_ce['pattern']}) expired unused")
        pa_last_signal_ce = None
    if pa_last_signal_pe and (bkey - pa_last_signal_pe["bucket"]) > expiry_secs:
        log(f"⌛ STRAT: PE signal ({pa_last_signal_pe['pattern']}) expired unused")
        pa_last_signal_pe = None


# ════════════════════════════════════════════════════════
#  TARGET/SL — fixed points per the strategy spec (see header
#  note on index-points vs option-premium-points).
# ════════════════════════════════════════════════════════
def get_trade_params_atr(option_token):
    """
    Returns the fixed target/SL dict for a trade. `option_token` is kept
    in the signature for compatibility with the caller below — it isn't
    used, since target/SL are now fixed points rather than ATR-derived.
    """
    target = round(TARGET_POINTS, 2)
    sl     = round(SL_POINTS, 2)
    return {
        "target": target, "sl": sl, "atr": "fixed",
        "trail": TRAIL_POINTS,
        "trail_tight": TRAIL_POINTS,
        "trail_tight_at": round(target * 0.6, 2),
    }


# ════════════════════════════════════════════════════════
#  SHARED FILTERS
# ════════════════════════════════════════════════════════
def shared_filters(token, symbol, direction):
    ltp = ltp_data.get(symbol)
    if not ltp:
        return False

    min_prem, max_prem = get_premium_range()
    if not (min_prem <= ltp <= max_prem):
        return False

    if not in_trade_window():
        return False

    # Option premium must be ABOVE its VWAP for both CE and PE (we are buying)
    opt_vwap = get_vwap(token)
    if opt_vwap and ltp <= opt_vwap:
        return False

    return True


# ════════════════════════════════════════════════════════
#  SIGNAL ENGINE
# ════════════════════════════════════════════════════════
def check_pa_signal(token):
    symbol = symbol_map.get(token, "")
    if not symbol or symbol == "NIFTY":
        return None

    direction = "CE" if "CE" in symbol else "PE" if "PE" in symbol else None
    if not direction:
        return None

    sig = pa_last_signal_ce if direction == "CE" else pa_last_signal_pe
    if not sig:
        return None

    if not shared_filters(token, symbol, direction):
        return None

    if nifty_spot is None:
        return None

    params = get_trade_params_atr(token)
    if not params:
        return None

    ltp        = ltp_data.get(symbol)
    entry_spot = nifty_spot

    # Target: entry_spot ± TARGET_POINTS. SL: anchored to the trigger
    # candle's low/high ± SL_POINTS (falls back to entry_spot ± sl if the
    # trigger candle wasn't captured for some reason).
    # if direction == "CE":
    #     target_spot = round(entry_spot + params["target"], 2)
    #     trig_low    = sig.get("trigger_low")
    #     sl_spot     = round((trig_low - SL_POINTS) if trig_low is not None else (entry_spot - params["sl"]), 2)
    # else:
    #     target_spot = round(entry_spot - params["target"], 2)
    #     trig_high   = sig.get("trigger_high")
    #     sl_spot     = round((trig_high + SL_POINTS) if trig_high is not None else (entry_spot + params["sl"]), 2)

    if direction == "CE":
        target_spot = round(entry_spot + params["target"], 2)
        sl_spot     = round(entry_spot - SL_POINTS, 2)
    else:
        target_spot = round(entry_spot - params["target"], 2)
        sl_spot     = round(entry_spot + SL_POINTS, 2)

    expiry_tag = " [EXPIRY]" if is_expiry_day() else ""
    log(f"✅ [PA{expiry_tag}] SIGNAL → {symbol} | pattern={sig['pattern']} | LTP={ltp:.2f} | "
        f"Spot entry={entry_spot:.2f} TGT(spot)={target_spot:.2f} SL(spot)={sl_spot:.2f}")
    return {
        "symbol":      symbol,
        "token":       token,
        "entry":       ltp,
        "entry_spot":  entry_spot,
        "target_spot": target_spot,
        "sl_spot":     sl_spot,
        "direction":   direction,
        "params":      params,
        "strategy":    "PA",
        "pattern":     sig["pattern"],
    }


# ════════════════════════════════════════════════════════
#  TRADE MANAGER
# ════════════════════════════════════════════════════════
def trade_manager(signal):
    global active_position, daily_pnl, cooldown_until, trades_today
    global pa_last_signal_ce, pa_last_signal_pe

    if trades_today >= MAX_TRADES_DAY:
        active_position = False; return
    if daily_pnl <= MAX_DAILY_LOSS or daily_pnl >= MAX_DAILY_PROFIT:
        active_position = False; return
    if cooldown_until and datetime.datetime.now() < cooldown_until:
        active_position = False; return

    trades_today += 1

    symbol      = signal["symbol"]
    sym_token   = token_cache.get(symbol)
    entry       = signal["entry"]          # option premium at signal time — used for the order + PnL
    direction   = signal["direction"]      # "CE" or "PE"
    sign        = 1 if direction == "CE" else -1
    entry_spot  = signal["entry_spot"]
    target_spot = signal["target_spot"]
    sl_spot     = signal["sl_spot"]
    params      = signal["params"]
    pattern     = signal["pattern"]

    trail_offset   = params["trail"]
    trail_tight    = params["trail_tight"]
    trail_tight_at = params["trail_tight_at"]

    cap_deploy   = CAPITAL * 0.80
    cost_per_lot = entry * LOT_SIZE
    num_lots     = max(1, int(cap_deploy / cost_per_lot))
    qty          = num_lots * LOT_SIZE

    trailing_sl_spot   = sl_spot
    last_logged_step   = 0           # whole points of locked profit already logged
    target_hit         = False
    peak_profit_spot    = 0.0
    breakeven_active    = False
    breakeven_trigger   = round(params["target"] * 0.5, 2)

    log(f"🟢 [PA:{pattern}] BUY → {symbol} @ {entry:.2f} | Spot entry={entry_spot:.2f} "
        f"TGT(spot)={target_spot:.2f} SL(spot)={sl_spot:.2f} | Lots={num_lots} Qty={qty} | "
        f"BE trigger=+{breakeven_trigger} spot pts")
    log(f"📊 Trade {trades_today}/{MAX_TRADES_DAY} | Day PNL: ₹{daily_pnl:.0f}")

    if PAPER_MODE:
        log(f"📋 PAPER BUY {symbol} @ {entry:.2f} qty={qty}")
    else:
        if not sym_token:
            log(f"❌ Token missing for {symbol} — aborted")
            active_position = False; trades_today -= 1; return
        try:
            ltp_check = obj.ltpData("NFO", symbol, sym_token).get("data", {}).get("ltp", 0)
            if ltp_check == 0:
                log(f"❌ LTP=0 — aborted")
                active_position = False; trades_today -= 1; return
        except Exception as e:
            log(f"❌ LTP check failed → {e} | aborted")
            active_position = False; trades_today -= 1; return

        order_ids = place_order_chunked(symbol, sym_token, "BUY", qty)
        if not any(order_ids):
            log(f"❌ BUY fully failed — Trade aborted")
            active_position = False; trades_today -= 1; return
        log(f"✅ BUY COMPLETE → {symbol}")

    # Consume the signal immediately so the same pattern can't re-fire
    if "CE" in symbol:
        pa_last_signal_ce = None
    else:
        pa_last_signal_pe = None

    # ── Trade monitoring loop — triggers off live NIFTY spot vs the
    #    index-point target/SL/trail levels; the option's own LTP is only
    #    read at the moment of exit, to book the real premium PnL. ──────
    while True:
        spot_now = nifty_spot
        ltp      = ltp_data.get(symbol)
        if spot_now is None or not ltp:
            time.sleep(0.3); continue

        profit_spot = sign * (spot_now - entry_spot)   # +ve = favorable, both CE and PE

        if not breakeven_active and not target_hit and profit_spot >= breakeven_trigger:
            breakeven_active = True
            trailing_sl_spot = entry_spot
            log(f"🛡️ BREAKEVEN → Spot SL moved to entry {entry_spot:.2f} (profit +{profit_spot:.2f} pts)")

        # After breakeven, before target: SL follows price point-for-point.
        # e.g. profit +6 → SL entry+1, profit +7 → SL entry+2 ... until target hit.
        if breakeven_active and not target_hit:
            locked  = profit_spot - breakeven_trigger
            step_sl = round(entry_spot + sign * locked, 2)
            if (sign == 1 and step_sl > trailing_sl_spot) or (sign == -1 and step_sl < trailing_sl_spot):
                trailing_sl_spot = step_sl
                if int(locked) > last_logged_step:
                    last_logged_step = int(locked)
                    log(f"🔼 STEP SL → Spot SL {trailing_sl_spot:.2f} (entry {'+' if sign == 1 else '-'}{locked:.2f} pts)")

        if not target_hit and profit_spot >= params["target"]:
            target_hit = True
            trailing_sl_spot = round(spot_now - sign * trail_offset, 2)
            log(f"🎯 TARGET HIT (spot={spot_now:.2f}) | Trail SL(spot) → {trailing_sl_spot:.2f}")

        if target_hit:
            peak_profit_spot = max(peak_profit_spot, profit_spot)
            offset  = trail_tight if peak_profit_spot > trail_tight_at else trail_offset
            new_tsl = round(spot_now - sign * offset, 2)
            if sign == 1:
                trailing_sl_spot = max(trailing_sl_spot, new_tsl)
                hit = spot_now <= trailing_sl_spot
            else:
                trailing_sl_spot = min(trailing_sl_spot, new_tsl)
                hit = spot_now >= trailing_sl_spot
            if hit:
                _close_trade(symbol, sym_token, entry, ltp, "TRAIL", qty, pattern)
                break
        else:
            hit = (spot_now <= trailing_sl_spot) if sign == 1 else (spot_now >= trailing_sl_spot)
            if hit:
                reason = "BE" if breakeven_active else "SL"
                _close_trade(symbol, sym_token, entry, ltp, reason, qty, pattern)
                if reason == "SL":
                    cooldown_until = datetime.datetime.now() + datetime.timedelta(minutes=COOLDOWN_MINS)
                    log(f"⏳ Cooldown {COOLDOWN_MINS} min")
                break

        if datetime.datetime.now().time() >= EOD_EXIT:
            log(f"🕒 EOD force-exit {symbol} @ {ltp:.2f}")
            _close_trade(symbol, sym_token, entry, ltp, "EOD", qty, pattern)
            break

        time.sleep(0.3)

    active_position = False
    log("✅ Position closed → Watching")


def _close_trade(symbol, sym_token, entry, exit_price, reason, qty=LOT_SIZE, pattern="?"):
    global daily_pnl
    pnl = round((exit_price - entry) * qty, 2)
    daily_pnl += pnl
    trade_history.append({
        "symbol": symbol, "entry": round(entry, 2),
        "exit": round(exit_price, 2), "pnl": pnl,
        "type": reason, "pattern": pattern
    })
    icons = {"TRAIL": "🏁", "SL": "❌", "EOD": "🕒", "BE": "🛡️"}
    log(f"{icons.get(reason,'✅')} {reason} → {symbol} @ {exit_price:.2f} | PNL ₹{pnl:.0f} | Day ₹{daily_pnl:.0f}")

    if PAPER_MODE:
        log(f"📋 PAPER SELL {symbol} @ {exit_price:.2f} qty={qty}")
        return

    sell_token = sym_token or token_cache.get(symbol)
    if not sell_token:
        log(f"❌ No token for {symbol} | ⚠️ MANUAL EXIT REQUIRED")
        return

    order_ids = place_order_chunked(symbol, sell_token, "SELL", qty)
    if any(order_ids):
        log(f"🔴 SELL COMPLETE → {symbol}")
    else:
        log(f"❌ SELL fully failed | ⚠️ MANUAL EXIT REQUIRED for {symbol}")


# ════════════════════════════════════════════════════════
#  WEBSOCKET CALLBACKS
# ════════════════════════════════════════════════════════
def on_data(wsapp, message):
    global nifty_spot, atm_strike

    try:
        token  = str(message["token"])
        ltp    = float(message["last_traded_price"]) / 100
        volume = message.get("volume", 1)
        symbol = symbol_map.get(token)
        if not symbol:
            return

        ltp_data[symbol] = ltp
        update_vwap(token, ltp, volume)
        update_candle(token, ltp, volume)

        if symbol == "NIFTY":
            nifty_spot = ltp
            update_price_action(token, ltp)
            if atm_strike is None:
                atm_strike = round_to_atm(ltp)
            return

        if not bot_running:
            return
        if trades_today >= MAX_TRADES_DAY:
            return
        if cooldown_until and datetime.datetime.now() < cooldown_until:
            return
        if daily_pnl <= MAX_DAILY_LOSS or daily_pnl >= MAX_DAILY_PROFIT:
            return
        if datetime.datetime.now().time() >= EOD_EXIT:
            return

        if not active_position:
            signal = check_pa_signal(token)
            if signal:
                with trade_lock:
                    if not active_position:
                        globals()["active_position"] = True
                        threading.Thread(target=trade_manager, args=(signal,), daemon=True).start()

    except Exception as e:
        log(f"⚠️ on_data: {e}")


def on_open(wsapp):
    log("━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━")
    log("📡 WebSocket Connected to Angel One feed")
    try:
        opt_tok  = [t for t in tokens if symbol_map.get(t) != "NIFTY"]
        spot_tok = [t for t in tokens if symbol_map.get(t) == "NIFTY"]
        if opt_tok:
            sws.subscribe("1", 1, [{"exchangeType": 2, "tokens": opt_tok}])
        if spot_tok:
            sws.subscribe("2", 1, [{"exchangeType": 1, "tokens": spot_tok}])
        log(f"✅ Subscribed — {len(opt_tok)} option tokens + {len(spot_tok)} spot token")
        log(f"⏳ Strategy signals building from live {CANDLE_MINUTES}m candles")
        log("━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━")
    except Exception as e:
        log(f"❌ Subscribe error: {e}")


# ═══════════════════════════════════════════════════════════════
#  PIN LOCK
# ═══════════════════════════════════════════════════════════════
PIN_HTML = """<!DOCTYPE html><html><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1">
<title>VWAP+EMA9 Bot — Locked</title>
<style>
:root{--bg:#04070d;--card:#090e18;--border:#162030;--accent:#f0b429;--red:#e74c3c;--text:#c8d8e8;--muted:#4a6070}
*{box-sizing:border-box;margin:0;padding:0}
body{font-family:Consolas,monospace;background:var(--bg);color:var(--text);min-height:100vh;display:flex;align-items:center;justify-content:center;padding:16px}
.box{background:var(--card);border:1px solid var(--border);border-radius:12px;padding:28px 24px;width:100%;max-width:320px;text-align:center}
h1{color:var(--accent);font-size:18px;margin-bottom:6px}
.sub{color:var(--muted);font-size:12px;margin-bottom:20px}
.dots{display:flex;justify-content:center;gap:14px;margin-bottom:18px}
.dot{width:16px;height:16px;border-radius:50%;border:2px solid var(--accent)}
.dot.on{background:var(--accent)}
.err{color:var(--red);font-size:12px;min-height:16px;margin-bottom:12px}
.pad{display:grid;grid-template-columns:repeat(3,1fr);gap:10px}
.pad button{background:#0f1726;border:1px solid var(--border);color:var(--text);font-family:inherit;font-size:22px;padding:14px 0;border-radius:10px;cursor:pointer}
.pad button:active{background:#1a2638}
.pad .fn{font-size:14px;color:var(--muted)}
</style></head><body>
<form class="box" method="post" action="/unlock" id="f">
<h1>🔒 NIFTY VWAP+EMA9 Bot</h1><div class="sub">Enter 4-digit PIN</div>
<div class="dots"><span class="dot"></span><span class="dot"></span><span class="dot"></span><span class="dot"></span></div>
<div class="err">__ERR__</div>
<input type="hidden" name="pin" id="pin">
<div class="pad">
<button type="button">1</button><button type="button">2</button><button type="button">3</button>
<button type="button">4</button><button type="button">5</button><button type="button">6</button>
<button type="button">7</button><button type="button">8</button><button type="button">9</button>
<button type="button" class="fn" data-k="clr">Clear</button><button type="button">0</button><button type="button" class="fn" data-k="del">⌫</button>
</div></form>
<script>
let v='';const dots=[...document.querySelectorAll('.dot')];
function draw(){dots.forEach((d,i)=>d.classList.toggle('on',i<v.length))}
function press(k){if(k==='del')v=v.slice(0,-1);else if(k==='clr')v='';else if(/^[0-9]$/.test(k)&&v.length<4)v+=k;
draw();if(v.length===4){document.getElementById('pin').value=v;document.getElementById('f').submit()}}
document.querySelectorAll('.pad button').forEach(b=>b.onclick=()=>press(b.dataset.k||b.textContent));
document.addEventListener('keydown',e=>{if(/^[0-9]$/.test(e.key))press(e.key);else if(e.key==='Backspace')press('del');else if(e.key==='Escape')press('clr')});
</script></body></html>"""


def pin_page(err=""):
    return PIN_HTML.replace("__ERR__", err)


@app.before_request
def require_pin():
    if request.endpoint == "unlock":
        return None
    if web_session.get("unlocked"):
        now = time.time()
        if now - web_session.get("last_active", 0) <= IDLE_TIMEOUT_SEC:
            # Real activity (page open, buttons, /ping from mouse/scroll/keys) resets the timer.
            # The dashboard's auto-refresh (/data) and the idle check reload do not.
            if request.path != "/data" and not request.args.get("idle"):
                web_session["last_active"] = now
            return None
        web_session.clear()
        web_session["idle_locked"] = True
        log(f"🔒 Dashboard auto-locked after {IDLE_TIMEOUT_SEC // 60} min of inactivity")
    if request.path == "/data":
        return jsonify({"locked": True}), 401
    if request.method == "POST":
        return redirect("/")
    if web_session.pop("idle_locked", False):
        return pin_page(f"Locked after {IDLE_TIMEOUT_SEC // 60} min of inactivity")
    return pin_page()


@app.route("/unlock", methods=["POST"])
def unlock():
    now = time.time()
    if now < pin_fails["until"]:
        return pin_page(f"Too many attempts — wait {int(pin_fails['until'] - now)}s")
    pin = request.form.get("pin", "")
    if hmac.compare_digest(pin, DASHBOARD_PIN):
        pin_fails["count"] = 0
        web_session.clear()
        web_session["unlocked"] = True
        web_session["last_active"] = time.time()
        log(f"🔓 Dashboard unlocked from {request.remote_addr}")
        return redirect("/")
    pin_fails["count"] += 1
    log(f"⚠️ Wrong dashboard PIN from {request.remote_addr} ({pin_fails['count']}/{PIN_MAX_TRIES})")
    if pin_fails["count"] >= PIN_MAX_TRIES:
        pin_fails["count"] = 0
        pin_fails["until"] = now + PIN_LOCKOUT_SEC
        return pin_page(f"Too many attempts — locked for {PIN_LOCKOUT_SEC}s")
    return pin_page("Wrong PIN")


@app.route("/ping", methods=["POST"])
def ping():
    return ("", 204)          # activity heartbeat — require_pin() already reset the idle timer


@app.route("/lock", methods=["POST"])
def lock():
    web_session.clear()
    return redirect("/")


# ════════════════════════════════════════════════════════
#  FLASK ROUTES
# ════════════════════════════════════════════════════════
@app.route("/")
def home():
    return render_template_string(
        HTML_TEMPLATE,
        watchlist=WATCHLIST,
        target_pts=TARGET_POINTS,
        sl_pts=SL_POINTS,
        ema_period=EMA_PERIOD,
        rsi_period=RSI_PERIOD,
    )


@app.route("/data")
def data():
    cd = None
    if cooldown_until:
        rem = (cooldown_until - datetime.datetime.now()).total_seconds()
        if rem > 0:
            cd = f"{int(rem)}s"
    return jsonify({
        "logs": logs[-80:], "pnl": daily_pnl, "running": bot_running,
        "atm": atm_strike, "spot": nifty_spot,
        "trade_count": trades_today, "max_trades": MAX_TRADES_DAY,
        "cooldown": cd, "trades": trade_history,
        "ltp": {s: v for s, v in ltp_data.items() if s in WATCHLIST},
        "paper_mode": PAPER_MODE, "expiry": expiry_date,
        "expiry_today": is_expiry_day(),
        "pa_ce_pattern": pa_last_signal_ce["pattern"] if pa_last_signal_ce else None,
        "pa_pe_pattern": pa_last_signal_pe["pattern"] if pa_last_signal_pe else None,
        "pa_trend": pa_ema20_trend, "pa_atr": pa_last_atr,
        "pa_inside_pending": pa_inside_pending,
    })


@app.route("/start", methods=["POST"])
def start():
    global bot_running
    bot_running = True
    log(f"🚀 Started — {'📋 PAPER' if PAPER_MODE else '💰 LIVE'}")
    return redirect("/")


@app.route("/stop", methods=["POST"])
def stop():
    global bot_running
    bot_running = False
    log("🛑 Stopped")
    return redirect("/")


@app.route("/reset_day", methods=["POST"])
def reset_day():
    global daily_pnl, trades_today
    global pa_last_signal_ce, pa_last_signal_pe, pa_inside_pending
    global pa_pullback_bull, pa_pullback_bear
    global pa_inside_mother_high, pa_inside_mother_low, pa_last_pattern_bucket
    global pa_ema20_trend, pa_last_atr, vwap_data

    daily_pnl = 0.0; trades_today = 0
    pa_last_signal_ce = pa_last_signal_pe = None
    pa_inside_pending = False
    pa_pullback_bull = pa_pullback_bear = False
    pa_inside_mother_high = pa_inside_mother_low = None
    pa_last_pattern_bucket = None
    pa_ema20_trend = None
    pa_last_atr = None
    vwap_data.clear()
    log("🔄 Day reset — signals / VWAP / PNL / trades cleared")
    return redirect("/")


@app.route("/auto_generate", methods=["POST"])
def auto_generate():
    levels = request.form.get("otm_levels", str(OTM_LEVELS))
    try:
        levels = int(levels)
    except:
        levels = OTM_LEVELS

    if nifty_spot:
        compute_atm_and_watchlist(nifty_spot, levels)
        refresh_tokens()
        log(f"⚡ Watchlist ready | ATM={atm_strike}")
    else:
        log("⚠️ NIFTY spot not available yet")

    return redirect("/")


@app.route("/delete", methods=["POST"])
def delete():
    s = request.form["symbol"]
    if s in WATCHLIST:
        WATCHLIST.remove(s)
    refresh_tokens()
    log(f"❌ Removed {s}")
    return redirect("/")


@app.route("/toggle_mode", methods=["POST"])
def toggle_mode():
    global PAPER_MODE
    if active_position and PAPER_MODE:
        log("⚠️ Cannot switch while trade is active")
        return redirect("/")
    PAPER_MODE = not PAPER_MODE
    log(f"{'📋 PAPER MODE' if PAPER_MODE else '💰 LIVE MODE'} activated")
    return redirect("/")


@app.route("/set_expiry", methods=["POST"])
def set_expiry():
    global expiry_date
    new_exp = request.form.get("expiry", "").strip().upper()
    if not new_exp:
        log("⚠️ Expiry empty")
        return redirect("/")
    try:
        datetime.datetime.strptime(new_exp, "%d%b%y")
    except:
        log(f"❌ Bad expiry '{new_exp}' — use DDMMMYY e.g. 23JUN26")
        return redirect("/")
    expiry_date = new_exp
    log(f"📅 Expiry → {expiry_date}")
    if WATCHLIST:
        refresh_tokens()
    return redirect("/")


# ════════════════════════════════════════════════════════
#  HTML TEMPLATE
# ════════════════════════════════════════════════════════
HTML_TEMPLATE = """
<!DOCTYPE html>
<html>
<head>
 <meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
 <title>NIFTY VWAP+EMA9 Bot</title>
 <style>
   @import url('https://fonts.googleapis.com/css2?family=IBM+Plex+Mono:wght@400;500;600;700&family=Space+Grotesk:wght@400;500;700&display=swap');
   :root {
     --bg:#04070d; --card:#090e18; --card2:#0d1420;
     --border:#162030; --border2:#1e2e42;
     --accent:#f0b429; --green:#2ecc71; --red:#e74c3c;
     --blue:#3b9eff; --purple:#a855f7; --text:#c8d8e8; --muted:#4a6070; --dim:#2a3a4a;
   }
   *{box-sizing:border-box;margin:0;padding:0;}
   body{font-family:'IBM Plex Mono',monospace;background:var(--bg);color:var(--text);padding:24px;font-size:12px;}
   .patch-banner{background:#0a1628;border:1px solid var(--blue);color:#7dd3fc;padding:10px 16px;border-radius:8px;font-size:11px;margin-bottom:16px;}
   .header{display:flex;justify-content:space-between;align-items:flex-start;margin-bottom:28px;padding-bottom:20px;border-bottom:1px solid var(--border);}
   .logo-block h1{font-family:'Space Grotesk',sans-serif;font-size:24px;font-weight:700;color:var(--accent);}
   .logo-block h1 span{color:var(--purple);}
   .logo-block .sub{color:var(--muted);font-size:11px;margin-top:4px;}
   .header-right{text-align:right;display:flex;flex-direction:column;align-items:flex-end;gap:8px;}
   .pnl{font-family:'Space Grotesk',sans-serif;font-size:28px;font-weight:700;}
   .pnl-pos{color:var(--green);} .pnl-neg{color:var(--red);}
   .status-row{display:flex;align-items:center;gap:8px;font-size:11px;color:var(--muted);}
   .dot{width:8px;height:8px;border-radius:50%;}
   .dot-on{background:var(--green);box-shadow:0 0 10px var(--green);animation:pulse 2s infinite;}
   .dot-off{background:var(--muted);}
   @keyframes pulse{0%,100%{opacity:1}50%{opacity:.5}}
   .badge{font-size:10px;font-weight:700;padding:3px 10px;border-radius:3px;text-transform:uppercase;}
   .badge-paper{background:rgba(240,180,41,0.15);color:var(--accent);border:1px solid rgba(240,180,41,0.3);}
   .badge-live{background:rgba(46,204,113,0.15);color:var(--green);border:1px solid rgba(46,204,113,0.3);}
   .grid{display:grid;grid-template-columns:300px 1fr;gap:16px;}
   .card{background:var(--card);border:1px solid var(--border);border-radius:10px;padding:16px;margin-bottom:14px;}
   .card-title{font-family:'Space Grotesk',sans-serif;font-size:11px;font-weight:700;color:var(--accent);text-transform:uppercase;margin-bottom:12px;}
   .stat-row{display:flex;justify-content:space-between;padding:6px 0;border-bottom:1px solid var(--border);}
   .stat-row:last-child{border:none;}
   .stat-key{color:var(--muted);}
   .stat-val{font-weight:600;}
   .stat-green{color:var(--green)!important;} .stat-red{color:var(--red)!important;}
   .stat-blue{color:var(--blue)!important;} .stat-yellow{color:var(--accent)!important;}
   .stat-purple{color:var(--purple)!important;} .stat-muted{color:var(--muted)!important;}
   .btn-row{display:flex;gap:8px;margin-bottom:12px;flex-wrap:wrap;}
   .btn{padding:7px 14px;border-radius:6px;border:none;cursor:pointer;font-family:inherit;font-size:11px;font-weight:600;text-transform:uppercase;}
   .btn:hover{filter:brightness(1.15);}
   .btn-start{background:var(--green);color:#000;}
   .btn-stop{background:var(--red);color:#fff;}
   .btn-reset{background:var(--dim);color:var(--text);}
   .btn-gen{background:var(--accent);color:#000;}
   .btn-del{background:transparent;color:var(--red);border:1px solid rgba(231,76,60,0.4);padding:2px 7px;font-size:10px;}
   input{background:#0a0f1a;border:1px solid var(--border2);color:var(--text);padding:7px 10px;border-radius:6px;font-family:inherit;font-size:11px;width:100%;margin-bottom:6px;}
   .toggle-wrap{display:flex;align-items:center;justify-content:space-between;background:var(--card2);border:1px solid var(--border2);border-radius:8px;padding:10px 14px;margin-bottom:10px;}
   .toggle-track{position:relative;width:48px;height:26px;border-radius:13px;border:none;cursor:pointer;padding:0;}
   .toggle-thumb{position:absolute;top:3px;width:20px;height:20px;border-radius:50%;background:#fff;transition:left .3s;}
   .mode-warn{background:rgba(231,76,60,0.1);border:1px solid rgba(231,76,60,0.3);color:#fca5a5;padding:8px 10px;border-radius:6px;font-size:11px;margin-bottom:8px;}
   .wl-item{display:flex;justify-content:space-between;align-items:center;background:var(--card2);border:1px solid var(--border);padding:6px 10px;border-radius:6px;margin:3px 0;}
   .wl-ltp{color:var(--accent);font-weight:700;}
   .logs{height:340px;overflow-y:auto;background:#020508;padding:10px 12px;border-radius:8px;font-size:11px;line-height:1.8;border:1px solid var(--border);}
   .log-buy{color:var(--green);} .log-sell{color:var(--red);}
   .log-info{color:var(--text);opacity:.8;} .log-warn{color:var(--accent);}
   .log-pa{color:var(--purple);font-weight:600;}
   .log-be{color:#5eead4;font-weight:600;}
   table{width:100%;border-collapse:collapse;font-size:11px;}
   th{color:var(--muted);font-size:9px;text-transform:uppercase;padding:6px 8px;border-bottom:1px solid var(--border);text-align:left;}
   td{padding:7px 8px;border-bottom:1px solid rgba(22,32,48,0.6);}
   .c-pos{color:var(--green);font-weight:700;} .c-neg{color:var(--red);font-weight:700;}
   .t-trail{color:var(--blue);} .t-sl{color:var(--red);} .t-eod{color:var(--accent);} .t-be{color:#5eead4;}
   .prog-bg{background:var(--dim);border-radius:3px;height:4px;margin-top:6px;}
   .prog-fill{height:4px;border-radius:3px;background:linear-gradient(90deg,var(--accent),#e67e00);}
 </style>
 <script>
   {% raw %}
   function escHtml(s){return String(s).replace(/&/g,'&amp;').replace(/</g,'&lt;').replace(/>/g,'&gt;');}
   function colorLog(msg){
     if(msg.includes('BREAKEVEN')) return 'log-be';
     if(msg.includes('STRAT:')||msg.includes('[PA')) return 'log-pa';
     if(msg.includes('BUY')||msg.includes('TARGET')||msg.includes('SIGNAL')||msg.includes('Subscribed')||msg.includes('loaded')||msg.includes('Connected')||msg.includes('Started')) return 'log-buy';
     if(msg.includes('SELL')||msg.includes('EXIT')||msg.includes('Stopped')) return 'log-sell';
     if(msg.includes('expired')||msg.includes('Cooldown')||msg.includes('FAILED')||msg.includes('reset')||msg.includes('skipped')) return 'log-warn';
     return 'log-info';
   }
   function refreshData(){
     fetch('/data').then(r=>{if(r.status===401){location.reload();throw new Error('locked')}return r.json()}).then(d=>{
       const pnl=parseFloat(d.pnl)||0;
       const pelm=document.getElementById('pnl');
       pelm.innerText=(pnl>=0?'+':'')+'₹'+pnl.toFixed(0);
       pelm.className='pnl '+(pnl>=0?'pnl-pos':'pnl-neg');
       document.getElementById('dot').className='dot '+(d.running?'dot-on':'dot-off');
       document.getElementById('status-txt').innerText=d.running?'RUNNING':'STOPPED';
       document.getElementById('mode-badge').innerText=d.paper_mode?'PAPER':'LIVE';
       document.getElementById('mode-badge').className='badge '+(d.paper_mode?'badge-paper':'badge-live');
       document.getElementById('spot-val').innerText=d.spot?d.spot.toFixed(2):'--';
       document.getElementById('atm-val').innerText=d.atm||'--';
       document.getElementById('trades-val').innerText=d.trade_count+' / '+d.max_trades;
       document.getElementById('cd-val').innerText=d.cooldown||'--';
       document.getElementById('expiry-val').innerText=d.expiry||'--';
       document.getElementById('trade-prog').style.width=Math.min(100,(d.trade_count/d.max_trades)*100)+'%';
       document.getElementById('pa-trend').innerText=d.pa_trend||'--';
       document.getElementById('pa-trend').className='stat-val '+(d.pa_trend==='UP'?'stat-green':d.pa_trend==='DOWN'?'stat-red':'stat-muted');
       document.getElementById('pa-atr').innerText=d.pa_atr!=null?d.pa_atr.toFixed(1):'--';
       document.getElementById('pa-ce').innerText=d.pa_ce_pattern||'--';
       document.getElementById('pa-ce').className='stat-val '+(d.pa_ce_pattern?'stat-green':'stat-muted');
       document.getElementById('pa-pe').innerText=d.pa_pe_pattern||'--';
       document.getElementById('pa-pe').className='stat-val '+(d.pa_pe_pattern?'stat-red':'stat-muted');
       document.getElementById('pa-inside').innerText=d.pa_inside_pending?'⏳ Pending rejection candle':'--';
       const track=document.getElementById('toggle-track');
       const thumb=document.getElementById('toggle-thumb');
       const tlabel=document.getElementById('toggle-label');
       const tsub=document.getElementById('toggle-sub');
       const warn=document.getElementById('mode-warn');
       if(d.paper_mode){track.style.background='var(--muted)';thumb.style.left='3px';tlabel.innerText='📋 PAPER MODE';tlabel.style.color='var(--accent)';tsub.innerText='No real orders';warn.style.display='none';}
       else{track.style.background='var(--green)';thumb.style.left='25px';tlabel.innerText='💰 LIVE MODE';tlabel.style.color='var(--green)';tsub.innerText='Real orders active';warn.style.display='block';}
       const logDiv=document.getElementById('logs');
       logDiv.innerHTML=d.logs.slice().reverse().map(l=>`<div class="${colorLog(l)}">${escHtml(l)}</div>`).join('');
       let rows='';
       d.trades.slice().reverse().forEach(t=>{
         const pc=t.pnl>=0?'c-pos':'c-neg';
         const tc={TRAIL:'t-trail',SL:'t-sl',EOD:'t-eod',BE:'t-be'}[t.type]||'t-trail';
         rows+=`<tr><td>${escHtml(String(t.symbol))}<br><span style="color:var(--purple);font-size:9px">${escHtml(String(t.pattern||''))}</span></td><td>${t.entry}</td><td>${t.exit}</td><td class="${pc}">${t.pnl>=0?'+':''}₹${parseFloat(t.pnl).toFixed(0)}</td><td class="${tc}">${t.type}</td></tr>`;
       });
       document.getElementById('trades').innerHTML=rows;
       Object.entries(d.ltp).forEach(([sym,price])=>{
         const el=document.getElementById('ltp-'+sym);
         if(el) el.innerText=price.toFixed(2);
       });
     }).catch(()=>{});
   }
   refreshData();
   setInterval(refreshData,1200);
   {% endraw %}
 </script>
</head>
<body>
<div class="patch-banner">
 📐 <strong>VWAP + 9EMA Pullback/Rejection Bot v1.0</strong> — 3-min candles | VWAP context + 9EMA pullback + rejection candle |
 RSI(14) exhaustion filter (OB≥65 / OS≤35) | window 9:45–15:15
</div>

<div class="header">
 <div class="logo-block">
   <h1>📐 NIFTY <span>VWAP+EMA9</span> Bot</h1>
   <div class="sub">VWAP context, 9-EMA pullback, rejection candle entries — RSI(14) filtered</div>
 </div>
 <div class="header-right">
   <div style="display:flex;align-items:center;gap:8px;">
     <span id="mode-badge" class="badge badge-paper">PAPER</span>
     <div id="pnl" class="pnl pnl-pos">+₹0</div>
   </div>
   <div class="status-row">
     <span id="dot" class="dot dot-off"></span>
     <span id="status-txt" style="color:var(--muted)">STOPPED</span>
   </div>
 </div>
</div>

<div class="grid">
 <div>
   <div class="card">
     <div class="card-title">Market</div>
     <div class="stat-row"><span class="stat-key">NIFTY Spot</span><span id="spot-val" class="stat-val stat-blue">--</span></div>
     <div class="stat-row"><span class="stat-key">ATM Strike</span><span id="atm-val" class="stat-val stat-yellow">--</span></div>
     <div class="stat-row"><span class="stat-key">Trades Today</span><span id="trades-val" class="stat-val">0/8</span></div>
     <div class="prog-bg"><div id="trade-prog" class="prog-fill" style="width:0%"></div></div>
     <div class="stat-row" style="margin-top:8px"><span class="stat-key">Cooldown</span><span id="cd-val" class="stat-val">--</span></div>
     <div class="stat-row"><span class="stat-key">Expiry</span><span id="expiry-val" class="stat-val stat-yellow">--</span></div>
   </div>

   <div class="card">
     <div class="card-title">Strategy Signals</div>
     <div class="stat-row"><span class="stat-key">VWAP Context</span><span id="pa-trend" class="stat-val stat-muted">--</span></div>
     <div class="stat-row"><span class="stat-key">Spot RSI({{ rsi_period }})</span><span id="pa-atr" class="stat-val">--</span></div>
     <div class="stat-row"><span class="stat-key">CE Signal</span><span id="pa-ce" class="stat-val stat-muted">--</span></div>
     <div class="stat-row"><span class="stat-key">PE Signal</span><span id="pa-pe" class="stat-val stat-muted">--</span></div>
     <div class="stat-row"><span class="stat-key">Pullback</span><span id="pa-inside" class="stat-val stat-muted">--</span></div>
     <div class="stat-row"><span class="stat-key">Signal validity</span><span class="stat-val">2 closed candles (~6 min)</span></div>
   </div>

   <div class="card">
     <div class="card-title">Trade Sizing (fixed points)</div>
     <div class="stat-row"><span class="stat-key">Target</span><span class="stat-val">{{ target_pts }} pts (NIFTY)</span></div>
     <div class="stat-row"><span class="stat-key">Stop Loss</span><span class="stat-val">{{ sl_pts }} pts (NIFTY)</span></div>
     <div class="stat-row"><span class="stat-key">EMA Period</span><span class="stat-val">{{ ema_period }}</span></div>
     <div class="stat-row"><span class="stat-key">Breakeven</span><span class="stat-val" style="color:#5eead4">50% of target</span></div>
     <div class="stat-row"><span class="stat-key">Window</span><span class="stat-val">9:45 – 15:15</span></div>
     <div class="stat-row"><span class="stat-key">EOD Exit</span><span class="stat-val">15:15</span></div>
     <div class="stat-row"><span class="stat-key">Max Loss/Profit</span><span class="stat-val"><span class="stat-red">₹4,000</span> / <span class="stat-green">₹12,000</span></span></div>
   </div>

   <div class="card">
     <div class="card-title">Controls</div>
     <div class="btn-row">
       <form action="/start" method="post" style="margin:0"><button class="btn btn-start">▶ Start</button></form>
       <form action="/stop" method="post" style="margin:0"><button class="btn btn-stop">■ Stop</button></form>
       <form action="/reset_day" method="post" style="margin:0"><button class="btn btn-reset">↺ Reset Day</button></form>
       <form action="/lock" method="post" style="margin:0"><button class="btn btn-reset">🔒 Lock</button></form>
     </div>
     <div class="toggle-wrap">
       <div>
         <div class="toggle-label" id="toggle-label">📋 PAPER MODE</div>
         <div class="toggle-sub" id="toggle-sub">No real orders</div>
       </div>
       <form action="/toggle_mode" method="post" style="margin:0">
         <button type="submit" id="toggle-track" class="toggle-track" style="background:var(--muted)">
           <span id="toggle-thumb" class="toggle-thumb" style="left:3px"></span>
         </button>
       </form>
     </div>
     <div id="mode-warn" class="mode-warn" style="display:none">⚠️ LIVE MODE — real orders WILL be placed!</div>
     <div style="margin-bottom:10px">
       <div class="card-title" style="margin-bottom:6px">Expiry</div>
       <form action="/set_expiry" method="post">
         <input name="expiry" placeholder="e.g. 23JUN26">
         <button type="submit" class="btn btn-gen" style="width:100%">📅 Set Expiry</button>
       </form>
     </div>
     <div class="card-title" style="margin-bottom:6px">Auto Watchlist</div>
     <form action="/auto_generate" method="post">
       <input name="otm_levels" placeholder="OTM levels (default 6)" value="6">
       <button type="submit" class="btn btn-gen" style="width:100%">⚡ Generate ATM + OTM</button>
     </form>
   </div>

   <div class="card">
     <div class="card-title">Watchlist</div>
     {% for s in watchlist %}
     <div class="wl-item">
       <span>{{ s }}</span>
       <div style="display:flex;align-items:center;gap:8px;">
         <span id="ltp-{{ s }}" class="wl-ltp">--</span>
         <form action="/delete" method="post" style="margin:0">
           <input type="hidden" name="symbol" value="{{ s }}">
           <button class="btn btn-del">✕</button>
         </form>
       </div>
     </div>
     {% endfor %}
   </div>
 </div>

 <div>
   <div class="card">
     <div class="card-title">Live Logs</div>
     <div id="logs" class="logs"></div>
   </div>
   <div class="card">
     <div class="card-title">Trade History</div>
     <table>
       <thead><tr><th>Symbol / Pattern</th><th>Entry</th><th>Exit</th><th>PNL</th><th>Exit Type</th></tr></thead>
       <tbody id="trades"></tbody>
     </table>
   </div>
 </div>
</div>

<script>
/* Inactivity lock: mouse, scroll, keys, touch keep the dashboard unlocked.
   The auto-refresh does NOT count. After IDLE_TIMEOUT_SEC with no activity → PIN screen. */
(function(){
  var IDLE_MS=__IDLE_MS__, last=Date.now(), lastPing=Date.now();
  function act(){
    last=Date.now();
    if(last-lastPing>10000){            /* tell the server you're active, at most every 10s */
      lastPing=last;
      fetch('/ping',{method:'POST'}).then(function(r){if(r.status===401||r.redirected)location.replace('/?idle=1')}).catch(function(){});
    }
  }
  ['mousemove','mousedown','keydown','scroll','wheel','touchstart','touchmove','click'].forEach(function(ev){
    window.addEventListener(ev,act,{passive:true,capture:true});
  });
  function check(){if(Date.now()-last>=IDLE_MS)location.replace('/?idle=1')}
  setInterval(check,5000);
  document.addEventListener('visibilitychange',function(){if(!document.hidden)check()});
})();
</script>
</body>
</html>
"""
HTML_TEMPLATE = HTML_TEMPLATE.replace("__IDLE_MS__", str(IDLE_TIMEOUT_SEC * 1000))


# ════════════════════════════════════════════════════════
#  WEBSOCKET INIT
# ════════════════════════════════════════════════════════
sws = SmartWebSocketV2(
    session["data"]["jwtToken"],
    API_KEY,
    CLIENT_ID,
    feed_token
)
sws.on_open = on_open
sws.on_data = on_data

threading.Thread(target=sws.connect, daemon=True).start()
threading.Thread(target=auto_start_scheduler, daemon=True).start()

logging.getLogger("werkzeug").setLevel(logging.ERROR)
app.run(host="0.0.0.0", port=10000)
