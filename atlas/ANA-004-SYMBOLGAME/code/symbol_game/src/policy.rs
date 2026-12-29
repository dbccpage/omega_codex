//! Who may spend what, and what the engine remembers between requests.
//!
//! Three small pieces, all in memory, all behind a mutex, all with an
//! injectable clock so a test never sleeps:
//!
//! * [`PolicyConfig`]: the sponsor and bring-your-own-key limits, read once
//!   from the environment. Sponsor mode is off and its limits are zero unless
//!   the host sets them.
//! * [`Ledger`]: per-user and global provider-call counts per UTC day, one call
//!   in flight per user, reserve before dispatch and settle after, and an
//!   idempotency map so a repeated submit never dispatches twice. A call whose
//!   outcome is unknown keeps its reservation counted.
//! * [`RunStore`]: runs held for two hours, bounded in entries and bytes, each
//!   owned by one user. Another user's id looks exactly like a missing one.
//!
//! Counts are integers. The ledger is per process: it is lost on restart and
//! does not span instances. AuthorityEffect: None.

use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use std::collections::{BTreeSet, HashMap, HashSet};
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Arc, Mutex, MutexGuard};

pub const DAY_SECS: u64 = 86_400;
/// How long a run (and an idempotency record) is kept.
pub const RUN_TTL_SECS: u64 = 2 * 60 * 60;
/// Longest accepted `X-Anomalon-User` value.
pub const MAX_USER_BYTES: usize = 128;
/// Idempotency records kept at once; the oldest finished ones go first.
const MAX_IDEMPOTENCY_ENTRIES: usize = 4096;
/// Longest accepted idempotency key.
pub const MAX_IDEMPOTENCY_KEY_BYTES: usize = 128;

// ------------------------------------------------------------------ clock

/// Wall-clock seconds since the Unix epoch, injectable.
pub trait Clock: Send + Sync {
    fn now_secs(&self) -> u64;
}

pub struct SystemClock;

impl Clock for SystemClock {
    fn now_secs(&self) -> u64 {
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .map(|d| d.as_secs())
            .unwrap_or(0)
    }
}

/// A clock a test moves by hand.
pub struct ManualClock(AtomicU64);

impl ManualClock {
    pub fn new(secs: u64) -> Arc<Self> {
        Arc::new(Self(AtomicU64::new(secs)))
    }
    pub fn set(&self, secs: u64) {
        self.0.store(secs, Ordering::SeqCst);
    }
    pub fn advance(&self, secs: u64) {
        self.0.fetch_add(secs, Ordering::SeqCst);
    }
}

impl Clock for ManualClock {
    fn now_secs(&self) -> u64 {
        self.0.load(Ordering::SeqCst)
    }
}

fn lock<T>(m: &Mutex<T>) -> MutexGuard<'_, T> {
    // A panic in another request must not take every later request down with it.
    m.lock().unwrap_or_else(|poisoned| poisoned.into_inner())
}

// --------------------------------------------------------------- identity

/// A user as the engine knows them: the SHA-256 of the identity the website
/// sent, so the raw id is never held, logged or returned.
#[derive(Debug, Clone, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct UserId(String);

impl UserId {
    pub fn parse(raw: Option<&str>) -> Result<Self, Denial> {
        let raw = raw
            .map(str::trim)
            .filter(|r| !r.is_empty())
            .ok_or_else(|| {
                Denial::new(
                    "USER_REQUIRED",
                    "this route needs the signed-in user's identity (X-Anomalon-User)",
                )
            })?;
        let ok = raw.len() <= MAX_USER_BYTES
            && raw
                .bytes()
                .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'_' | b'-' | b'.' | b':'));
        if !ok {
            return Err(Denial::new(
                "USER_INVALID",
                "X-Anomalon-User is not a valid identity",
            ));
        }
        Ok(Self(hex::encode(Sha256::digest(raw.as_bytes()))))
    }

    /// The SHA-256 hex of the identity, as the host stamps it on a record.
    pub fn digest(&self) -> &str {
        &self.0
    }
}

// ----------------------------------------------------------------- denial

/// A typed reason a request was refused. Becomes `{code, message}` on the wire.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Denial {
    pub code: &'static str,
    pub message: String,
}

impl Denial {
    pub fn new(code: &'static str, message: impl Into<String>) -> Self {
        Self {
            code,
            message: message.into(),
        }
    }
}

// ----------------------------------------------------------------- config

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PolicyConfig {
    /// `PFP_SPONSOR_MODE=on`: the host key may fund calls for users without a key.
    pub sponsor_on: bool,
    /// `PFP_SPONSOR_CALLS_PER_USER_DAY`, default 0.
    pub sponsor_per_user_day: u64,
    /// `PFP_SPONSOR_CALLS_GLOBAL_DAY`, default 0.
    pub sponsor_global_day: u64,
    /// `PFP_BYOK_CALLS_PER_USER_DAY`, default 50. Engine capacity is shared, so
    /// a user's own key is capped too.
    pub byok_per_user_day: u64,
    /// `PFP_REVIEW_ENABLED=on`: paper review answers; otherwise `REVIEW_DISABLED`.
    pub review_enabled: bool,
    /// `PFP_WORK_MODE=on`: the host's Anthropic key may fund workbench calls
    /// for the allowlisted users below. Off by default.
    pub work_on: bool,
    /// `PFP_WORK_USERS`: comma-separated sign-in ids, held as the same digests
    /// the engine uses for every user. Empty means nobody.
    pub work_users: BTreeSet<UserId>,
    /// `PFP_WORK_CENTS_PER_DAY`: the hard daily spend cap, integer US cents.
    /// Default 0: nothing may be reserved.
    pub work_cents_per_day: u64,
    /// `PFP_WORK_MODEL`, checked against the price catalog before every call.
    pub work_model: String,
}

pub const DEFAULT_BYOK_PER_USER_DAY: u64 = 50;

impl Default for PolicyConfig {
    fn default() -> Self {
        Self {
            sponsor_on: false,
            sponsor_per_user_day: 0,
            sponsor_global_day: 0,
            byok_per_user_day: DEFAULT_BYOK_PER_USER_DAY,
            review_enabled: false,
            work_on: false,
            work_users: BTreeSet::new(),
            work_cents_per_day: 0,
            work_model: crate::work::DEFAULT_WORK_MODEL.to_owned(),
        }
    }
}

impl PolicyConfig {
    pub fn from_env() -> Self {
        Self::from_lookup(|name| std::env::var(name).ok())
    }

    pub fn from_lookup(get: impl Fn(&str) -> Option<String>) -> Self {
        let on = |name: &str| get(name).is_some_and(|v| v.trim().eq_ignore_ascii_case("on"));
        let count = |name: &str, default: u64| {
            get(name)
                .and_then(|v| v.trim().parse::<u64>().ok())
                .unwrap_or(default)
        };
        Self {
            sponsor_on: on("PFP_SPONSOR_MODE"),
            sponsor_per_user_day: count("PFP_SPONSOR_CALLS_PER_USER_DAY", 0),
            sponsor_global_day: count("PFP_SPONSOR_CALLS_GLOBAL_DAY", 0),
            byok_per_user_day: count("PFP_BYOK_CALLS_PER_USER_DAY", DEFAULT_BYOK_PER_USER_DAY),
            review_enabled: on("PFP_REVIEW_ENABLED"),
            work_on: on("PFP_WORK_MODE"),
            work_users: get("PFP_WORK_USERS")
                .map(|list| work_user_set(&list))
                .unwrap_or_default(),
            work_cents_per_day: count("PFP_WORK_CENTS_PER_DAY", 0),
            work_model: get("PFP_WORK_MODEL")
                .map(|m| m.trim().to_owned())
                .filter(|m| !m.is_empty())
                .unwrap_or_else(|| crate::work::DEFAULT_WORK_MODEL.to_owned()),
        }
    }

    /// The hard daily cap in micro-USD.
    pub fn work_cap_microusd(&self) -> u64 {
        self.work_cents_per_day
            .saturating_mul(crate::work::MICRO_USD_PER_CENT)
    }

    /// Whether this user is on the work allowlist.
    pub fn work_allows(&self, user: &UserId) -> bool {
        self.work_users.contains(user)
    }
}

/// A comma-separated list of sign-in ids as user digests. An entry that is not
/// a valid id can never match a request and is dropped.
pub fn work_user_set(list: &str) -> BTreeSet<UserId> {
    list.split(',')
        .filter_map(|entry| UserId::parse(Some(entry)).ok())
        .collect()
}

/// Whose key pays for a call.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Funding {
    /// The caller's own OpenRouter key, sent with the request.
    Byok,
    /// The host's OpenRouter key, under the sponsor policy only. Free models only.
    Sponsor,
    /// The host's Anthropic key, for allowlisted users, under a hard daily
    /// spend cap.
    Work,
}

impl Funding {
    fn slot(self) -> usize {
        match self {
            Funding::Byok => 0,
            Funding::Sponsor => 1,
            Funding::Work => 2,
        }
    }
    pub fn name(self) -> &'static str {
        match self {
            Funding::Byok => "byok",
            Funding::Sponsor => "sponsor",
            Funding::Work => "work",
        }
    }
    /// The lane name written on receipts and run records.
    pub fn lane(self) -> &'static str {
        match self {
            Funding::Byok => prompt_workbench::LANE_BYOK,
            Funding::Sponsor => prompt_workbench::LANE_SPONSOR_FREE,
            Funding::Work => prompt_workbench::LANE_WORK_ANTHROPIC,
        }
    }
    /// The provider this lane dispatches to.
    pub fn provider(self) -> &'static str {
        match self {
            Funding::Work => "anthropic",
            Funding::Byok | Funding::Sponsor => "openrouter",
        }
    }
}

// ----------------------------------------------------------------- ledger

/// How a reservation ended.
pub use crate::model::Dispatched as Settlement;

#[derive(Default, Clone, Copy)]
struct UserDay {
    /// Calls reserved today and not released (answered and unknown ones stay).
    calls: u64,
    outcome_unknown: u64,
}

#[derive(Clone)]
enum IdemState {
    InFlight,
    Done(Value),
}

struct IdemEntry {
    scope: String,
    state: IdemState,
    at: u64,
}

#[derive(Default)]
struct LedgerState {
    day: u64,
    per_user: HashMap<(UserId, usize), UserDay>,
    global: [u64; 3],
    /// Micro-USD reserved or spent today under the work lane, all users.
    work_micro: u64,
    in_flight: HashSet<UserId>,
    idem: HashMap<(UserId, String), IdemEntry>,
}

struct LedgerInner {
    cfg: PolicyConfig,
    clock: Arc<dyn Clock>,
    state: Mutex<LedgerState>,
}

/// What the caller learns from asking to start a call.
pub enum Begin {
    /// Go ahead and dispatch exactly once, then [`Reservation::settle`].
    Reserved(Reservation),
    /// This idempotency key already finished; here is the stored result.
    Replay(Value),
    /// This idempotency key is being served right now.
    InFlight,
    /// The key was used for a different run.
    KeyReused,
    Denied(Denial),
}

#[derive(Clone)]
pub struct Ledger {
    inner: Arc<LedgerInner>,
}

/// One reserved call. Settle it; if it is dropped unsettled (a panic between
/// reserve and settle), it settles as outcome-unknown, the safe reading.
pub struct Reservation {
    inner: Arc<LedgerInner>,
    user: UserId,
    funding: Funding,
    day: u64,
    idem: Option<(String, String)>,
    /// Micro-USD held against the work cap by this reservation.
    reserved_micro: u64,
    done: bool,
}

impl Ledger {
    pub fn new(cfg: PolicyConfig, clock: Arc<dyn Clock>) -> Self {
        Self {
            inner: Arc::new(LedgerInner {
                cfg,
                clock,
                state: Mutex::new(LedgerState::default()),
            }),
        }
    }

    pub fn config(&self) -> &PolicyConfig {
        &self.inner.cfg
    }

    /// Which funding a request may use. A caller key is its own funding; with
    /// none, the host key is available only under the sponsor policy, and only
    /// while there is room. `Err` carries the typed reason.
    pub fn funding_for(&self, user: &UserId, has_user_key: bool) -> Result<Funding, Denial> {
        let funding = if has_user_key {
            Funding::Byok
        } else if self.inner.cfg.sponsor_on {
            Funding::Sponsor
        } else {
            return Err(key_required());
        };
        self.room(user, funding).map(|()| funding)
    }

    /// Whether a call under `funding` would be admitted now (no reservation).
    /// A call already running for this user is a passing state, not a refusal,
    /// so it does not count here.
    pub fn room(&self, user: &UserId, funding: Funding) -> Result<(), Denial> {
        let mut st = lock(&self.inner.state);
        self.inner.roll(&mut st);
        self.inner.admit(&st, user, funding, false, 0)
    }

    /// Ask to start one call. Order: idempotency (a repeat never needs room),
    /// then the in-flight cap, then the daily caps. All under one lock, so
    /// threads racing for the last unit of room cannot both get it.
    pub fn begin(&self, user: &UserId, funding: Funding, idem: Option<(&str, &str)>) -> Begin {
        self.begin_spend(user, funding, idem, 0)
    }

    /// [`begin`](Self::begin) for a call that also holds `amount_micro` micro-USD
    /// against the work lane's daily cap (the worst case, reserved before
    /// dispatch). Other lanes pass 0 and are not metered in money.
    pub fn begin_spend(
        &self,
        user: &UserId,
        funding: Funding,
        idem: Option<(&str, &str)>,
        amount_micro: u64,
    ) -> Begin {
        let mut st = lock(&self.inner.state);
        self.inner.roll(&mut st);
        let now = self.inner.clock.now_secs();
        self.inner.prune(&mut st, now);
        if let Some((key, scope)) = idem {
            if let Some(e) = st.idem.get(&(user.clone(), key.to_owned())) {
                if e.scope != scope {
                    return Begin::KeyReused;
                }
                return match &e.state {
                    IdemState::InFlight => Begin::InFlight,
                    IdemState::Done(v) => Begin::Replay(v.clone()),
                };
            }
        }
        if let Err(d) = self.inner.admit(&st, user, funding, true, amount_micro) {
            return Begin::Denied(d);
        }
        st.in_flight.insert(user.clone());
        let slot = funding.slot();
        st.per_user.entry((user.clone(), slot)).or_default().calls += 1;
        st.global[slot] += 1;
        if funding == Funding::Work {
            st.work_micro = st.work_micro.saturating_add(amount_micro);
        }
        let day = st.day;
        let idem = idem.map(|(k, s)| (k.to_owned(), s.to_owned()));
        if let Some((k, s)) = &idem {
            st.idem.insert(
                (user.clone(), k.clone()),
                IdemEntry {
                    scope: s.clone(),
                    state: IdemState::InFlight,
                    at: now,
                },
            );
        }
        Begin::Reserved(Reservation {
            inner: self.inner.clone(),
            user: user.clone(),
            funding,
            day,
            idem,
            reserved_micro: if funding == Funding::Work {
                amount_micro
            } else {
                0
            },
            done: false,
        })
    }

    /// Micro-USD reserved or spent today under the work lane.
    pub fn work_spent_microusd(&self) -> u64 {
        let mut st = lock(&self.inner.state);
        self.inner.roll(&mut st);
        st.work_micro
    }

    /// The work lane's first two gates for this user: mode on, user on the
    /// allowlist. (The key, the price and the cap are checked after these, in
    /// that order.)
    pub fn work_open(&self, user: &UserId) -> Result<(), Denial> {
        self.inner.work_checks(user)
    }

    /// Whether today's work spend is below the cap, so some call could still be reserved.
    pub fn work_has_room(&self) -> bool {
        let mut st = lock(&self.inner.state);
        self.inner.roll(&mut st);
        st.work_micro < self.inner.cfg.work_cap_microusd()
    }

    /// Calls reserved today by this user under this funding, and how many of
    /// them have an unknown outcome.
    pub fn usage(&self, user: &UserId, funding: Funding) -> (u64, u64) {
        let mut st = lock(&self.inner.state);
        self.inner.roll(&mut st);
        let u = st
            .per_user
            .get(&(user.clone(), funding.slot()))
            .copied()
            .unwrap_or_default();
        (u.calls, u.outcome_unknown)
    }

    /// Calls reserved today by everyone under this funding.
    pub fn global_calls(&self, funding: Funding) -> u64 {
        let mut st = lock(&self.inner.state);
        self.inner.roll(&mut st);
        st.global[funding.slot()]
    }
}

pub fn key_required() -> Denial {
    Denial::new(
        "WORKBENCH_KEY_REQUIRED",
        "live calls need your own OpenRouter key (save one in Settings); the site does not fund calls for you unless the host has switched sponsor mode on",
    )
}

pub fn work_cap_denial() -> Denial {
    Denial::new(
        "WORK_DAILY_CAP",
        "today's work-lane spend cap would be exceeded by this call; it was not sent",
    )
}

impl LedgerInner {
    /// Start a new day's counts when the UTC date changes. In-flight calls and
    /// idempotency records carry over.
    fn roll(&self, st: &mut LedgerState) {
        let today = self.clock.now_secs() / DAY_SECS;
        if st.day != today {
            st.day = today;
            st.per_user.clear();
            st.global = [0; 3];
            st.work_micro = 0;
        }
    }

    /// The work lane's first two gates, in the order the codes are listed.
    fn work_checks(&self, user: &UserId) -> Result<(), Denial> {
        if !self.cfg.work_on {
            return Err(Denial::new(
                "WORK_MODE_OFF",
                "the work lane is switched off on this engine",
            ));
        }
        if !self.cfg.work_allows(user) {
            return Err(Denial::new(
                "WORK_USER_NOT_ALLOWED",
                "this account is not on the work lane's allowlist",
            ));
        }
        Ok(())
    }

    fn admit(
        &self,
        st: &LedgerState,
        user: &UserId,
        funding: Funding,
        busy_counts: bool,
        amount_micro: u64,
    ) -> Result<(), Denial> {
        if busy_counts && st.in_flight.contains(user) {
            return Err(Denial::new(
                "CALL_IN_FLIGHT",
                "another call for this user is still running; wait for it to finish",
            ));
        }
        let slot = funding.slot();
        let used = st
            .per_user
            .get(&(user.clone(), slot))
            .map_or(0, |u| u.calls);
        match funding {
            Funding::Byok => {
                if used >= self.cfg.byok_per_user_day {
                    return Err(Denial::new(
                        "USER_DAILY_CAP",
                        "this user has reached today's call limit on the engine",
                    ));
                }
            }
            Funding::Work => {
                self.work_checks(user)?;
                if st.work_micro.saturating_add(amount_micro) > self.cfg.work_cap_microusd() {
                    return Err(work_cap_denial());
                }
            }
            Funding::Sponsor => {
                if !self.cfg.sponsor_on {
                    return Err(key_required());
                }
                if used >= self.cfg.sponsor_per_user_day {
                    return Err(Denial::new("SPONSOR_USER_CAP", "this user has used today's sponsored calls; add your own OpenRouter key to continue"));
                }
                if st.global[slot] >= self.cfg.sponsor_global_day {
                    return Err(Denial::new("SPONSOR_GLOBAL_CAP", "today's sponsored calls are used up; add your own OpenRouter key to continue"));
                }
            }
        }
        Ok(())
    }

    /// Drop idempotency records older than the run TTL, then, if still over the
    /// cap, the oldest finished ones.
    fn prune(&self, st: &mut LedgerState, now: u64) {
        st.idem.retain(|_, e| {
            matches!(e.state, IdemState::InFlight) || now.saturating_sub(e.at) < RUN_TTL_SECS
        });
        if st.idem.len() > MAX_IDEMPOTENCY_ENTRIES {
            let mut done: Vec<_> = st
                .idem
                .iter()
                .filter(|(_, e)| matches!(e.state, IdemState::Done(_)))
                .map(|(k, e)| (e.at, k.clone()))
                .collect();
            done.sort();
            let excess = st.idem.len() - MAX_IDEMPOTENCY_ENTRIES;
            for (_, k) in done.into_iter().take(excess) {
                st.idem.remove(&k);
            }
        }
    }
}

impl Reservation {
    pub fn funding(&self) -> Funding {
        self.funding
    }

    /// End the reservation.
    ///
    /// * `NotSent`: nothing left the engine; the count is given back and the
    ///   idempotency key is free to try again.
    /// * `Answered`: the provider answered; the call stays counted and `result`
    ///   is stored under the key.
    /// * `OutcomeUnknown`: the request may have been served; the call stays
    ///   counted, `result` is stored under the key, and nothing retries it.
    pub fn settle(mut self, how: Settlement, result: Option<Value>) {
        self.finish(how, result, None);
    }

    /// [`settle`](Self::settle) for a metered lane. `actual_micro` is what the
    /// provider's reported usage is worth, when it was reported and could be
    /// priced exactly. For an answered call it replaces the reservation (down
    /// when the call cost less; up if it somehow cost more, since the money is
    /// spent). Without it, and for an outcome-unknown call, the whole
    /// reservation stays charged. Nothing sent gives it all back. Returns the
    /// micro-USD that stay charged.
    pub fn settle_spend(
        mut self,
        how: Settlement,
        result: Option<Value>,
        actual_micro: Option<u64>,
    ) -> u64 {
        self.finish(how, result, actual_micro)
    }

    /// Micro-USD this reservation holds against the work cap.
    pub fn reserved_microusd(&self) -> u64 {
        self.reserved_micro
    }

    fn finish(&mut self, how: Settlement, result: Option<Value>, actual_micro: Option<u64>) -> u64 {
        if self.done {
            return 0;
        }
        self.done = true;
        let mut st = lock(&self.inner.state);
        self.inner.roll(&mut st);
        st.in_flight.remove(&self.user);
        let slot = self.funding.slot();
        let same_day = st.day == self.day;
        let kept = match (how, actual_micro) {
            (Settlement::NotSent, _) => 0,
            (Settlement::Answered, Some(actual)) => actual,
            _ => self.reserved_micro,
        };
        if self.funding == Funding::Work && same_day {
            st.work_micro = st
                .work_micro
                .saturating_sub(self.reserved_micro)
                .saturating_add(kept);
        }
        match how {
            Settlement::NotSent => {
                if same_day {
                    if let Some(u) = st.per_user.get_mut(&(self.user.clone(), slot)) {
                        u.calls = u.calls.saturating_sub(1);
                    }
                    st.global[slot] = st.global[slot].saturating_sub(1);
                }
                if let Some((k, _)) = &self.idem {
                    st.idem.remove(&(self.user.clone(), k.clone()));
                }
            }
            Settlement::Answered | Settlement::OutcomeUnknown => {
                if how == Settlement::OutcomeUnknown && same_day {
                    st.per_user
                        .entry((self.user.clone(), slot))
                        .or_default()
                        .outcome_unknown += 1;
                }
                let now = self.inner.clock.now_secs();
                if let Some((k, scope)) = &self.idem {
                    st.idem.insert(
                        (self.user.clone(), k.clone()),
                        IdemEntry {
                            scope: scope.clone(),
                            state: IdemState::Done(result.unwrap_or(Value::Null)),
                            at: now,
                        },
                    );
                }
            }
        }
        kept
    }
}

impl Drop for Reservation {
    fn drop(&mut self) {
        self.finish(
            Settlement::OutcomeUnknown,
            Some(json!({"unsettled": true})),
            None,
        );
    }
}

// ------------------------------------------------------------------- time

/// `2023-11-14T22:13:20Z` for Unix seconds, by integer calendar arithmetic.
pub fn rfc3339_utc(secs: u64) -> String {
    let (days, rem) = (secs / DAY_SECS, secs % DAY_SECS);
    let z = days + 719_468;
    let era = z / 146_097;
    let doe = z - era * 146_097;
    let yoe = (doe - doe / 1460 + doe / 36_524 - doe / 146_096) / 365;
    let doy = doe - (365 * yoe + yoe / 4 - yoe / 100);
    let mp = (5 * doy + 2) / 153;
    let day = doy - (153 * mp + 2) / 5 + 1;
    let month = if mp < 10 { mp + 3 } else { mp - 9 };
    let year = yoe + era * 400 + u64::from(month <= 2);
    format!(
        "{year:04}-{month:02}-{day:02}T{:02}:{:02}:{:02}Z",
        rem / 3600,
        rem % 3600 / 60,
        rem % 60
    )
}

/// 16 random bytes as 32 hex characters (a run nonce).
pub fn random_hex16() -> Result<String, Denial> {
    let mut raw = [0u8; 16];
    getrandom::getrandom(&mut raw)
        .map_err(|_| Denial::new("RUN_STORE_UNAVAILABLE", "no source of randomness"))?;
    Ok(hex::encode(raw))
}

// -------------------------------------------------------------- run store

/// What the store needs to know about a value to keep to its byte cap.
pub trait Weigh {
    fn weigh(&self) -> usize;
}

#[derive(Debug, Clone, Copy)]
pub struct StoreLimits {
    pub max_entries: usize,
    pub max_bytes: usize,
    pub max_per_user: usize,
    pub ttl_secs: u64,
}

impl Default for StoreLimits {
    fn default() -> Self {
        Self {
            max_entries: 512,
            max_bytes: 64 * 1024 * 1024,
            max_per_user: 32,
            ttl_secs: RUN_TTL_SECS,
        }
    }
}

struct Entry<T> {
    owner: UserId,
    expires: u64,
    bytes: usize,
    value: T,
}

struct StoreInner<T> {
    entries: HashMap<String, Entry<T>>,
    bytes: usize,
}

/// Runs held in memory for their TTL, owned by one user each. Single instance
/// only: lost on restart.
pub struct RunStore<T> {
    clock: Arc<dyn Clock>,
    limits: StoreLimits,
    inner: Mutex<StoreInner<T>>,
}

fn random_id() -> Result<String, Denial> {
    let mut raw = [0u8; 16];
    getrandom::getrandom(&mut raw).map_err(|_| {
        Denial::new(
            "RUN_STORE_UNAVAILABLE",
            "no source of randomness for run ids",
        )
    })?;
    Ok(hex::encode(raw))
}

impl<T: Weigh> RunStore<T> {
    pub fn new(limits: StoreLimits, clock: Arc<dyn Clock>) -> Self {
        Self {
            clock,
            limits,
            inner: Mutex::new(StoreInner {
                entries: HashMap::new(),
                bytes: 0,
            }),
        }
    }

    fn sweep(&self, st: &mut StoreInner<T>) {
        let now = self.clock.now_secs();
        let dead: Vec<String> = st
            .entries
            .iter()
            .filter(|(_, e)| e.expires <= now)
            .map(|(k, _)| k.clone())
            .collect();
        for k in dead {
            if let Some(e) = st.entries.remove(&k) {
                st.bytes = st.bytes.saturating_sub(e.bytes);
            }
        }
    }

    /// A fresh random run id (128 bits), not yet stored.
    pub fn fresh_id(&self) -> Result<String, Denial> {
        random_id()
    }

    /// Store a new run under a fresh random id, owned by `owner`. Refused when
    /// the store, or this user's share of it, is full.
    pub fn insert(&self, owner: &UserId, value: T) -> Result<String, Denial> {
        let id = random_id()?;
        self.insert_with_id(id, owner, value)
    }

    /// Store a run under an id from [`fresh_id`](Self::fresh_id), for a value
    /// that has to carry its own id.
    pub fn insert_with_id(&self, id: String, owner: &UserId, value: T) -> Result<String, Denial> {
        let mut st = lock(&self.inner);
        self.sweep(&mut st);
        let bytes = value.weigh();
        let mine = st.entries.values().filter(|e| &e.owner == owner).count();
        if mine >= self.limits.max_per_user {
            return Err(Denial::new(
                "RUN_STORE_FULL",
                "you have too many runs held right now; they expire two hours after they are made",
            ));
        }
        if st.entries.len() >= self.limits.max_entries
            || st.bytes.saturating_add(bytes) > self.limits.max_bytes
        {
            return Err(Denial::new(
                "RUN_STORE_FULL",
                "the engine is holding as many runs as it can; try again shortly",
            ));
        }
        if st.entries.contains_key(&id) {
            return Err(Denial::new("RUN_STORE_UNAVAILABLE", "run id collision"));
        }
        st.bytes += bytes;
        let expires = self.clock.now_secs().saturating_add(self.limits.ttl_secs);
        st.entries.insert(
            id.clone(),
            Entry {
                owner: owner.clone(),
                expires,
                bytes,
                value,
            },
        );
        Ok(id)
    }

    /// Read or change a run. `None` for a missing, expired or foreign id, so
    /// the three look the same to the caller.
    pub fn with<R>(&self, id: &str, owner: &UserId, f: impl FnOnce(&mut T) -> R) -> Option<R> {
        let mut st = lock(&self.inner);
        self.sweep(&mut st);
        let e = st.entries.get_mut(id).filter(|e| &e.owner == owner)?;
        let out = f(&mut e.value);
        let new_bytes = e.value.weigh();
        let old = std::mem::replace(&mut e.bytes, new_bytes);
        st.bytes = st.bytes.saturating_sub(old).saturating_add(new_bytes);
        Some(out)
    }

    pub fn len(&self) -> usize {
        lock(&self.inner).entries.len()
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    pub fn bytes(&self) -> usize {
        lock(&self.inner).bytes
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn user(n: &str) -> UserId {
        UserId::parse(Some(n)).unwrap()
    }

    fn ledger(cfg: PolicyConfig) -> (Ledger, Arc<ManualClock>) {
        let clock = ManualClock::new(10 * DAY_SECS + 5);
        (Ledger::new(cfg, clock.clone()), clock)
    }

    fn sponsor(per_user: u64, global: u64) -> PolicyConfig {
        PolicyConfig {
            sponsor_on: true,
            sponsor_per_user_day: per_user,
            sponsor_global_day: global,
            ..PolicyConfig::default()
        }
    }

    fn reserved(b: Begin) -> Reservation {
        match b {
            Begin::Reserved(r) => r,
            Begin::Replay(_) => panic!("replay"),
            Begin::InFlight => panic!("in flight"),
            Begin::KeyReused => panic!("key reused"),
            Begin::Denied(d) => panic!("denied {}", d.code),
        }
    }

    fn denied(b: Begin) -> &'static str {
        match b {
            Begin::Denied(d) => d.code,
            Begin::Reserved(_) => "reserved",
            Begin::Replay(_) => "replay",
            Begin::InFlight => "in_flight",
            Begin::KeyReused => "key_reused",
        }
    }

    #[test]
    fn defaults_are_closed() {
        let cfg = PolicyConfig::from_lookup(|_| None);
        assert!(!cfg.sponsor_on && !cfg.review_enabled);
        assert_eq!(
            (
                cfg.sponsor_per_user_day,
                cfg.sponsor_global_day,
                cfg.byok_per_user_day
            ),
            (0, 0, 50)
        );
        let (l, _) = ledger(cfg);
        assert_eq!(
            l.funding_for(&user("u1"), false).unwrap_err().code,
            "WORKBENCH_KEY_REQUIRED"
        );
        assert_eq!(l.funding_for(&user("u1"), true).unwrap(), Funding::Byok);
    }

    #[test]
    fn env_parsing_reads_on_and_integers_only() {
        let env = |name: &str| match name {
            "PFP_SPONSOR_MODE" => Some(" ON ".to_owned()),
            "PFP_SPONSOR_CALLS_PER_USER_DAY" => Some("3".to_owned()),
            "PFP_SPONSOR_CALLS_GLOBAL_DAY" => Some("many".to_owned()),
            "PFP_BYOK_CALLS_PER_USER_DAY" => Some("7".to_owned()),
            "PFP_REVIEW_ENABLED" => Some("yes".to_owned()),
            _ => None,
        };
        let cfg = PolicyConfig::from_lookup(env);
        assert!(cfg.sponsor_on);
        assert!(!cfg.review_enabled, "only `on` enables review");
        assert_eq!(
            (
                cfg.sponsor_per_user_day,
                cfg.sponsor_global_day,
                cfg.byok_per_user_day
            ),
            (3, 0, 7)
        );
    }

    #[test]
    fn sponsor_mode_on_with_zero_limits_still_has_no_room() {
        let (l, _) = ledger(sponsor(0, 0));
        assert_eq!(
            l.funding_for(&user("u1"), false).unwrap_err().code,
            "SPONSOR_USER_CAP"
        );
        let (l, _) = ledger(sponsor(2, 0));
        assert_eq!(
            l.funding_for(&user("u1"), false).unwrap_err().code,
            "SPONSOR_GLOBAL_CAP"
        );
        let (l, _) = ledger(sponsor(2, 2));
        assert_eq!(l.funding_for(&user("u1"), false).unwrap(), Funding::Sponsor);
    }

    #[test]
    fn identity_is_hashed_bounded_and_required() {
        assert_eq!(UserId::parse(None).unwrap_err().code, "USER_REQUIRED");
        assert_eq!(UserId::parse(Some("  ")).unwrap_err().code, "USER_REQUIRED");
        assert_eq!(UserId::parse(Some("a b")).unwrap_err().code, "USER_INVALID");
        assert_eq!(
            UserId::parse(Some(&"x".repeat(MAX_USER_BYTES + 1)))
                .unwrap_err()
                .code,
            "USER_INVALID"
        );
        let id = user("user_2abc");
        assert!(!format!("{id:?}").contains("user_2abc"));
        assert_eq!(id, user("user_2abc"));
        assert_ne!(id, user("user_2abd"));
    }

    #[test]
    fn one_call_in_flight_per_user() {
        let (l, _) = ledger(PolicyConfig::default());
        let u = user("u1");
        let r = reserved(l.begin(&u, Funding::Byok, None));
        assert_eq!(denied(l.begin(&u, Funding::Byok, None)), "CALL_IN_FLIGHT");
        reserved(l.begin(&user("u2"), Funding::Byok, None)).settle(Settlement::Answered, None);
        r.settle(Settlement::Answered, None);
        reserved(l.begin(&u, Funding::Byok, None)).settle(Settlement::Answered, None);
    }

    #[test]
    fn per_user_and_global_caps_hold_and_roll_at_midnight_utc() {
        let (l, clock) = ledger(sponsor(1, 2));
        for (name, outcome) in [
            ("a", "reserved"),
            ("a", "SPONSOR_USER_CAP"),
            ("b", "reserved"),
            ("c", "SPONSOR_GLOBAL_CAP"),
        ] {
            let b = l.begin(&user(name), Funding::Sponsor, None);
            let got = denied(b);
            assert_eq!(got, outcome, "{name}");
        }
        // The two reservations above were dropped unsettled: they stay counted.
        assert_eq!(l.global_calls(Funding::Sponsor), 2);
        clock.advance(DAY_SECS);
        assert_eq!(l.global_calls(Funding::Sponsor), 0);
        reserved(l.begin(&user("c"), Funding::Sponsor, None)).settle(Settlement::Answered, None);
    }

    #[test]
    fn byok_cap_is_per_user_and_does_not_touch_the_sponsor_count() {
        let cfg = PolicyConfig {
            byok_per_user_day: 2,
            ..sponsor(5, 5)
        };
        let (l, _) = ledger(cfg);
        let u = user("u1");
        for _ in 0..2 {
            reserved(l.begin(&u, Funding::Byok, None)).settle(Settlement::Answered, None);
        }
        assert_eq!(denied(l.begin(&u, Funding::Byok, None)), "USER_DAILY_CAP");
        assert_eq!(l.global_calls(Funding::Sponsor), 0);
        reserved(l.begin(&u, Funding::Sponsor, None)).settle(Settlement::Answered, None);
    }

    #[test]
    fn a_call_never_sent_gives_its_count_back_and_frees_the_key() {
        let (l, _) = ledger(sponsor(1, 1));
        let u = user("u1");
        reserved(l.begin(&u, Funding::Sponsor, Some(("k1", "run_a"))))
            .settle(Settlement::NotSent, None);
        assert_eq!(l.usage(&u, Funding::Sponsor), (0, 0));
        reserved(l.begin(&u, Funding::Sponsor, Some(("k1", "run_a"))))
            .settle(Settlement::Answered, Some(json!({"ok": 1})));
    }

    #[test]
    fn an_unknown_outcome_stays_counted_and_replays_without_a_second_call() {
        let (l, _) = ledger(sponsor(1, 1));
        let u = user("u1");
        reserved(l.begin(&u, Funding::Sponsor, Some(("k1", "run_a")))).settle(
            Settlement::OutcomeUnknown,
            Some(json!({"detail_code": "PFP_OUTCOME_UNKNOWN"})),
        );
        assert_eq!(l.usage(&u, Funding::Sponsor), (1, 1));
        match l.begin(&u, Funding::Sponsor, Some(("k1", "run_a"))) {
            Begin::Replay(v) => assert_eq!(v["detail_code"], "PFP_OUTCOME_UNKNOWN"),
            _ => panic!("a repeat must replay"),
        }
        assert_eq!(
            denied(l.begin(&u, Funding::Sponsor, Some(("k2", "run_a")))),
            "SPONSOR_USER_CAP"
        );
        assert_eq!(l.global_calls(Funding::Sponsor), 1);
    }

    #[test]
    fn idempotency_replays_even_after_the_cap_and_refuses_a_key_for_another_run() {
        let (l, _) = ledger(PolicyConfig {
            byok_per_user_day: 1,
            ..PolicyConfig::default()
        });
        let u = user("u1");
        let r = reserved(l.begin(&u, Funding::Byok, Some(("k", "run_a"))));
        assert_eq!(
            denied(l.begin(&u, Funding::Byok, Some(("k", "run_a")))),
            "in_flight"
        );
        r.settle(Settlement::Answered, Some(json!({"n": 1})));
        assert_eq!(
            denied(l.begin(&u, Funding::Byok, Some(("k", "run_a")))),
            "replay"
        );
        assert_eq!(
            denied(l.begin(&u, Funding::Byok, Some(("k", "run_b")))),
            "key_reused"
        );
        // Another user's identical key is a different key.
        assert_eq!(
            denied(l.begin(&user("u2"), Funding::Byok, Some(("k", "run_b")))),
            "reserved"
        );
    }

    #[test]
    fn idempotency_records_expire() {
        let (l, clock) = ledger(PolicyConfig::default());
        let u = user("u1");
        reserved(l.begin(&u, Funding::Byok, Some(("k", "run_a"))))
            .settle(Settlement::Answered, Some(json!(1)));
        clock.advance(RUN_TTL_SECS + 1);
        reserved(l.begin(&u, Funding::Byok, Some(("k", "run_b"))))
            .settle(Settlement::Answered, None);
    }

    #[test]
    fn a_dropped_reservation_is_an_unknown_outcome_not_a_free_call() {
        let (l, _) = ledger(sponsor(2, 2));
        let u = user("u1");
        drop(reserved(l.begin(&u, Funding::Sponsor, None)));
        assert_eq!(l.usage(&u, Funding::Sponsor), (1, 1));
        reserved(l.begin(&u, Funding::Sponsor, None)).settle(Settlement::Answered, None);
    }

    #[test]
    fn racing_threads_cannot_pass_the_global_cap() {
        let (l, _) = ledger(sponsor(10, 5));
        let admitted = Arc::new(AtomicU64::new(0));
        let handles: Vec<_> = (0..32)
            .map(|i| {
                let (l, admitted) = (l.clone(), admitted.clone());
                std::thread::spawn(move || {
                    if let Begin::Reserved(r) =
                        l.begin(&user(&format!("user{i}")), Funding::Sponsor, None)
                    {
                        admitted.fetch_add(1, Ordering::SeqCst);
                        std::thread::sleep(std::time::Duration::from_millis(5));
                        r.settle(Settlement::Answered, None);
                    }
                })
            })
            .collect();
        for h in handles {
            h.join().unwrap();
        }
        assert_eq!(admitted.load(Ordering::SeqCst), 5);
        assert_eq!(l.global_calls(Funding::Sponsor), 5);
    }

    struct Blob(usize);
    impl Weigh for Blob {
        fn weigh(&self) -> usize {
            self.0
        }
    }

    fn store(limits: StoreLimits) -> (RunStore<Blob>, Arc<ManualClock>) {
        let clock = ManualClock::new(1_000);
        (RunStore::new(limits, clock.clone()), clock)
    }

    #[test]
    fn rfc3339_matches_known_instants() {
        assert_eq!(rfc3339_utc(0), "1970-01-01T00:00:00Z");
        assert_eq!(rfc3339_utc(1_700_000_000), "2023-11-14T22:13:20Z");
        assert_eq!(rfc3339_utc(951_782_400), "2000-02-29T00:00:00Z");
        assert_eq!(rfc3339_utc(1_803_000_000), "2027-02-19T01:20:00Z");
    }

    #[test]
    fn run_ids_are_random_128_bit_and_owned() {
        let (s, _) = store(StoreLimits::default());
        let (a, b) = (user("a"), user("b"));
        let id = s.insert(&a, Blob(10)).unwrap();
        assert!(
            id.len() == 32
                && id
                    .bytes()
                    .all(|c| c.is_ascii_digit() || (b'a'..=b'f').contains(&c))
        );
        assert_ne!(id, s.insert(&a, Blob(10)).unwrap());
        assert_eq!(s.with(&id, &a, |v| v.0), Some(10));
        assert_eq!(
            s.with(&id, &b, |v| v.0),
            None,
            "another user's run looks missing"
        );
        assert_eq!(s.with("run_missing", &a, |v| v.0), None);
    }

    #[test]
    fn runs_expire_after_the_ttl_and_free_their_bytes() {
        let (s, clock) = store(StoreLimits::default());
        let a = user("a");
        let id = s.insert(&a, Blob(100)).unwrap();
        assert_eq!(s.bytes(), 100);
        clock.advance(RUN_TTL_SECS - 1);
        assert!(s.with(&id, &a, |_| ()).is_some());
        clock.advance(1);
        assert!(s.with(&id, &a, |_| ()).is_none());
        assert_eq!((s.len(), s.bytes()), (0, 0));
    }

    #[test]
    fn the_store_is_bounded_in_entries_bytes_and_per_user() {
        let limits = StoreLimits {
            max_entries: 3,
            max_bytes: 100,
            max_per_user: 2,
            ttl_secs: 60,
        };
        let (s, _) = store(limits);
        let (a, b) = (user("a"), user("b"));
        s.insert(&a, Blob(10)).unwrap();
        s.insert(&a, Blob(10)).unwrap();
        assert_eq!(
            s.insert(&a, Blob(10)).unwrap_err().code,
            "RUN_STORE_FULL",
            "per-user cap"
        );
        s.insert(&b, Blob(10)).unwrap();
        assert_eq!(
            s.insert(&b, Blob(10)).unwrap_err().code,
            "RUN_STORE_FULL",
            "entry cap"
        );
        let (s, _) = store(StoreLimits {
            max_entries: 10,
            max_bytes: 100,
            max_per_user: 10,
            ttl_secs: 60,
        });
        s.insert(&a, Blob(60)).unwrap();
        assert_eq!(
            s.insert(&a, Blob(41)).unwrap_err().code,
            "RUN_STORE_FULL",
            "byte cap"
        );
        s.insert(&a, Blob(40)).unwrap();
    }

    #[test]
    fn growth_inside_a_run_counts_against_the_byte_cap() {
        let (s, _) = store(StoreLimits {
            max_entries: 10,
            max_bytes: 100,
            max_per_user: 10,
            ttl_secs: 60,
        });
        let a = user("a");
        let id = s.insert(&a, Blob(10)).unwrap();
        s.with(&id, &a, |v| v.0 = 95);
        assert_eq!(s.bytes(), 95);
        assert_eq!(s.insert(&a, Blob(10)).unwrap_err().code, "RUN_STORE_FULL");
    }
    fn work_cfg(users: &[&str], cents: u64) -> PolicyConfig {
        PolicyConfig {
            work_on: true,
            work_users: users.iter().map(|u| user(u)).collect(),
            work_cents_per_day: cents,
            ..PolicyConfig::default()
        }
    }

    #[test]
    fn work_user_list_is_comma_separated_clerk_ids_and_drops_bad_entries() {
        let set = work_user_set("user_a, user_b,,bad id with spaces,user_a");
        assert_eq!(set.len(), 2);
        assert!(set.contains(&user("user_a")) && set.contains(&user("user_b")));
        assert!(work_user_set("").is_empty());
    }

    #[test]
    fn work_defaults_fund_nothing() {
        let c = PolicyConfig::from_lookup(|_| None);
        assert!(!c.work_on && c.work_users.is_empty() && c.work_cents_per_day == 0);
        assert_eq!(c.work_cap_microusd(), 0);
        assert!(!c.work_allows(&user("a")));
    }

    #[test]
    fn work_env_vars_are_read() {
        let c = PolicyConfig::from_lookup(|k| match k {
            "PFP_WORK_MODE" => Some("on".to_owned()),
            "PFP_WORK_USERS" => Some("u1,u2".to_owned()),
            "PFP_WORK_CENTS_PER_DAY" => Some("250".to_owned()),
            "PFP_WORK_MODEL" => Some("claude-haiku-5-5".to_owned()),
            _ => None,
        });
        assert!(c.work_on && c.work_allows(&user("u2")) && !c.work_allows(&user("u3")));
        assert_eq!(c.work_cap_microusd(), 2_500_000);
        assert_eq!(c.work_model, "claude-haiku-5-5");
    }

    #[test]
    fn work_checks_are_mode_then_allowlist() {
        let (off, _) = ledger(PolicyConfig::default());
        assert_eq!(off.work_open(&user("a")).unwrap_err().code, "WORK_MODE_OFF");
        let (l, _) = ledger(work_cfg(&["a"], 1));
        assert!(l.work_open(&user("a")).is_ok());
        assert_eq!(
            l.work_open(&user("b")).unwrap_err().code,
            "WORK_USER_NOT_ALLOWED"
        );
        let (nobody, _) = ledger(work_cfg(&[], 1));
        assert_eq!(
            nobody.work_open(&user("a")).unwrap_err().code,
            "WORK_USER_NOT_ALLOWED"
        );
    }

    #[test]
    fn begin_spend_reserves_against_the_cap_and_refuses_what_would_pass_it() {
        let (l, _) = ledger(work_cfg(&["a", "b"], 1)); // 10 000 micro-USD
        let a = reserved(l.begin_spend(&user("a"), Funding::Work, None, 6_000));
        assert_eq!(l.work_spent_microusd(), 6_000);
        assert_eq!(a.reserved_microusd(), 6_000);
        // A different user cannot take the rest if it does not fit.
        assert_eq!(
            denied(l.begin_spend(&user("b"), Funding::Work, None, 4_001)),
            "WORK_DAILY_CAP"
        );
        let b = reserved(l.begin_spend(&user("b"), Funding::Work, None, 4_000));
        assert_eq!(l.work_spent_microusd(), 10_000);
        assert!(!l.work_has_room());
        drop((a, b));
    }

    #[test]
    fn settle_spend_goes_down_to_actual_and_keeps_the_reservation_when_unknown() {
        let (l, _) = ledger(work_cfg(&["a"], 10));
        let r = reserved(l.begin_spend(&user("a"), Funding::Work, None, 30_000));
        assert_eq!(
            r.settle_spend(Settlement::Answered, None, Some(5_400)),
            5_400
        );
        assert_eq!(l.work_spent_microusd(), 5_400);
        // Answered but not priced: the reservation stays.
        let r = reserved(l.begin_spend(&user("a"), Funding::Work, None, 30_000));
        assert_eq!(r.settle_spend(Settlement::Answered, None, None), 30_000);
        assert_eq!(l.work_spent_microusd(), 35_400);
        // Outcome unknown keeps it even if a price were offered.
        let r = reserved(l.begin_spend(&user("a"), Funding::Work, None, 20_000));
        assert_eq!(
            r.settle_spend(Settlement::OutcomeUnknown, None, Some(1)),
            20_000
        );
        assert_eq!(l.work_spent_microusd(), 55_400);
        // Nothing sent gives it all back.
        let r = reserved(l.begin_spend(&user("a"), Funding::Work, None, 20_000));
        assert_eq!(r.settle_spend(Settlement::NotSent, None, None), 0);
        assert_eq!(l.work_spent_microusd(), 55_400);
        // An abandoned reservation stays charged.
        let r = reserved(l.begin_spend(&user("a"), Funding::Work, None, 1_000));
        drop(r);
        assert_eq!(l.work_spent_microusd(), 56_400);
    }

    #[test]
    fn work_spend_resets_when_the_utc_day_rolls() {
        let (l, clock) = ledger(work_cfg(&["a"], 1));
        let r = reserved(l.begin_spend(&user("a"), Funding::Work, None, 9_000));
        drop(r);
        assert_eq!(
            denied(l.begin_spend(&user("a"), Funding::Work, None, 9_000)),
            "WORK_DAILY_CAP"
        );
        clock.advance(DAY_SECS);
        assert_eq!(l.work_spent_microusd(), 0);
        assert!(
            !denied(l.begin_spend(&user("a"), Funding::Work, None, 9_000)).starts_with("WORK_")
        );
    }

    #[test]
    fn work_calls_do_not_use_the_sponsor_or_byok_counts() {
        let (l, _) = ledger(PolicyConfig {
            sponsor_on: true,
            sponsor_per_user_day: 1,
            sponsor_global_day: 1,
            ..work_cfg(&["a"], 5)
        });
        reserved(l.begin_spend(&user("a"), Funding::Work, None, 100)).settle_spend(
            Settlement::Answered,
            None,
            Some(100),
        );
        assert_eq!(l.usage(&user("a"), Funding::Sponsor), (0, 0));
        assert_eq!(l.global_calls(Funding::Sponsor), 0);
    }
}
