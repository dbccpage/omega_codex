//! HTTP front for the engine: `POST /v1/analyze`, `POST /v1/workbench/*`,
//! `POST /v1/review/*` (off unless `PFP_REVIEW_ENABLED=on`), `GET /healthz`.
//!
//! Every request except `/healthz` must carry `Authorization: Bearer
//! <PFP_ENGINE_TOKEN>`, which only the website's server holds; the browser never
//! talks to this service. The website also sends `X-Anomalon-User`, the signed-in
//! user's id; the engine reads it only on a Bearer-authenticated request and uses
//! it for ownership and quotas.
//!
//! Who pays for a live call: the caller's own OpenRouter key, forwarded in
//! `X-OpenRouter-Key`, or else, only when the host has switched sponsor mode on
//! and there is room, the host key. There is no other fallback: with neither,
//! the request runs offline and says why. Every live call goes through the
//! [`Ledger`](crate::policy::Ledger). A key is used for that request only and is
//! never logged or returned.
//!
//! Two funded lanes sit on top of that. The sponsor lane dispatches only free
//! OpenRouter models (`SPONSOR_FREE_ONLY` otherwise, before any dispatch). The
//! work lane (`provider: "anthropic"` on a workbench call) serves allowlisted
//! users with the host's Anthropic key under a hard daily spend cap; see
//! [`App::guarded_work_call`]. AuthorityEffect: None.

use crate::model::{self, Dispatched, DynClient, ModelOutcome, DEFAULT_MODEL};
use crate::policy::{
    self, Begin, Clock, Denial, Funding, Ledger, PolicyConfig, RunStore, StoreLimits, SystemClock,
    UserId,
};
use crate::public_runs::{task_for_path, PublicRunStore, RecordedTurn, RetainedRequest};
use crate::review;
use crate::run::{self, refusal};
use crate::work::{self, DiscardSink, RedactingClient, WorkPrices};
use crate::workbench_routes::{self, RunEntry};
use symbol_game_runtime::pfp_task_turn::PreparedTaskTurn;
use woland::providers::anthropic::request::AdvisorPairings;
use woland::providers::anthropic::transport::{worst_case, AnthropicMessagesTransport};
use woland::providers::credentials::{
    resolve_inherited_key, AnthropicApiKey, ApiKey, KEY_NAME,
};
use woland::providers::transport::{HttpClient, OpenRouterTransport, VerifiedHttpClient};
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use std::cell::RefCell;
use std::collections::BTreeMap;
use std::io::Read;
use std::sync::Arc;
use std::time::Duration;
use tiny_http::{Header, Method, Request, Response, Server};

pub const MAX_BODY_BYTES: usize = 64 * 1024;
/// A workbench body carries a seed (16 KiB) and may carry a pasted reply.
pub const MAX_WORKBENCH_BODY_BYTES: usize = 128 * 1024;
/// A review assembly carries the paper and every stored reply.
pub const MAX_REVIEW_BODY_BYTES: usize = 2 * 1024 * 1024;
pub const USER_KEY_HEADER: &str = "X-OpenRouter-Key";
pub const USER_ID_HEADER: &str = "X-Anomalon-User";
/// The retry key of a context request (EXE-02 deviation 4 of #1580).
pub const REQUEST_KEY_HEADER: &str = "Idempotency-Key";
pub const WORKERS: usize = 4;
/// Request timeout for the one provider call.
pub const PROVIDER_TIMEOUT_SECS: u64 = 120;

pub struct Config {
    pub token_digest: [u8; 32],
    pub model: String,
    pub policy: PolicyConfig,
}

impl Config {
    pub fn from_env() -> Result<Self, String> {
        let token = std::env::var("PFP_ENGINE_TOKEN").unwrap_or_default();
        let model = std::env::var("PFP_ENGINE_MODEL").unwrap_or_else(|_| DEFAULT_MODEL.to_owned());
        Self::new(&token, &model, PolicyConfig::from_env())
    }

    pub fn new(token: &str, model: &str, policy: PolicyConfig) -> Result<Self, String> {
        if token.len() < 24 {
            return Err(
                "PFP_ENGINE_TOKEN must be set to a secret of at least 24 characters".into(),
            );
        }
        if !model::is_free(model) {
            return Err(format!(
                "PFP_ENGINE_MODEL={model} is not a free model; refusing to start"
            ));
        }
        Ok(Self {
            token_digest: Sha256::digest(token.as_bytes()).into(),
            model: model.to_owned(),
            policy,
        })
    }
}

/// The request headers the engine reads. The key is held as text only until
/// it is wrapped in an `ApiKey`; this type has no `Debug` output of its own.
#[derive(Default, Clone)]
pub struct Headers {
    pub authorization: Option<String>,
    pub user_key: Option<String>,
    pub user: Option<String>,
    /// `Idempotency-Key`: a context request with a key is served at most
    /// once per operator; a retry gets the stored answer.
    pub request_key: Option<String>,
}

impl std::fmt::Debug for Headers {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("Headers(redacted)")
    }
}

impl Headers {
    fn from_request(req: &Request) -> Self {
        fn get(req: &Request, name: &str) -> Option<String> {
            req.headers()
                .iter()
                .find(|h| h.field.as_str().as_str().eq_ignore_ascii_case(name))
                .map(|h| h.value.as_str().to_owned())
        }
        Self {
            authorization: get(req, "Authorization"),
            user_key: get(req, USER_KEY_HEADER),
            user: get(req, USER_ID_HEADER),
            request_key: get(req, REQUEST_KEY_HEADER),
        }
    }
}

/// What the app needs from the outside world, replaceable in tests.
#[derive(Clone)]
pub struct Deps {
    pub clock: Arc<dyn Clock>,
    /// A new HTTP client for one provider call.
    pub client: Arc<dyn Fn() -> Result<Box<dyn HttpClient + Send>, String> + Send + Sync>,
    /// The host's own OpenRouter key; asked for only under the sponsor policy.
    pub host_key: Arc<dyn Fn() -> Option<ApiKey> + Send + Sync>,
    /// The host's Anthropic key (`ANTHROPIC_API_KEY`); asked for only by the
    /// work lane, and only for a user the lane's mode and allowlist admit.
    pub anthropic_key: Arc<dyn Fn() -> Option<AnthropicApiKey> + Send + Sync>,
}

impl Deps {
    pub fn live() -> Self {
        Self {
            clock: Arc::new(SystemClock),
            client: Arc::new(|| {
                VerifiedHttpClient::new(Duration::from_secs(PROVIDER_TIMEOUT_SECS))
                    .map(|c| Box::new(c) as Box<dyn HttpClient + Send>)
                    .map_err(|r| r.message)
            }),
            host_key: Arc::new(|| resolve_inherited_key(None).ok()),
            anthropic_key: Arc::new(|| AnthropicApiKey::from_process_env().ok()),
        }
    }
}

/// The result of asking the ledger-guarded call path to make one call.
pub enum Guarded {
    /// The call was attempted (or refused before sending); here is what came back.
    Done(ModelOutcome),
    /// The idempotency key already finished; the stored result.
    Replay(Value),
    /// The idempotency key is being served now.
    InFlight,
    /// The idempotency key belongs to another run.
    KeyReused,
    /// Not admitted: no key, no room, or a call already running.
    Denied(Denial),
}

/// Which funded lane a workbench call asks for.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Provider {
    /// The default: the caller's own key, or the sponsor policy, free models only.
    OpenRouter,
    /// The host-funded work lane.
    Anthropic,
}

impl Provider {
    pub fn parse(name: &str) -> Option<Self> {
        match name {
            "openrouter" => Some(Self::OpenRouter),
            "anthropic" => Some(Self::Anthropic),
            _ => None,
        }
    }
}

/// One funded lane as the prepare response reports it to its user. It never
/// names the allowlist: a user outside it sees only that the lane is not open
/// to them.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LaneStatus {
    pub lane: &'static str,
    pub provider: &'static str,
    pub model: String,
    pub available: bool,
    pub reason_code: String,
    pub reason: String,
}

pub struct App {
    pub cfg: Config,
    pub ledger: Ledger,
    pub runs: RunStore<RunEntry>,
    pub deps: Deps,
    /// The work lane's price catalog; an error here leaves the lane refusing
    /// `WORK_MODEL_UNPRICED`.
    pub prices: Result<WorkPrices, String>,
    /// Where public runs are kept; `None` keeps nothing (`PFP_ENGINE_RUN_DIR`
    /// unset).
    pub retention: Option<PublicRunStore>,
    /// Execution records for context routes (EXE-01); `None` keeps none and
    /// leaves `record_ref` null.
    pub records: Option<crate::context::record::ContextRecords>,
}

/// The live model steps of one request, in order.
type Turns = RefCell<Vec<RecordedTurn>>;

impl App {
    pub fn new(cfg: Config, deps: Deps) -> Self {
        let ledger = Ledger::new(cfg.policy.clone(), deps.clock.clone());
        let runs = RunStore::new(StoreLimits::default(), deps.clock.clone());
        Self {
            cfg,
            ledger,
            runs,
            deps,
            prices: WorkPrices::embedded(),
            retention: None,
            records: None,
        }
    }

    /// Record every context request under `records` (EXE-01).
    pub fn with_records(mut self, records: crate::context::record::ContextRecords) -> Self {
        self.records = Some(records);
        self
    }

    /// Keep every public run under `store`.
    pub fn with_retention(mut self, store: PublicRunStore) -> Self {
        self.retention = Some(store);
        self
    }

    /// Compare digests, so the comparison time does not depend on the token.
    pub fn authorized(&self, h: &Headers) -> bool {
        h.authorization
            .as_deref()
            .and_then(|a| a.strip_prefix("Bearer "))
            .map(|t| {
                let d: [u8; 32] = Sha256::digest(t.as_bytes()).into();
                d.iter()
                    .zip(self.cfg.token_digest.iter())
                    .fold(0u8, |acc, (a, b)| acc | (a ^ b))
                    == 0
            })
            .unwrap_or(false)
    }

    /// The signed-in user. Read only after the Bearer token has been checked.
    pub fn user(&self, h: &Headers) -> Result<UserId, Denial> {
        UserId::parse(h.user.as_deref())
    }

    /// The one guarded provider call: pick the funding, reserve before
    /// dispatch, send once through the repository's single call site, settle
    /// after. `idem` is `(key, run)`; a repeat of a finished key returns what
    /// `store` built from the first outcome, and a repeat of a running one
    /// returns `InFlight`, in both cases without a second dispatch.
    pub fn guarded_call(
        &self,
        user: &UserId,
        user_key_text: Option<&str>,
        idem: Option<(&str, &str)>,
        turn: &PreparedTaskTurn,
        store: impl FnOnce(&ModelOutcome) -> Value,
    ) -> Guarded {
        self.guarded_openrouter(
            user,
            user_key_text,
            idem,
            turn,
            self.cfg.model.as_str(),
            store,
        )
    }

    /// [`guarded_call`](Self::guarded_call) for an explicit OpenRouter model id.
    /// The configured model is always free (the engine refuses to start
    /// otherwise); the parameter exists so the sponsor guard is checked here,
    /// where the host key is spent, and not only at startup.
    pub fn guarded_openrouter(
        &self,
        user: &UserId,
        user_key_text: Option<&str>,
        idem: Option<(&str, &str)>,
        turn: &PreparedTaskTurn,
        model_id: &str,
        store: impl FnOnce(&ModelOutcome) -> Value,
    ) -> Guarded {
        let funding = match (user_key_text.is_some(), self.cfg.policy.sponsor_on) {
            (true, _) => Funding::Byok,
            (false, true) => Funding::Sponsor,
            (false, false) => return Guarded::Denied(policy::key_required()),
        };
        // The host's key pays only for free models. Refused before the ledger
        // is touched and before the host key is read, so nothing is reserved
        // and nothing can be sent.
        if funding == Funding::Sponsor && !model::is_free(model_id) {
            return Guarded::Denied(Denial::new(
                "SPONSOR_FREE_ONLY",
                "sponsored calls dispatch only free OpenRouter models (openrouter/free, or an id ending in :free); add your own OpenRouter key to use another model",
            ));
        }
        let reservation = match self.ledger.begin(user, funding, idem) {
            Begin::Reserved(r) => r,
            Begin::Replay(v) => return Guarded::Replay(v),
            Begin::InFlight => return Guarded::InFlight,
            Begin::KeyReused => return Guarded::KeyReused,
            Begin::Denied(d) => return Guarded::Denied(d),
        };
        // From here a reservation is held: every exit settles it.
        let key = match funding {
            Funding::Byok => user_key_text.map(user_key).and_then(Result::ok),
            Funding::Sponsor => (self.deps.host_key)(),
            // This path never selects the work lane; if it ever did, it has no key to send.
            Funding::Work => None,
        };
        let Some(key) = key else {
            reservation.settle(Dispatched::NotSent, None);
            let why = match funding {
                Funding::Byok => {
                    Denial::new("USER_KEY_INVALID", "the supplied OpenRouter key is empty")
                }
                Funding::Sponsor => Denial::new(
                    "SPONSOR_KEY_UNAVAILABLE",
                    "sponsor mode is on but the host has no OpenRouter key set",
                ),
                Funding::Work => Denial::new(
                    "WORK_KEY_MISSING",
                    "the work lane is dispatched only by its own call path",
                ),
            };
            return Guarded::Denied(why);
        };
        let client = match (self.deps.client)() {
            Ok(c) => c,
            Err(e) => {
                reservation.settle(Dispatched::NotSent, None);
                return Guarded::Done(ModelOutcome::not_called_with(
                    model_id,
                    "TRANSPORT_CONFIG_INVALID",
                    &e,
                ));
            }
        };
        let mut transport = OpenRouterTransport::new(key, RedactingClient::new(DynClient(client)));
        let mut outcome = model::call(&mut transport, model_id, turn);
        let how = outcome.dispatched();
        if how != Dispatched::NotSent {
            outcome.funding_lane = Some(funding.lane());
            outcome.provider = Some(funding.provider());
        }
        let stored = store(&outcome);
        reservation.settle(how, Some(stored));
        Guarded::Done(outcome)
    }

    /// The worst case of one work call in micro-USD, from the price catalog:
    /// `Err` when the catalog does not list the model, has no live price for it
    /// now, or the request cannot be built. Pure; reserves nothing.
    pub fn work_quote(&self, system: &str, user: &str, model_id: &str) -> Result<u64, Denial> {
        let unpriced = |m: String| Denial::new("WORK_MODEL_UNPRICED", m);
        let prices = self
            .prices
            .as_ref()
            .map_err(|e| unpriced(format!("the work price catalog is unusable: {e}")))?;
        if !prices.lists(model_id) {
            return Err(unpriced(format!("model {model_id} is not in the work price catalog, so no cost can be reserved for it")));
        }
        let request = work::messages_request_text(system, user, model_id);
        let (body, _) = request
            .build(&AdvisorPairings::default())
            .map_err(|r| unpriced(format!("{}: {}", r.code, r.message)))?;
        let at = work::price_time(self.deps.clock.now_secs());
        worst_case(&request, &body, prices.table(), &at)
            .map(|q| q.total_microusd)
            .map_err(|r| unpriced(format!("{}: {}", r.code, r.message)))
    }

    /// Whether the work lane is open to this user, in the order of its codes:
    /// mode, allowlist, key, price, cap. Reads the host key only after the
    /// first two pass, and holds nothing.
    pub fn work_eligibility(&self, user: &UserId) -> Result<(), Denial> {
        self.ledger.work_open(user)?;
        if (self.deps.anthropic_key)().is_none() {
            return Err(Denial::new(
                "WORK_KEY_MISSING",
                "the work lane is on but the host has no Anthropic key set",
            ));
        }
        self.work_quote("x", "x", &self.cfg.policy.work_model)?;
        if !self.ledger.work_has_room() {
            return Err(policy::work_cap_denial());
        }
        Ok(())
    }

    /// The work lane's guarded call: Anthropic through the repository's single
    /// Anthropic call site, funded by the host key, under a hard daily cap.
    ///
    /// Order: mode, allowlist, key, price, then the worst case (request bytes
    /// plus the provider allowance as input tokens, and `max_tokens`, at the
    /// catalog price) is reserved against the cap; a call that would pass the
    /// cap is refused `WORK_DAILY_CAP` and nothing is sent. After the reply the
    /// reservation settles to the provider's reported usage when that can be
    /// priced exactly; otherwise, and whenever the outcome is unknown, the
    /// whole reservation stays charged.
    pub fn guarded_work_call(
        &self,
        user: &UserId,
        idem: Option<(&str, &str)>,
        turn: &PreparedTaskTurn,
        store: impl FnOnce(&ModelOutcome) -> Value,
    ) -> Guarded {
        let model_id = self.cfg.policy.work_model.as_str();
        if let Err(d) = self.ledger.work_open(user) {
            return Guarded::Denied(d);
        }
        let Some(key) = (self.deps.anthropic_key)() else {
            return Guarded::Denied(Denial::new(
                "WORK_KEY_MISSING",
                "the work lane is on but the host has no Anthropic key set",
            ));
        };
        let quote = match self.work_quote(&turn.system, &turn.user, model_id) {
            Ok(q) => q,
            Err(d) => return Guarded::Denied(d),
        };
        let reservation = match self.ledger.begin_spend(user, Funding::Work, idem, quote) {
            Begin::Reserved(r) => r,
            Begin::Replay(v) => return Guarded::Replay(v),
            Begin::InFlight => return Guarded::InFlight,
            Begin::KeyReused => return Guarded::KeyReused,
            Begin::Denied(d) => return Guarded::Denied(d),
        };
        // From here a reservation is held: every exit settles it.
        let prices = match &self.prices {
            Ok(p) => p,
            Err(_) => {
                reservation.settle(Dispatched::NotSent, None);
                return Guarded::Denied(Denial::new(
                    "WORK_MODEL_UNPRICED",
                    "the work price catalog is unusable",
                ));
            }
        };
        let client = match (self.deps.client)() {
            Ok(c) => c,
            Err(e) => {
                reservation.settle(Dispatched::NotSent, None);
                return Guarded::Done(ModelOutcome::not_called_with(
                    model_id,
                    "TRANSPORT_CONFIG_INVALID",
                    &e,
                ));
            }
        };
        let mut transport = AnthropicMessagesTransport::new(
            key,
            RedactingClient::new(DynClient(client)),
            DiscardSink,
            AdvisorPairings::default(),
        );
        let request = work::messages_request(turn, model_id);
        let at = work::price_time(self.deps.clock.now_secs());
        let reserved = reservation.reserved_microusd();
        let mut outcome = model::call_anthropic(
            &mut transport,
            &request,
            turn,
            prices.table(),
            &at,
            reserved,
            work::RAW_NAME,
        );
        let how = outcome.dispatched();
        if how != Dispatched::NotSent {
            outcome.funding_lane = Some(Funding::Work.lane());
            outcome.provider = Some(Funding::Work.provider());
            outcome.reserved_microusd = Some(reserved);
        }
        let stored = store(&outcome);
        let kept = reservation.settle_spend(how, Some(stored), outcome.cost_microusd);
        if how != Dispatched::NotSent {
            outcome.settled_microusd = Some(kept);
        }
        Guarded::Done(outcome)
    }

    /// Each funded lane as this user would meet it right now, for the prepare
    /// response. `default_lane` is the lane a live call without `provider` uses.
    pub fn lanes(&self, user: &UserId, has_user_key: bool) -> (&'static str, Vec<LaneStatus>) {
        let model = self.cfg.model.clone();
        let (default_lane, _) = match self.ledger.funding_for(user, has_user_key) {
            Ok(f) => (f.lane(), None::<()>),
            Err(_) => (prompt_workbench::LANE_OFFLINE, None),
        };
        let byok = match (has_user_key, self.ledger.room(user, Funding::Byok)) {
            (false, _) => (
                "WORKBENCH_KEY_REQUIRED",
                "no OpenRouter key of your own was sent with this request".to_owned(),
                false,
            ),
            (true, Ok(())) => (
                "BYOK_AVAILABLE",
                "your own OpenRouter key would pay for one free-model call".to_owned(),
                true,
            ),
            (true, Err(d)) => (d.code, d.message, false),
        };
        let sponsor = if !self.cfg.policy.sponsor_on {
            (
                "SPONSOR_MODE_OFF",
                "the host has not switched sponsored calls on".to_owned(),
                false,
            )
        } else {
            match self.ledger.room(user, Funding::Sponsor) {
                Ok(()) => (
                    "SPONSOR_AVAILABLE",
                    "the host would pay for one free-model call".to_owned(),
                    true,
                ),
                Err(d) => (d.code, d.message, false),
            }
        };
        let work = match self.work_eligibility(user) {
            Ok(()) => (
                "WORK_AVAILABLE",
                "the host's Anthropic key would pay for one call, under a daily spend cap"
                    .to_owned(),
                true,
            ),
            Err(d) => (d.code, d.message, false),
        };
        let row = |lane, provider, model: &str, (code, reason, available): (&str, String, bool)| {
            LaneStatus {
                lane,
                provider,
                model: model.to_owned(),
                available,
                reason_code: code.to_owned(),
                reason,
            }
        };
        (
            default_lane,
            vec![
                row(
                    prompt_workbench::LANE_BYOK,
                    "openrouter",
                    &model,
                    byok,
                ),
                row(
                    prompt_workbench::LANE_SPONSOR_FREE,
                    "openrouter",
                    &model,
                    sponsor,
                ),
                row(
                    prompt_workbench::LANE_WORK_ANTHROPIC,
                    "anthropic",
                    &self.cfg.policy.work_model,
                    work,
                ),
            ],
        )
    }

    /// The live model step for analyze and review: reservation, dispatch and
    /// settlement per call, typed `NOT_CALLED` when the call is not admitted.
    fn live_outcome(
        &self,
        user: &Result<UserId, Denial>,
        key: Option<&str>,
        turn: &PreparedTaskTurn,
    ) -> ModelOutcome {
        let model_id = &self.cfg.model;
        let user = match user {
            Ok(u) => u,
            Err(d) => return ModelOutcome::not_called_with(model_id, d.code, &d.message),
        };
        match self.guarded_call(user, key, None, turn, |_| Value::Null) {
            Guarded::Done(o) => o,
            Guarded::Denied(d) => ModelOutcome::not_called_with(model_id, d.code, &d.message),
            Guarded::Replay(_) | Guarded::InFlight | Guarded::KeyReused => {
                ModelOutcome::not_called_with(
                    model_id,
                    "CALL_IN_FLIGHT",
                    "another call for this user is still running",
                )
            }
        }
    }

    /// Route one request. Pure of the socket, so tests call it directly.
    ///
    /// With retention on, every authorized POST to a public path is kept as a
    /// sealed run folder and the response gains a `run_folder` anchor
    /// (`ANCHORED` or `UNANCHORED` with the reason). The anchor is added after
    /// the folder is sealed, so `response.json` holds the body without it.
    pub fn route(&self, method: &str, path: &str, h: &Headers, body: &[u8]) -> (u16, Value) {
        let turns = Turns::default();
        let (status, mut out) = self.route_inner(method, path, h, body, &turns);
        let Some(store) = &self.retention else {
            return (status, out);
        };
        if method != "POST" || task_for_path(path).is_none() || !self.authorized(h) {
            return (status, out);
        }
        let anchor = store.retain(&RetainedRequest {
            path,
            user: h.user.as_deref(),
            body,
            status,
            response: &out,
            turns: &turns.into_inner(),
            model: &self.cfg.model,
            now_secs: self.deps.clock.now_secs(),
        });
        if let Value::Object(map) = &mut out {
            map.insert("run_folder".to_owned(), anchor);
        }
        (status, out)
    }

    fn route_inner(
        &self,
        method: &str,
        path: &str,
        h: &Headers,
        body: &[u8],
        turns: &Turns,
    ) -> (u16, Value) {
        if method == "GET" && path == "/healthz" {
            return (
                200,
                json!({"status": "ok", "model": self.cfg.model, "authority_effect": "None"}),
            );
        }
        let is_review = path.starts_with("/v1/review/");
        let is_workbench = path.starts_with("/v1/workbench/");
        let is_context = path.starts_with(crate::context::PATH_PREFIX);
        let refuse = |code: &str, msg: &str| {
            if is_review {
                review::refusal(code, msg)
            } else if is_workbench {
                workbench_routes::refusal(code, msg)
            } else {
                refusal(code, msg)
            }
        };
        let known =
            method == "POST" && (path == "/v1/analyze" || is_review || is_workbench || is_context);
        if !known {
            return (404, refusal("NOT_FOUND", "use POST /v1/analyze, POST /v1/workbench/{prepare,call,check,package,cancel}, POST /v1/context/observation-cost/{solve,verify} or GET /healthz"));
        }
        if !self.authorized(h) {
            return (401, refuse("UNAUTHORIZED", "missing or wrong bearer token"));
        }
        if is_context {
            return crate::context::handle(self, path, h, body);
        }
        if let Some(k) = &h.user_key {
            if user_key(k).is_err() {
                return (
                    400,
                    refuse("USER_KEY_INVALID", "the supplied OpenRouter key is empty"),
                );
            }
        }
        if body.len() > body_limit(path) {
            return (413, refuse("REQUEST_TOO_LARGE", "body too large"));
        }
        if path == "/v1/analyze" {
            return self.analyze(h, body, turns);
        }
        if is_workbench {
            return workbench_routes::handle(
                self,
                path.trim_start_matches("/v1/workbench/"),
                h,
                body,
            );
        }
        if !self.cfg.policy.review_enabled {
            return (
                403,
                review::refusal(
                    "REVIEW_DISABLED",
                    "paper review is not enabled on this engine",
                ),
            );
        }
        if path == "/v1/review/run" {
            return (
                404,
                review::refusal("NOT_FOUND", "review steps are plan, section, assemble"),
            );
        }
        self.review(path.trim_start_matches("/v1/review/"), h, body, turns)
    }

    fn analyze(&self, h: &Headers, body: &[u8], turns: &Turns) -> (u16, Value) {
        let user = self.user(h);
        let key = h.user_key.as_deref();
        analyze_body(body, self.cfg.model.as_str(), |turn| {
            let o = self.live_outcome(&user, key, turn);
            turns.borrow_mut().push(RecordedTurn::new(turn, &o));
            o
        })
    }

    fn review(&self, step: &str, h: &Headers, body: &[u8], turns: &Turns) -> (u16, Value) {
        let user = self.user(h);
        let key = h.user_key.as_deref();
        let model_id = self.cfg.model.as_str();
        review_with(step, body, model_id, |turn| {
            let o = self.live_outcome(&user, key, turn);
            turns.borrow_mut().push(RecordedTurn::new(turn, &o));
            o
        })
    }
}

/// The body limit for a path, before it is read.
pub fn body_limit(path: &str) -> usize {
    if path.starts_with(crate::context::PATH_PREFIX) {
        crate::context::body_limit(path)
    } else if path.starts_with("/v1/review/") {
        MAX_REVIEW_BODY_BYTES
    } else if path.starts_with("/v1/workbench/") {
        MAX_WORKBENCH_BODY_BYTES
    } else {
        MAX_BODY_BYTES
    }
}

/// When a live analyze ended without calling anything, say why in the body.
fn offline_reason(out: &mut Value) {
    if out["proposal"]["status"] == "NOT_CALLED" {
        let reason = out["proposal"]["refusal"].clone();
        out["mode"] = json!("offline");
        out["offline_reason"] = reason;
    }
}

fn respond(req: Request, status: u16, body: &Value) {
    let header =
        Header::from_bytes(&b"Content-Type"[..], &b"application/json"[..]).expect("static header");
    let _ = req.respond(
        Response::from_string(body.to_string())
            .with_status_code(status)
            .with_header(header),
    );
}

/// A key supplied by the caller (the user's own), wrapped so it has no Debug
/// or Serialize surface.
pub fn user_key(value: &str) -> Result<ApiKey, Value> {
    ApiKey::from_sources(
        None,
        &BTreeMap::from([(KEY_NAME.to_owned(), value.to_owned())]),
    )
    .map_err(|_| refusal("USER_KEY_INVALID", "the supplied OpenRouter key is empty"))
}

/// The live model step for the command line, callable more than once: free
/// model only, with the key the operator passed in. There is no environment
/// fallback here: without a key every call is `NOT_CALLED`.
pub fn live_caller(
    model_id: &str,
    key: Option<ApiKey>,
) -> impl FnMut(&PreparedTaskTurn) -> ModelOutcome + '_ {
    let transport = key
        .ok_or_else(|| "no OpenRouter key was supplied".to_owned())
        .and_then(|k| {
            VerifiedHttpClient::new(Duration::from_secs(PROVIDER_TIMEOUT_SECS))
                .map(|c| OpenRouterTransport::new(k, c))
                .map_err(|r| r.message)
        });
    let mut transport = transport;
    move |turn| match transport.as_mut() {
        Ok(t) => model::call(t, model_id, turn),
        Err(e) => ModelOutcome::not_called_with(model_id, policy::key_required().code, e),
    }
}

/// The live model step for one analyze run from the command line.
pub fn live_step(
    model_id: &str,
    key: Option<ApiKey>,
) -> impl FnOnce(&PreparedTaskTurn) -> ModelOutcome + '_ {
    live_caller(model_id, key)
}

/// Parse `{"seed": "...", "offline": false}` and run, with no key.
pub fn handle_body(body: &[u8], model_id: &str) -> (u16, Value) {
    handle_body_with_key(body, model_id, None)
}

/// The command-line analyze: `key` is whatever the operator chose to pass in.
pub fn handle_body_with_key(body: &[u8], model_id: &str, key: Option<ApiKey>) -> (u16, Value) {
    analyze_body(body, model_id, live_step(model_id, key))
}

/// Parse `{"seed": "...", "offline": false}` and run with the given live step.
/// The one analyze path: `serve`, the command line and replay all use it.
pub fn analyze_body(
    body: &[u8],
    model_id: &str,
    live: impl FnOnce(&PreparedTaskTurn) -> ModelOutcome,
) -> (u16, Value) {
    let parsed: Value = match serde_json::from_slice(body) {
        Ok(v) => v,
        Err(_) => {
            return (
                400,
                refusal("REQUEST_INVALID", "body must be JSON {\"seed\": string}"),
            )
        }
    };
    let Some(seed) = parsed["seed"].as_str() else {
        return (400, refusal("REQUEST_INVALID", "seed must be a string"));
    };
    let offline = parsed["offline"].as_bool().unwrap_or(false);
    let out = if offline {
        run::analyze(seed, |_| {
            ModelOutcome::not_called(model_id, "offline run requested")
        })
    } else {
        let mut out = run::analyze(seed, live);
        offline_reason(&mut out);
        out
    };
    let status = if out["status"] == "REFUSED" { 422 } else { 200 };
    (status, out)
}

fn usize_field(v: &Value, name: &str, default: usize) -> usize {
    v[name].as_u64().map(|n| n as usize).unwrap_or(default)
}

/// `step` is plan, section, assemble or run. Bodies: `{"paper": string,
/// "max_units"?: n}`; section adds `"unit": "U3"` and `"offline"?: bool`;
/// assemble adds `"sections": [section results]`. The command-line entry:
/// `key` is whatever the operator passed in.
pub fn handle_review(step: &str, body: &[u8], model_id: &str, key: Option<ApiKey>) -> (u16, Value) {
    review_with(step, body, model_id, live_caller(model_id, key))
}

/// Review with a caller-supplied live step (used for `offline: false` only).
pub fn review_with(
    step: &str,
    body: &[u8],
    model_id: &str,
    live: impl FnMut(&PreparedTaskTurn) -> ModelOutcome,
) -> (u16, Value) {
    let parsed: Value = match serde_json::from_slice(body) {
        Ok(v) => v,
        Err(_) => {
            return (
                400,
                review::refusal(
                    "REQUEST_INVALID",
                    "body must be JSON {\"paper\": string, ...}",
                ),
            )
        }
    };
    let Some(paper) = parsed["paper"].as_str() else {
        return (
            400,
            review::refusal("REQUEST_INVALID", "paper must be a string"),
        );
    };
    let max_units = usize_field(&parsed, "max_units", review::DEFAULT_MAX_UNITS);
    let offline = parsed["offline"].as_bool().unwrap_or(false);
    let out = match step {
        "plan" => review::plan(paper, max_units),
        "section" => {
            let Some(unit) = parsed["unit"].as_str() else {
                return (
                    400,
                    review::refusal("REQUEST_INVALID", "unit must be a unit id such as \"U1\""),
                );
            };
            if offline {
                review::section(paper, unit, |_| {
                    ModelOutcome::not_called(model_id, "offline run requested")
                })
            } else {
                review::section(paper, unit, live)
            }
        }
        "assemble" => {
            let Some(sections) = parsed["sections"].as_array() else {
                return (
                    400,
                    review::refusal(
                        "REQUEST_INVALID",
                        "sections must be an array of section results",
                    ),
                );
            };
            review::assemble(paper, sections, max_units)
        }
        "run" => {
            if offline {
                review::run_all(paper, max_units, |_| {
                    ModelOutcome::not_called(model_id, "offline run requested")
                })
            } else {
                review::run_all(paper, max_units, live)
            }
        }
        _ => {
            return (
                404,
                review::refusal("NOT_FOUND", "review steps are plan, section, assemble"),
            )
        }
    };
    let status = if out["status"] == "REFUSED" { 422 } else { 200 };
    (status, out)
}

fn read_body(req: &mut Request, limit: usize) -> Option<Vec<u8>> {
    let mut body = Vec::new();
    let read = req
        .as_reader()
        .take(limit as u64 + 1)
        .read_to_end(&mut body);
    (read.is_ok() && body.len() <= limit).then_some(body)
}

#[cfg(test)]
mod context_transport_tests {
    use super::*;
    use std::io::Write;
    use std::net::TcpStream;

    #[test]
    fn verify_full_shelf_certificate_through_http_reader() {
        use wdp::observation_cost::{
            certificate_json, solve, Instrument, ObservationInstance,
        };
        let instruments = (0..12)
            .map(|i| Instrument {
                name: format!("m{i}"),
                outcomes: vec![],
                cost: num_rational::BigRational::from_integer(1.into()),
            })
            .collect();
        let instance = ObservationInstance::new(vec![], vec![], vec![], instruments).unwrap();
        let certificate = certificate_json(&solve(&instance));
        let input = json!({"states":[],"visible":[],"query":[],"instruments":
            (0..12).map(|i| json!({"name":format!("m{i}"),"outcomes":[],"cost":"1"})).collect::<Vec<_>>()});
        let body = json!({"instance":input,"certificate":certificate}).to_string();
        assert!(body.len() > MAX_BODY_BYTES);
        let token = "context-transport-test-token-123456";
        let app = App::new(
            Config::new(token, DEFAULT_MODEL, PolicyConfig::default()).unwrap(),
            Deps::live(),
        );
        let server = Server::http("127.0.0.1:0").unwrap();
        let address = server.server_addr().to_ip().unwrap();
        let worker = std::thread::spawn(move || {
            let request = server
                .recv_timeout(Duration::from_secs(10))
                .unwrap()
                .expect("local request");
            serve_one(request, &app);
        });
        let mut stream = TcpStream::connect(address).unwrap();
        stream
            .set_read_timeout(Some(Duration::from_secs(10)))
            .unwrap();
        stream
            .set_write_timeout(Some(Duration::from_secs(10)))
            .unwrap();
        write!(stream,"POST /v1/context/observation-cost/verify HTTP/1.1\r\nHost: localhost\r\nAuthorization: Bearer {token}\r\nX-Anomalon-User: alice\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{body}",body.len()).unwrap();
        let mut response = String::new();
        stream.read_to_string(&mut response).unwrap();
        worker.join().unwrap();
        assert!(response.starts_with("HTTP/1.1 200"), "{response}");
        let (_, body) = response.split_once("\r\n\r\n").unwrap();
        let result: Value = serde_json::from_str(body).unwrap();
        assert_eq!(result["outcome"]["result"]["status"], "verified");
    }
}

fn serve_one(mut req: Request, app: &App) {
    let path = req.url().split('?').next().unwrap_or("").to_owned();
    let method = req.method().as_str().to_owned();
    let headers = Headers::from_request(&req);
    // Refuse before reading a body that only the website may send.
    let body = if matches!(req.method(), Method::Post) && app.authorized(&headers) {
        match read_body(&mut req, body_limit(&path)) {
            Some(b) => b,
            None => {
                return respond(
                    req,
                    413,
                    &refusal("REQUEST_TOO_LARGE", "body too large or unreadable"),
                )
            }
        }
    } else {
        Vec::new()
    };
    let (status, out) = app.route(&method, &path, &headers, &body);
    respond(req, status, &out)
}

pub fn serve(addr: &str, cfg: Config) -> Result<(), String> {
    let server = Arc::new(Server::http(addr).map_err(|e| format!("cannot bind {addr}: {e}"))?);
    let mut app = App::new(cfg, Deps::live());
    if let Some(store) = PublicRunStore::from_env() {
        eprintln!(
            "pfp-engine keeps public runs under {}",
            store.root().display()
        );
        app = app.with_retention(store);
    }
    let app = Arc::new(app);
    match crate::context::attestation::startup() {
        contracts::build_attestation::BuildEvidence::Bound { attestation_sha256, .. } => {
            eprintln!("pfp-engine build attestation BOUND {attestation_sha256}")
        }
        contracts::build_attestation::BuildEvidence::Unbound(reason) => eprintln!(
            "pfp-engine build attestation UNBOUND ({}); context routes {}",
            reason.code(),
            if crate::context::attestation::RELEASE { "refuse" } else { "serve with evidence UNBOUND" }
        ),
    }
    eprintln!(
        "pfp-engine listening on {addr}, model {}, sponsor {}, review {}, work {} (model {}, {} allowed users, cap {} cents/day)",
        app.cfg.model,
        if app.cfg.policy.sponsor_on { "on" } else { "off" },
        if app.cfg.policy.review_enabled { "on" } else { "off" },
        if app.cfg.policy.work_on { "on" } else { "off" },
        app.cfg.policy.work_model,
        app.cfg.policy.work_users.len(),
        app.cfg.policy.work_cents_per_day,
    );
    let handles: Vec<_> = (0..WORKERS)
        .map(|_| {
            let (server, app) = (server.clone(), app.clone());
            std::thread::spawn(move || {
                for req in server.incoming_requests() {
                    serve_one(req, &app);
                }
            })
        })
        .collect();
    for h in handles {
        let _ = h.join();
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn bad_bodies_are_refused() {
        assert_eq!(handle_body(b"nope", DEFAULT_MODEL).0, 400);
        assert_eq!(handle_body(br#"{"seed": 3}"#, DEFAULT_MODEL).0, 400);
        assert_eq!(
            handle_body(br#"{"seed": " ", "offline": true}"#, DEFAULT_MODEL).0,
            422
        );
    }

    #[test]
    fn review_steps_route_and_refuse() {
        let paper =
            br##"{"paper": "# A\n\nWe recieve 2 + 2 = 5.\n", "offline": true, "unit": "U1"}"##;
        let (s, plan) = handle_review("plan", paper, DEFAULT_MODEL, None);
        assert_eq!(s, 200);
        assert!(!plan["host_findings"].as_array().unwrap().is_empty());
        let (s, sec) = handle_review("section", paper, DEFAULT_MODEL, None);
        assert_eq!(
            (s, sec["producer"]["status"].as_str()),
            (200, Some("NOT_CALLED"))
        );
        assert_eq!(handle_review("assemble", paper, DEFAULT_MODEL, None).0, 400);
        assert_eq!(handle_review("nope", paper, DEFAULT_MODEL, None).0, 404);
        assert_eq!(handle_review("plan", b"{}", DEFAULT_MODEL, None).0, 400);
        assert!(user_key("   ").is_err());
        assert!(user_key("sk-or-v1-test").is_ok());
    }

    #[test]
    fn offline_body_runs() {
        let (status, out) = handle_body(
            br#"{"seed": "Explain why grass is green.", "offline": true}"#,
            DEFAULT_MODEL,
        );
        assert_eq!(status, 200);
        assert_eq!(out["proposal"]["status"], "NOT_CALLED");
    }
}
