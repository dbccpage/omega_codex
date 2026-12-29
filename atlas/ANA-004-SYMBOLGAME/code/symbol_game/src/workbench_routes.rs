//! `POST /v1/workbench/{prepare,call,check,package,cancel}`.
//!
//! The pure work (task family, facts, operations, prompts, binding, checks,
//! receipt, ZIP) lives in `prompt_workbench`. This file is the thin
//! engine side around it: identity and ownership, the bounded run store, the
//! mode the server grants, the one provider call through the ledger, cancel,
//! and the mapping from refusals to HTTP statuses. Only `call` can reach a
//! provider. Every body carries `authority_effect: "None"`.

use symbol_game_runtime::catalog::Catalog;
use symbol_game_runtime::mine;
use crate::model::{ModelOutcome, OUTCOME_UNKNOWN_STATUS};
use crate::policy::{self, Denial, UserId, Weigh};
use crate::server::{App, Guarded, Headers, Provider};
use prompt_workbench as wb;
use prompt_workbench::{
    Analyzer, CheckRequest, FundingRecord, HealthyRef, Mode, ParentRef, PrepareEnv, Refusal, Run,
    Usage,
};
use symbol_game_runtime::pfp_task_turn::PreparedTaskTurn;
use r#type::routing::PfpTerminal;
use serde_json::{json, Map, Value};
use std::collections::BTreeMap;

pub const SCHEMA: &str = wb::RUN_SCHEMA;

/// The detail code of a provider call that may have been served.
pub const OUTCOME_UNKNOWN: &str = "PFP_OUTCOME_UNKNOWN";

/// What the model said, kept so a later `check` can tell a live reply from a
/// pasted one. Never holds a key.
#[derive(Clone)]
pub struct StoredReply {
    pub content: String,
    pub served_by: Option<String>,
    pub requested_model: String,
}

/// One run held by the engine for its owner.
pub struct RunEntry {
    pub run: Run,
    /// The idempotency key of the one live call this run may make.
    pub call_key: Option<String>,
    pub reply: Option<StoredReply>,
}

impl Weigh for RunEntry {
    fn weigh(&self) -> usize {
        let run = self.run.to_store_value().to_string().len();
        run + self.reply.as_ref().map_or(0, |r| r.content.len())
    }
}

pub fn refusal(code: &str, message: &str) -> Value {
    wb::refusal_body(&Refusal::new(code, message))
}

fn status_for(code: &str) -> u16 {
    match code {
        "REQUEST_INVALID" | "USER_REQUIRED" | "USER_INVALID" | "USER_KEY_INVALID" => 400,
        "RUN_NOT_FOUND" => 404,
        "RUN_CANCELLED"
        | "RUN_ALREADY_CALLED"
        | "IN_FLIGHT"
        | "CALL_IN_FLIGHT"
        | "IDEMPOTENCY_KEY_REUSED" => 409,
        "USER_DAILY_CAP" | "SPONSOR_USER_CAP" | "SPONSOR_GLOBAL_CAP" | "WORK_DAILY_CAP" => 429,
        "WORK_MODE_OFF" | "WORK_USER_NOT_ALLOWED" => 403,
        "RUN_STORE_FULL" | "RUN_STORE_UNAVAILABLE" | "WORK_KEY_MISSING" => 503,
        _ => 422,
    }
}

fn refuse(code: &str, message: &str) -> (u16, Value) {
    (status_for(code), refusal(code, message))
}

fn from_refusal(r: &Refusal) -> (u16, Value) {
    (status_for(&r.code), wb::refusal_body(r))
}

fn from_denial(d: &Denial) -> (u16, Value) {
    refuse(d.code, &d.message)
}

fn not_found() -> (u16, Value) {
    refuse(
        "RUN_NOT_FOUND",
        "no such run (it may belong to someone else, or have expired two hours after it was made)",
    )
}

/// The engine's mining, handed to the crate as data. The quantum reading is
/// computed inside the crate.
struct EngineAnalyzer {
    catalog: Catalog,
}

impl Analyzer for EngineAnalyzer {
    fn mine(&self, text: &str) -> Value {
        let clauses = mine::clauses(text, &self.catalog);
        let witnesses = mine::witnesses(text, &clauses, &self.catalog);
        mine::operad(text, &clauses, &witnesses, &self.catalog)
    }
}

// ----------------------------------------------------------------- parsing

/// A request body as an object, with the schema version checked and removed.
/// A body that names any schema other than the v1 run schema is refused.
fn object_body(body: &[u8]) -> Result<Map<String, Value>, (u16, Value)> {
    let v: Value = serde_json::from_slice(body)
        .map_err(|_| refuse("REQUEST_INVALID", "the body must be a JSON object"))?;
    let Value::Object(mut map) = v else {
        return Err(refuse("REQUEST_INVALID", "the body must be a JSON object"));
    };
    if let Some(found) = map.remove("schema_version") {
        if found.as_str() != Some(SCHEMA) {
            let shown: String = found
                .as_str()
                .map(|s| s.chars().take(80).collect())
                .unwrap_or_else(|| "a non-text value".to_owned());
            return Err(refuse(
                "SCHEMA_VERSION_MISMATCH",
                &format!("this request names schema {shown}, but this workbench reads only {SCHEMA}; it was not used"),
            ));
        }
    }
    Ok(map)
}

/// Refuse any field outside `allowed`.
fn only_fields(map: &Map<String, Value>, allowed: &[&str]) -> Result<(), (u16, Value)> {
    match map.keys().find(|k| !allowed.contains(&k.as_str())) {
        None => Ok(()),
        Some(k) => {
            let shown: String = k.chars().take(40).collect();
            Err(refuse(
                "REQUEST_INVALID",
                &format!(
                    "unknown field {shown}; allowed fields are {}",
                    allowed.join(", ")
                ),
            ))
        }
    }
}

fn run_id_field(map: &Map<String, Value>) -> Result<String, (u16, Value)> {
    match map.get("run_id").and_then(Value::as_str) {
        Some(id) if !id.is_empty() && id.len() <= 64 => Ok(id.to_owned()),
        Some(_) => Err(not_found()),
        None => Err(refuse("REQUEST_INVALID", "run_id must be a string")),
    }
}

fn idempotency_key(map: &Map<String, Value>) -> Result<String, (u16, Value)> {
    let key = map
        .get("idempotency_key")
        .and_then(Value::as_str)
        .unwrap_or_default();
    let ok = !key.is_empty()
        && key.len() <= policy::MAX_IDEMPOTENCY_KEY_BYTES
        && key
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'_' | b'-' | b'.' | b':'));
    if ok {
        Ok(key.to_owned())
    } else {
        Err(refuse(
            "REQUEST_INVALID",
            "idempotency_key must be 1 to 128 characters: letters, digits, _ - . :",
        ))
    }
}

// ----------------------------------------------------------------- handler

pub fn handle(app: &App, step: &str, h: &Headers, body: &[u8]) -> (u16, Value) {
    let user = match app.user(h) {
        Ok(u) => u,
        Err(d) => return from_denial(&d),
    };
    let result = match step {
        "prepare" => prepare(app, &user, h, body),
        "call" => call(app, &user, h, body),
        "check" => check(app, &user, body),
        "package" => package(app, &user, body),
        "cancel" => cancel(app, &user, body),
        _ => Err(refuse(
            "NOT_FOUND",
            "workbench steps are prepare, call, check, package, cancel",
        )),
    };
    match result {
        Ok(v) => (200, v),
        Err(e) => e,
    }
}

type Reply = Result<Value, (u16, Value)>;

fn stages_value(run: &Run) -> Value {
    serde_json::to_value(&run.stages).unwrap_or(Value::Null)
}

// ----------------------------------------------------------------- prepare

/// The mode the server grants. The client's request is only a request: live
/// is granted when a key (or the sponsor policy, with room) exists for this
/// user, or when the host's work lane is open to them; otherwise the run is
/// offline and the reason is typed. Granting live only allows a call: which
/// lane pays is decided again at `call`, from `provider`.
fn grant_mode(
    app: &App,
    user: &UserId,
    requested: Mode,
    has_user_key: bool,
) -> (Mode, String, String) {
    if requested == Mode::Offline {
        return (
            Mode::Offline,
            "offline preparation was requested: the prompt is prepared on the Anomalon engine and no model is called".to_owned(),
            "OFFLINE_REQUESTED".to_owned(),
        );
    }
    let denial = match app.ledger.funding_for(user, has_user_key) {
        Ok(policy::Funding::Byok) => {
            return (
                Mode::Live,
                "live was requested and a key of your own is present; one call to a free OpenRouter model is allowed for this run".to_owned(),
                "LIVE_GRANTED_BYOK".to_owned(),
            )
        }
        Ok(policy::Funding::Sponsor) => {
            return (
                Mode::Live,
                "live was requested and the host's sponsor policy has room; one call to a free OpenRouter model is allowed for this run".to_owned(),
                "LIVE_GRANTED_SPONSOR".to_owned(),
            )
        }
        // `funding_for` chooses between the caller's key and the sponsor policy
        // only; the work lane is never its answer.
        Ok(policy::Funding::Work) => policy::key_required(),
        Err(d) => d,
    };
    if app.work_eligibility(user).is_ok() {
        return (
            Mode::Live,
            "live was requested; no OpenRouter key or sponsored call is available, but the host's work lane is open to this account (call with provider anthropic)".to_owned(),
            "LIVE_GRANTED_WORK".to_owned(),
        );
    }
    (
        Mode::Offline,
        format!(
            "live was requested but is not available: {}",
            denial.message
        ),
        denial.code.to_owned(),
    )
}

/// The funded lanes as this user meets them, for the prepare response. The
/// allowlist is never listed: a user outside it sees only that the lane is not
/// open to them.
fn lanes_value(app: &App, user: &UserId, has_user_key: bool) -> Value {
    let (default_lane, lanes) = app.lanes(user, has_user_key);
    json!({
        "default": default_lane,
        "lanes": lanes.iter().map(|l| json!({
            "lane": l.lane,
            "provider": l.provider,
            "model": l.model,
            "available": l.available,
            "reason_code": l.reason_code,
            "reason": l.reason,
        })).collect::<Vec<_>>(),
        "note": "A live call is paid by the lane named in `default` unless the call asks for provider anthropic and the work lane is available. Receipts record the lane that actually paid.",
    })
}

fn healthy_refs(catalog: &Catalog) -> Vec<HealthyRef> {
    catalog
        .healthy_operations
        .iter()
        .map(|h| HealthyRef {
            id: h.id.clone(),
            name: h.name.clone(),
            proposal: h.proposal.clone(),
        })
        .collect()
}

fn prepare(app: &App, user: &UserId, h: &Headers, body: &[u8]) -> Reply {
    let map = object_body(body)?;
    let req = wb::parse_prepare_request(&Value::Object(map)).map_err(|r| from_refusal(&r))?;

    let parent = match &req.parent_run {
        None => None,
        Some(id) => {
            let found = app.runs.with(id, user, |e| ParentRef {
                run_id: e.run.run_id.clone(),
                node_id: e.run.lineage_node_ids.last().cloned().unwrap_or_default(),
                seed_sha256: e.run.seed_sha256.clone(),
            });
            Some(found.ok_or_else(|| {
                refuse(
                    "RUN_NOT_FOUND",
                    "the parent run was not found (it may belong to someone else, or have expired)",
                )
            })?)
        }
    };

    let catalog = Catalog::embedded().map_err(|e| refuse("CATALOG_INVALID", &e))?;
    let ops = wb::ops_catalogue().map_err(|r| from_refusal(&r))?;
    let (mode_granted, mode_reason, mode_reason_code) =
        grant_mode(app, user, req.mode, h.user_key.is_some());
    let run_id = app.runs.fresh_id().map_err(|d| from_denial(&d))?;
    let nonce = policy::random_hex16().map_err(|d| from_denial(&d))?;
    let env = PrepareEnv {
        run_id: run_id.clone(),
        nonce,
        now: policy::rfc3339_utc(app.deps.clock.now_secs()),
        mode_granted,
        mode_reason,
        healthy_catalog: healthy_refs(&catalog),
        parent,
        engine_version: format!("omega_pfp_engine/{}", env!("CARGO_PKG_VERSION")),
        catalog_versions: BTreeMap::from([
            ("prompt_operads".to_owned(), catalog.schema_version.clone()),
            ("workbench_ops".to_owned(), ops.catalog_version.clone()),
        ]),
    };
    let run = wb::prepare(&req, &env, &EngineAnalyzer { catalog }).map_err(|r| from_refusal(&r))?;

    let mut wire = run.to_wire_value();
    wire["status"] = json!("PREPARED");
    wire["mode_reason_code"] = json!(mode_reason_code);
    wire["funding_lanes"] = lanes_value(app, user, h.user_key.is_some());
    wire["receipt"] = wb::receipt(&run);
    app.runs
        .insert_with_id(
            run_id,
            user,
            RunEntry {
                run,
                call_key: None,
                reply: None,
            },
        )
        .map_err(|d| from_denial(&d))?;
    Ok(wire)
}

// -------------------------------------------------------------------- call

enum Gate {
    Go {
        turn: PreparedTaskTurn,
        set_key: bool,
    },
    Cancelled,
    NotLive,
    AlreadyCalled,
    Guard(Refusal),
}

fn call_body(outcome: &ModelOutcome, requested_model: &str) -> Value {
    // The engine's own proposal check (used by /v1/analyze) is not the
    // workbench's check: an answered call is just ANSWERED here, and the
    // crate's `check` judges the reply.
    let answered = matches!(outcome.status.as_str(), "CHECKED" | "UNCHECKED");
    let mut out = json!({
        "status": if answered { "ANSWERED" } else { outcome.status.as_str() },
        "requested_model": requested_model,
        "served_by": outcome.served_by,
        "http_status": outcome.http_status,
        "raw_reply": outcome.content,
        "refusal": if answered { Value::Null } else { outcome.refusal.clone().unwrap_or(Value::Null) },
    });
    if let Some(u) = &outcome.usage {
        out["usage"] = u.clone();
    }
    out
}

fn call_response(run: &Run, id: &str, stored: &Value, replayed: bool) -> Value {
    json!({
        "schema_version": SCHEMA,
        "status": stored["status"],
        "run_id": id,
        "replayed": replayed,
        "outcome": stored["outcome"],
        "terminal": stored["terminal"],
        "detail_code": stored["detail_code"],
        "stages": stages_value(run),
        "usage": run.usage,
        "receipt": wb::receipt(run),
        "authority_effect": "None",
    })
}

fn call(app: &App, user: &UserId, h: &Headers, body: &[u8]) -> Reply {
    let map = object_body(body)?;
    only_fields(&map, &["run_id", "idempotency_key", "provider"])?;
    let id = run_id_field(&map)?;
    let idem = idempotency_key(&map)?;
    let provider = match map.get("provider") {
        None | Some(Value::Null) => Provider::OpenRouter,
        Some(v) => v.as_str().and_then(Provider::parse).ok_or_else(|| {
            refuse(
                "REQUEST_INVALID",
                "provider must be \"openrouter\" or \"anthropic\"",
            )
        })?,
    };

    // One short look at the run under the store lock: is a call allowed at
    // all, and has this run already used its one call?
    let gate = app
        .runs
        .with(&id, user, |e| {
            if e.run.cancelled {
                return Gate::Cancelled;
            }
            if e.run.mode_granted != Mode::Live {
                return Gate::NotLive;
            }
            if let Err(r) = e.run.dispatch_guard() {
                return Gate::Guard(r);
            }
            let set_key = match &e.call_key {
                Some(k) if *k != idem => return Gate::AlreadyCalled,
                Some(_) => false,
                None => {
                    e.call_key = Some(idem.clone());
                    true
                }
            };
            let turn = PreparedTaskTurn {
                system: e.run.wire.system.clone(),
                user: e.run.wire.user.clone(),
                binding: e.run.wire.binding.clone(),
            };
            Gate::Go { turn, set_key }
        })
        .ok_or_else(not_found)?;
    let (turn, set_key) = match gate {
        Gate::Go { turn, set_key } => (turn, set_key),
        Gate::Cancelled => {
            return Err(refuse(
                "RUN_CANCELLED",
                "this run was cancelled; no model is called for it",
            ))
        }
        Gate::NotLive => {
            // A run that was not granted live because the work lane was closed
            // to this account says why, with the work lane's own code.
            if provider == Provider::Anthropic {
                if let Err(d) = app.work_eligibility(user) {
                    return Err(from_denial(&d));
                }
            }
            return Err(refuse(
                "MODE_NOT_LIVE",
                "this run was not granted live mode (see mode_reason on the prepared run); it can still be checked and packaged",
            ));
        }
        Gate::AlreadyCalled => {
            return Err(refuse(
                "RUN_ALREADY_CALLED",
                "this run has already used its one model call; prepare a new run to call again",
            ))
        }
        Gate::Guard(r) => return Err(from_refusal(&r)),
    };
    let release_key = |app: &App| {
        if set_key {
            app.runs.with(&id, user, |e| e.call_key = None);
        }
    };

    let requested_model = match provider {
        Provider::OpenRouter => app.cfg.model.clone(),
        Provider::Anthropic => app.cfg.policy.work_model.clone(),
    };
    let rm = requested_model.clone();
    let store = move |o: &ModelOutcome| {
        let unknown = o.status == OUTCOME_UNKNOWN_STATUS;
        json!({
            "status": if unknown { "OUTCOME_UNKNOWN" } else if o.status == "NOT_CALLED" || o.status == "REFUSED" { "NOT_CALLED" } else { "CALLED" },
            "outcome": call_body(o, &rm),
            "terminal": if unknown { json!("InfrastructureFailure") } else { Value::Null },
            "detail_code": if unknown { json!(OUTCOME_UNKNOWN) } else { Value::Null },
        })
    };

    let guarded = match provider {
        Provider::OpenRouter => app.guarded_call(
            user,
            h.user_key.as_deref(),
            Some((&idem, &id)),
            &turn,
            store.clone(),
        ),
        Provider::Anthropic => {
            app.guarded_work_call(user, Some((&idem, &id)), &turn, store.clone())
        }
    };
    match guarded {
        Guarded::Denied(d) => {
            release_key(app);
            Err(from_denial(&d))
        }
        Guarded::InFlight => {
            release_key(app);
            Err(refuse(
                "IN_FLIGHT",
                "this call is still running; ask again with the same idempotency key to get its result",
            ))
        }
        Guarded::KeyReused => {
            // No reservation was made, so this run keeps its one call.
            release_key(app);
            Err(refuse(
                "IDEMPOTENCY_KEY_REUSED",
                "this idempotency key was used for a different run",
            ))
        }
        Guarded::Replay(stored) => {
            let run = app
                .runs
                .with(&id, user, |e| e.run.clone())
                .ok_or_else(not_found)?;
            Ok(call_response(&run, &id, &stored, true))
        }
        Guarded::Done(outcome) => {
            let stored = store(&outcome);
            let how = outcome.dispatched();
            if how == crate::model::Dispatched::NotSent {
                release_key(app);
            }
            let reply = outcome.content.clone().map(|content| StoredReply {
                content,
                served_by: outcome.served_by.clone(),
                requested_model: requested_model.clone(),
            });
            let run = app
                .runs
                .with(&id, user, |e| {
                    record_call(&mut e.run, how, &outcome);
                    record_funding(&mut e.run, how, &outcome, &requested_model);
                    if reply.is_some() {
                        e.reply = reply;
                    }
                    e.run.clone()
                })
                .ok_or_else(not_found)?;
            Ok(call_response(&run, &id, &stored, false))
        }
    }
}

/// Write who paid for the call, and who served it, into the run. A call that
/// never left the engine leaves the run `offline`.
fn record_funding(
    run: &mut Run,
    how: crate::model::Dispatched,
    outcome: &ModelOutcome,
    requested_model: &str,
) {
    if how == crate::model::Dispatched::NotSent {
        return;
    }
    let (Some(lane), Some(provider)) = (outcome.funding_lane, outcome.provider) else {
        return;
    };
    run.set_funding(FundingRecord {
        lane: lane.to_owned(),
        provider: Some(provider.to_owned()),
        requested_model: Some(requested_model.to_owned()),
        served_by: outcome.served_by.clone(),
        reserved_microusd: outcome.reserved_microusd,
        settled_microusd: outcome.settled_microusd,
    });
}

/// Write one finished (or refused) call into the run: usage, the execute
/// stage, and, when the outcome is unknown, the terminal.
fn record_call(run: &mut Run, how: crate::model::Dispatched, outcome: &ModelOutcome) {
    use crate::model::Dispatched::{Answered, NotSent, OutcomeUnknown};
    let usage = match how {
        NotSent => run.usage,
        Answered => Usage {
            provider_calls: run.usage.provider_calls + 1,
            reserved_calls: run.usage.reserved_calls + 1,
            ..run.usage
        },
        OutcomeUnknown => Usage {
            reserved_calls: run.usage.reserved_calls + 1,
            outcome_unknown_calls: run.usage.outcome_unknown_calls + 1,
            ..run.usage
        },
    };
    run.set_usage(usage);
    let (status, detail) = match how {
        NotSent => (
            "refused",
            format!(
                "no request was sent: {}",
                outcome
                    .refusal
                    .as_ref()
                    .map_or("not called", |r| r["code"].as_str().unwrap_or("not called"))
            ),
        ),
        Answered => (
            "done",
            if outcome.provider == Some("anthropic") {
                "one call to an Anthropic model was made through the work lane; its reply is held for check".to_owned()
            } else {
                "one call to a free OpenRouter model was made; its reply is held for check"
                    .to_owned()
            },
        ),
        OutcomeUnknown => (
            "done",
            "the provider call was sent and its outcome is unknown; it was not retried".to_owned(),
        ),
    };
    if let Some(s) = run.stages.iter_mut().find(|s| s.id == "execute") {
        s.status = status.to_owned();
        s.detail = detail;
    }
    if how == OutcomeUnknown && !run.cancelled {
        run.set_terminal(PfpTerminal::InfrastructureFailure, OUTCOME_UNKNOWN);
    }
}

// ------------------------------------------------------------------- check

fn check(app: &App, user: &UserId, body: &[u8]) -> Reply {
    let map = object_body(body)?;
    only_fields(&map, &["run_id", "raw_reply", "fixture"])?;
    let id = run_id_field(&map)?;
    let mut fields = map;
    fields.remove("run_id");
    let parsed =
        wb::parse_check_request(&Value::Object(fields.clone())).map_err(|r| from_refusal(&r))?;

    app.runs
        .with(&id, user, |e| -> Reply {
            if e.run.cancelled {
                return Err(refuse(
                    "RUN_CANCELLED",
                    "this run was cancelled; nothing further is checked for it",
                ));
            }
            // Only the engine says a reply came from a model: the text must be
            // exactly what this run's live call returned.
            let req = match (&parsed.raw_reply, &e.reply) {
                (Some(text), Some(stored)) if *text == stored.content => CheckRequest {
                    origin: wb::Origin::Model,
                    served_by: stored.served_by.clone(),
                    requested_model: Some(stored.requested_model.clone()),
                    ..parsed.clone()
                },
                _ => parsed.clone(),
            };
            let report = wb::check(&e.run, &req).map_err(|r| from_refusal(&r))?;
            let mut v = serde_json::to_value(&report).unwrap_or(Value::Null);
            e.run.attach_check(report);
            v["status"] = json!("CHECKED");
            v["run_id"] = json!(id);
            v["stages"] = stages_value(&e.run);
            v["usage"] = json!(e.run.usage);
            v["receipt"] = wb::receipt(&e.run);
            Ok(v)
        })
        .ok_or_else(not_found)?
}

// ----------------------------------------------------------------- package

fn package(app: &App, user: &UserId, body: &[u8]) -> Reply {
    let map = object_body(body)?;
    only_fields(&map, &["run_id"])?;
    let id = run_id_field(&map)?;
    app.runs
        .with(&id, user, |e| -> Reply {
            let pkg = wb::package(&e.run).map_err(|r| from_refusal(&r))?;
            // The stored run is left as it is, so building twice gives the same
            // bytes; the response shows the package stage as done.
            let mut shown = e.run.clone();
            shown.mark_package_built();
            Ok(json!({
                "schema_version": SCHEMA,
                "status": "PACKAGED",
                "run_id": id,
                "manifest": pkg.manifest_value(),
                "zip_base64": pkg.zip_base64(),
                "stages": stages_value(&shown),
                "authority_effect": "None",
            }))
        })
        .ok_or_else(not_found)?
}

// ------------------------------------------------------------------ cancel

fn cancel(app: &App, user: &UserId, body: &[u8]) -> Reply {
    let map = object_body(body)?;
    only_fields(&map, &["run_id"])?;
    let id = run_id_field(&map)?;
    app.runs
        .with(&id, user, |e| {
            // A terminal already on the run (a check, or an unknown outcome)
            // stays; the cancelled flag is what stops later calls and checks.
            if e.run.terminal.is_some() {
                e.run.cancelled = true;
            } else {
                e.run.mark_cancelled();
            }
            json!({
                "schema_version": SCHEMA,
                "status": "CANCELLED",
                "run_id": id,
                "cancelled": true,
                "terminal": e.run.terminal,
                "detail_code": e.run.detail_code,
                "usage": e.run.usage,
                "usage_note": "calls already made or sent stay counted; cancelling does not recall them",
                "stages": stages_value(&e.run),
                "receipt": wb::receipt(&e.run),
                "authority_effect": "None",
            })
        })
        .ok_or_else(not_found)
}
