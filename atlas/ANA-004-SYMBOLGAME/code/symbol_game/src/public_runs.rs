//! Retention of public runs: every authorized request the website sends to
//! `serve` is kept as one sealed `RunFolderV1`, and a stateless run can be
//! replayed from its folder alone.
//!
//! A folder holds:
//!
//! - `manifest.json`: an `replay::RunManifestV1` with trigger `web`;
//! - `request_body.json`: the request bytes exactly as received, unless they
//!   were withheld (see below);
//! - `response.json`: the response body exactly as `serve` sends it, before the
//!   `run_folder` anchor is added;
//! - `journal.jsonl`: an `AppendLogV1` chain of one `request` record, one
//!   `model_turn` record per live model step (the turn digest and the
//!   outcome), and one `response` record;
//! - `receipt.json`: written by `replay::seal_run_folder`, binding every
//!   file and the journal head.
//!
//! Headers are never stored: the bearer token and a caller's own key travel in
//! headers. The signed-in user is kept only as a SHA-256 digest. A body that
//! is not UTF-8, or in which `SecretScrubber` finds a credential, is withheld:
//! only its digest is kept, and its replay is a typed residual.
//!
//! Replay re-runs `/v1/analyze` and `/v1/review/*` from the stored body, feeds
//! the recorded model outcomes back in order, and compares bytes with
//! `response.json`. A `/v1/workbench/*` step depends on the in-process run
//! store, so its replay is the typed residual `REPLAY_STATEFUL_ROUTE`.
//!
//! AuthorityEffect: None. Retaining or replaying a run admits nothing.

use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use replay::secret_scrubber::SecretScrubber;
use replay::{
    generate_run_folder_name, seal_run_folder, verify_run_folder, AppendLogV1, RunManifestV1,
    RunMode, RunTrigger, AUTHORITY_EFFECT_NONE, MANIFEST_SCHEMA_V1,
};
use symbol_game_runtime::pfp_task_turn::PreparedTaskTurn;
use serde_json::{json, Value};
use sha2::{Digest, Sha256};

use crate::model::ModelOutcome;

pub const ANCHOR_SCHEMA: &str = "omega.symbol-game.public-run-anchor.v1";
pub const JOURNAL_RECORD_SCHEMA: &str = "omega.symbol-game.public-run-record.v1";
pub const REPLAY_SCHEMA: &str = "omega.symbol-game.public-run-replay.v1";
pub const JOURNAL: &str = "journal.jsonl";
pub const REQUEST_BODY: &str = "request_body.json";
pub const RESPONSE: &str = "response.json";
/// The environment variable that turns retention on and names its root.
pub const RUN_DIR_ENV: &str = "PFP_ENGINE_RUN_DIR";
/// How many folder names to try when one is already taken.
const NAME_ATTEMPTS: u64 = 64;

fn sha256_hex(bytes: &[u8]) -> String {
    format!("{:x}", Sha256::digest(bytes))
}

/// Digest of what the engine asked the model, so replay can tell that it is
/// asking the same thing.
pub fn turn_sha256(turn: &PreparedTaskTurn) -> String {
    let material = json!({
        "system": turn.system,
        "user": turn.user,
        "binding": turn.binding,
    });
    sha256_hex(material.to_string().as_bytes())
}

/// One live model step as it happened.
#[derive(Debug, Clone, PartialEq)]
pub struct RecordedTurn {
    pub turn_sha256: String,
    pub outcome: Value,
}

impl RecordedTurn {
    pub fn new(turn: &PreparedTaskTurn, outcome: &ModelOutcome) -> Self {
        Self {
            turn_sha256: turn_sha256(turn),
            outcome: serde_json::to_value(outcome).unwrap_or(Value::Null),
        }
    }
}

/// The task slug of a public path, or `None` when the path is not retained.
pub fn task_for_path(path: &str) -> Option<String> {
    if path == "/v1/analyze" {
        return Some("analyze".to_owned());
    }
    for (prefix, task) in [("/v1/review/", "review"), ("/v1/workbench/", "workbench")] {
        if let Some(step) = path.strip_prefix(prefix) {
            let step: String = step
                .chars()
                .filter(|c| c.is_ascii_alphanumeric() || *c == '_')
                .take(24)
                .collect();
            return Some(format!("{task}_{step}"));
        }
    }
    None
}

/// `YYYYMMDDTHHMMSSZ` for Unix seconds.
pub fn utc_stamp(secs: u64) -> String {
    i64::try_from(secs)
        .ok()
        .and_then(|s| chrono::DateTime::from_timestamp(s, 0))
        .map(|d| d.format("%Y%m%dT%H%M%SZ").to_string())
        .unwrap_or_else(|| "19700101T000000Z".to_owned())
}

/// Why a body was not stored, or `None` when it can be stored.
fn withheld_reason(body: &[u8]) -> Option<&'static str> {
    match std::str::from_utf8(body) {
        Err(_) => Some("BODY_NOT_UTF8"),
        Ok(text) if !SecretScrubber::new().scrub(text).1.is_clean() => {
            Some("BODY_CONTAINS_CREDENTIAL")
        }
        Ok(_) => None,
    }
}

/// What one request leaves behind.
pub struct RetainedRequest<'a> {
    pub path: &'a str,
    pub user: Option<&'a str>,
    pub body: &'a [u8],
    pub status: u16,
    pub response: &'a Value,
    pub turns: &'a [RecordedTurn],
    pub model: &'a str,
    pub now_secs: u64,
}

/// The retention root. One per engine process.
#[derive(Debug)]
pub struct PublicRunStore {
    root: PathBuf,
    nonce: AtomicU64,
}

impl PublicRunStore {
    pub fn new(root: PathBuf) -> Self {
        Self {
            root,
            nonce: AtomicU64::new(0),
        }
    }

    /// `PFP_ENGINE_RUN_DIR`, when it is set and not empty.
    pub fn from_env() -> Option<Self> {
        std::env::var(RUN_DIR_ENV)
            .ok()
            .filter(|v| !v.trim().is_empty())
            .map(|v| Self::new(PathBuf::from(v)))
    }

    pub fn root(&self) -> &Path {
        &self.root
    }

    /// Write and seal one run. The answer is the anchor `serve` adds to the
    /// response: `ANCHORED` with the folder and receipt digest, or
    /// `UNANCHORED` with the reason. It never fails the request.
    pub fn retain(&self, req: &RetainedRequest<'_>) -> Value {
        match self.write(req) {
            Ok((run_id, receipt_sha256)) => json!({
                "schema_version": ANCHOR_SCHEMA,
                "status": "ANCHORED",
                "run_id": run_id,
                "receipt_sha256": receipt_sha256,
                "authority_effect": AUTHORITY_EFFECT_NONE,
            }),
            Err(reason) => json!({
                "schema_version": ANCHOR_SCHEMA,
                "status": "UNANCHORED",
                "reason": reason,
                "authority_effect": AUTHORITY_EFFECT_NONE,
            }),
        }
    }

    fn open_folder(&self, utc: &str, task: &str) -> Result<(String, PathBuf), String> {
        fs::create_dir_all(&self.root).map_err(|e| format!("RETENTION_ROOT_UNWRITABLE: {e}"))?;
        for _ in 0..NAME_ATTEMPTS {
            let nonce = self.nonce.fetch_add(1, Ordering::SeqCst);
            let (name, _) = generate_run_folder_name(utc, RunTrigger::Web, task, nonce);
            let dir = self.root.join(&name);
            match fs::create_dir(&dir) {
                Ok(()) => return Ok((name, dir)),
                Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => continue,
                Err(e) => return Err(format!("RETENTION_FOLDER_UNWRITABLE: {e}")),
            }
        }
        Err("RETENTION_FOLDER_NAMES_EXHAUSTED".to_owned())
    }

    fn write(&self, req: &RetainedRequest<'_>) -> Result<(String, String), String> {
        let task = task_for_path(req.path).ok_or("RETENTION_PATH_NOT_PUBLIC")?;
        let utc = utc_stamp(req.now_secs);
        let (run_id, dir) = self.open_folder(&utc, &task)?;
        let io = |e: std::io::Error| format!("RETENTION_WRITE_FAILED: {e}");

        let offline = serde_json::from_slice::<Value>(req.body)
            .ok()
            .and_then(|v| v["offline"].as_bool())
            .unwrap_or(false);
        let manifest = RunManifestV1 {
            schema_version: MANIFEST_SCHEMA_V1.to_owned(),
            run_id: run_id.clone(),
            utc: utc.clone(),
            trigger: RunTrigger::Web,
            task_slug: task.clone(),
            parent_run_ids: Vec::new(),
            git_revision: std::env::var("RENDER_GIT_COMMIT").ok(),
            git_dirty: false,
            code_hashes: [(
                "symbol_game".to_owned(),
                env!("CARGO_PKG_VERSION").to_owned(),
            )]
            .into_iter()
            .collect(),
            model_registry_entries: vec![req.model.to_owned()],
            budget_ceiling_micro_usd: None,
            run_mode: if offline {
                RunMode::Fixture
            } else {
                RunMode::Live
            },
            authority_effect: AUTHORITY_EFFECT_NONE.to_owned(),
        };
        let manifest_bytes =
            serde_json::to_vec_pretty(&manifest).map_err(|e| format!("RETENTION_JSON: {e}"))?;
        fs::write(dir.join("manifest.json"), manifest_bytes).map_err(io)?;

        let withheld = withheld_reason(req.body);
        if withheld.is_none() {
            fs::write(dir.join(REQUEST_BODY), req.body).map_err(io)?;
        }
        let response_bytes = req.response.to_string();
        fs::write(dir.join(RESPONSE), response_bytes.as_bytes()).map_err(io)?;

        let (mut log, _) =
            AppendLogV1::open(dir.join(JOURNAL)).map_err(|e| format!("RETENTION_JOURNAL: {e}"))?;
        let mut append = |payload: Value| {
            log.append(payload)
                .map(|_| ())
                .map_err(|e| format!("RETENTION_JOURNAL: {e}"))
        };
        append(json!({
            "schema_version": JOURNAL_RECORD_SCHEMA,
            "kind": "request",
            "path": req.path,
            "body_sha256": sha256_hex(req.body),
            "body_bytes": req.body.len(),
            "body_withheld": withheld,
            "user_sha256": req.user.map(|u| sha256_hex(u.as_bytes())),
            "model": req.model,
        }))?;
        for (index, turn) in req.turns.iter().enumerate() {
            append(json!({
                "schema_version": JOURNAL_RECORD_SCHEMA,
                "kind": "model_turn",
                "index": index,
                "turn_sha256": turn.turn_sha256,
                "outcome": turn.outcome,
            }))?;
        }
        append(json!({
            "schema_version": JOURNAL_RECORD_SCHEMA,
            "kind": "response",
            "status": req.status,
            "body_sha256": sha256_hex(response_bytes.as_bytes()),
        }))?;
        drop(log);

        seal_run_folder(&dir, None, None, Some(&utc))
            .map_err(|e| format!("RETENTION_SEAL: {e}"))?;
        let receipt = fs::read(dir.join("receipt.json")).map_err(io)?;
        Ok((run_id, sha256_hex(&receipt)))
    }
}

/// The funding lanes a recorded outcome may name, as the static strings the
/// engine uses.
fn lane(name: &str) -> Option<&'static str> {
    [
        prompt_workbench::LANE_BYOK,
        prompt_workbench::LANE_SPONSOR_FREE,
        prompt_workbench::LANE_WORK_ANTHROPIC,
        prompt_workbench::LANE_OFFLINE,
    ]
    .into_iter()
    .find(|l| *l == name)
}

fn opt_string(v: &Value) -> Option<String> {
    v.as_str().map(str::to_owned)
}

fn opt_value(v: &Value) -> Option<Value> {
    (!v.is_null()).then(|| v.clone())
}

/// Rebuild the outcome a recorded step produced, from its serialized fields.
/// The fields `ModelOutcome` never serializes (the raw reply content and the
/// work-lane money) are not inputs to `analyze` or `review`.
pub fn outcome_from_record(v: &Value) -> Result<ModelOutcome, String> {
    let status = v["status"].as_str().ok_or("OUTCOME_STATUS_MISSING")?;
    let model = v["model"].as_str().ok_or("OUTCOME_MODEL_MISSING")?;
    if v["authority_effect"] != AUTHORITY_EFFECT_NONE {
        return Err("OUTCOME_AUTHORITY_EFFECT_NOT_NONE".to_owned());
    }
    let funding_lane = match v.get("funding_lane") {
        None | Some(Value::Null) => None,
        Some(Value::String(s)) => {
            Some(lane(s).ok_or_else(|| format!("OUTCOME_LANE_UNKNOWN: {s}"))?)
        }
        Some(_) => return Err("OUTCOME_LANE_NOT_STRING".to_owned()),
    };
    let http_status = match &v["http_status"] {
        Value::Null => None,
        n => Some(
            n.as_u64()
                .and_then(|n| u16::try_from(n).ok())
                .ok_or("OUTCOME_HTTP_STATUS_INVALID")?,
        ),
    };
    let normalization = match &v["normalization"] {
        Value::Array(items) => items
            .iter()
            .map(|i| {
                i.as_str()
                    .map(str::to_owned)
                    .ok_or("OUTCOME_NORMALIZATION_INVALID")
            })
            .collect::<Result<Vec<_>, _>>()?,
        Value::Null => Vec::new(),
        _ => return Err("OUTCOME_NORMALIZATION_INVALID".to_owned()),
    };
    Ok(ModelOutcome {
        status: status.to_owned(),
        model: model.to_owned(),
        served_by: opt_string(&v["served_by"]),
        http_status,
        answer: opt_string(&v["answer"]),
        raw_content: opt_string(&v["raw_content"]),
        refusal: opt_value(&v["refusal"]),
        normalization,
        evidence: opt_value(&v["evidence"]),
        usage: opt_value(&v["usage"]),
        funding_lane,
        authority_effect: "None",
        ..ModelOutcome::default()
    })
}

fn residual(code: &str, detail: impl Into<String>) -> Value {
    json!({
        "schema_version": REPLAY_SCHEMA,
        "status": "TYPED_RESIDUAL",
        "residual": {"code": code, "detail": detail.into()},
        "authority_effect": AUTHORITY_EFFECT_NONE,
    })
}

/// Recorded outcomes handed back one at a time; every mismatch is kept.
struct Playback {
    turns: Vec<(String, ModelOutcome)>,
    next: usize,
    mismatch: Option<String>,
    model: String,
}

impl Playback {
    fn step(&mut self, turn: &PreparedTaskTurn) -> ModelOutcome {
        let index = self.next;
        self.next += 1;
        match self.turns.get(index) {
            Some((digest, outcome)) => {
                if *digest != turn_sha256(turn) && self.mismatch.is_none() {
                    self.mismatch = Some(format!("turn {index} asks the model something else"));
                }
                outcome.clone()
            }
            None => {
                if self.mismatch.is_none() {
                    self.mismatch = Some(format!("turn {index} was never recorded"));
                }
                ModelOutcome::not_called(&self.model, "replay: no recorded outcome")
            }
        }
    }
}

/// Verify a retained folder, then replay it and compare bytes.
///
/// The answer is `REPLAYED` (the status and every response byte match),
/// `MISMATCH` (they differ, with the first difference named) or a typed
/// residual (the folder does not verify, or the run cannot be replayed).
pub fn replay(dir: &Path) -> Value {
    let receipt = match verify_run_folder(dir) {
        Ok(r) => r,
        Err(e) => return residual("RUN_FOLDER_UNVERIFIED", e.to_string()),
    };
    let records = match AppendLogV1::open(dir.join(JOURNAL)) {
        Ok((_, records)) => records,
        Err(e) => return residual("JOURNAL_UNREADABLE", e.to_string()),
    };
    let mut request = None;
    let mut response = None;
    let mut turns = Vec::new();
    for record in &records {
        let p = &record.payload;
        match p["kind"].as_str() {
            Some("request") => request = Some(p.clone()),
            Some("response") => response = Some(p.clone()),
            Some("model_turn") => match outcome_from_record(&p["outcome"]) {
                Ok(o) => turns.push((p["turn_sha256"].as_str().unwrap_or("").to_owned(), o)),
                Err(e) => return residual("OUTCOME_UNREADABLE", e),
            },
            _ => return residual("JOURNAL_RECORD_UNKNOWN", p.to_string()),
        }
    }
    let (Some(request), Some(response)) = (request, response) else {
        return residual(
            "JOURNAL_INCOMPLETE",
            "a request and a response record are required",
        );
    };
    let path = request["path"].as_str().unwrap_or("");
    if let Some(reason) = request["body_withheld"].as_str() {
        return residual("REPLAY_BODY_WITHHELD", reason);
    }
    if path.starts_with("/v1/workbench/") {
        return residual(
            "REPLAY_STATEFUL_ROUTE",
            "a workbench step reads the engine's in-process run store",
        );
    }
    let body = match fs::read(dir.join(REQUEST_BODY)) {
        Ok(b) => b,
        Err(e) => return residual("REQUEST_BODY_MISSING", e.to_string()),
    };
    if sha256_hex(&body) != request["body_sha256"].as_str().unwrap_or("") {
        return residual(
            "REQUEST_BODY_DIGEST",
            "the stored body does not match its record",
        );
    }
    let stored = match fs::read(dir.join(RESPONSE)) {
        Ok(b) => b,
        Err(e) => return residual("RESPONSE_MISSING", e.to_string()),
    };
    let model = request["model"].as_str().unwrap_or("").to_owned();
    let recorded = turns.len();
    let mut playback = Playback {
        turns,
        next: 0,
        mismatch: None,
        model: model.clone(),
    };
    let (status, out) = if path == "/v1/analyze" {
        crate::server::analyze_body(&body, &model, |turn| playback.step(turn))
    } else if let Some(step) = path.strip_prefix("/v1/review/") {
        crate::server::review_with(step, &body, &model, |turn| playback.step(turn))
    } else {
        return residual("REPLAY_PATH_UNKNOWN", path);
    };
    let replayed = out.to_string();
    let mut differences = Vec::new();
    if let Some(m) = playback.mismatch.take() {
        differences.push(m);
    }
    if playback.next != recorded {
        differences.push(format!(
            "replay used {} recorded turns of {recorded}",
            playback.next
        ));
    }
    if response["status"].as_u64() != Some(u64::from(status)) {
        differences.push(format!(
            "status {status} where {} was recorded",
            response["status"]
        ));
    }
    if replayed.as_bytes() != stored.as_slice() {
        let at = replayed
            .bytes()
            .zip(stored.iter().copied())
            .position(|(a, b)| a != b)
            .unwrap_or_else(|| replayed.len().min(stored.len()));
        differences.push(format!("response bytes differ from byte {at}"));
    }
    json!({
        "schema_version": REPLAY_SCHEMA,
        "status": if differences.is_empty() { "REPLAYED" } else { "MISMATCH" },
        "run_id": receipt.run_id,
        "path": path,
        "recorded_turns": recorded,
        "response_sha256": sha256_hex(&stored),
        "differences": differences,
        "authority_effect": AUTHORITY_EFFECT_NONE,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn task_slugs_cover_the_public_paths_only() {
        assert_eq!(task_for_path("/v1/analyze").as_deref(), Some("analyze"));
        assert_eq!(
            task_for_path("/v1/review/section").as_deref(),
            Some("review_section")
        );
        assert_eq!(
            task_for_path("/v1/workbench/call").as_deref(),
            Some("workbench_call")
        );
        assert_eq!(
            task_for_path("/v1/review/../x").as_deref(),
            Some("review_x")
        );
        assert_eq!(task_for_path("/healthz"), None);
    }

    #[test]
    fn utc_stamp_is_compact_and_total() {
        assert_eq!(utc_stamp(0), "19700101T000000Z");
        assert_eq!(utc_stamp(1_793_000_000), "20261026T073320Z");
        assert_eq!(utc_stamp(u64::MAX), "19700101T000000Z");
    }

    #[test]
    fn a_body_with_a_credential_is_withheld() {
        assert_eq!(withheld_reason(b"{\"seed\":\"hello\"}"), None);
        assert_eq!(withheld_reason(&[0xff, 0xfe]), Some("BODY_NOT_UTF8"));
        let leaked = b"{\"seed\":\"use sk-or-v1-0123456789abcdef0123456789abcdef\"}";
        assert_eq!(withheld_reason(leaked), Some("BODY_CONTAINS_CREDENTIAL"));
    }

    #[test]
    fn an_outcome_round_trips_through_its_record() {
        let mut o = ModelOutcome::not_called("openrouter/free", "offline");
        o.funding_lane = Some(prompt_workbench::LANE_BYOK);
        let v = serde_json::to_value(&o).unwrap();
        let back = outcome_from_record(&v).unwrap();
        assert_eq!(serde_json::to_value(&back).unwrap(), v);
        let mut bad = v.clone();
        bad["funding_lane"] = json!("free_money");
        assert!(outcome_from_record(&bad)
            .unwrap_err()
            .starts_with("OUTCOME_LANE_UNKNOWN"));
        let mut bad = v;
        bad["authority_effect"] = json!("Admit");
        assert_eq!(
            outcome_from_record(&bad).unwrap_err(),
            "OUTCOME_AUTHORITY_EFFECT_NOT_NONE"
        );
    }
}
