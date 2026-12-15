//! Retention of public runs: each authorized public request becomes one sealed
//! run folder, `run_folder_verify` accepts it, and replay from the folder
//! reproduces the response bytes. No test here reaches a real provider.

mod common;
use common::*;
use omega_replay::{seal_run_folder, verify_run_folder};
use omega_symbol_game::policy::PolicyConfig;
use omega_symbol_game::public_runs::{self, PublicRunStore, REQUEST_BODY, RESPONSE};
use serde_json::{json, Value};
use std::path::{Path, PathBuf};
use std::sync::Arc;

const SEED: &str = "Explain why the sky is blue. Keep going until it's perfect.";
const PAPER: &str = "# A\n\nWe recieve 2 + 2 = 5.\n";

/// A rig whose engine keeps runs under a fresh temporary directory.
fn retaining(policy: PolicyConfig) -> (Rig, tempfile::TempDir) {
    let dir = tempfile::tempdir().unwrap();
    let mut r = rig(policy);
    let app = Arc::try_unwrap(r.app)
        .ok()
        .expect("the rig holds the only App");
    r.app = Arc::new(app.with_retention(PublicRunStore::new(dir.path().to_path_buf())));
    (r, dir)
}

fn folder(root: &Path, anchor: &Value) -> PathBuf {
    assert_eq!(anchor["status"], "ANCHORED", "{anchor}");
    root.join(anchor["run_id"].as_str().unwrap())
}

fn without_anchor(out: &Value) -> Value {
    let mut out = out.clone();
    out.as_object_mut().unwrap().remove("run_folder");
    out
}

fn folder_text(dir: &Path) -> String {
    let mut all = String::new();
    for entry in std::fs::read_dir(dir).unwrap() {
        all.push_str(&std::fs::read_to_string(entry.unwrap().path()).unwrap_or_default());
    }
    all
}

#[test]
fn a_live_analyze_is_sealed_and_replays_byte_for_byte() {
    let (r, root) = retaining(sponsor(5, 5));
    let h = headers(Some("user_a"), Some(USER_KEY));
    let (s, out) = r.post("/v1/analyze", &h, &json!({"seed": SEED}));
    assert_eq!(s, 200);
    assert_eq!(r.spy.sends(), 1);
    let dir = folder(root.path(), &out["run_folder"]);

    let receipt = verify_run_folder(&dir).expect("run_folder_verify accepts the stored run");
    assert_eq!(receipt.authority_effect, "None");
    assert!(receipt.chain_heads.contains_key("journal.jsonl"));
    let stored = std::fs::read_to_string(dir.join(RESPONSE)).unwrap();
    assert_eq!(stored, without_anchor(&out).to_string());

    let replay = public_runs::replay(&dir);
    assert_eq!(replay["status"], "REPLAYED", "{replay}");
    assert_eq!(replay["recorded_turns"], 1);
    assert_eq!(r.spy.sends(), 1, "replay dispatches nothing");

    let text = folder_text(&dir);
    for secret in [USER_KEY, HOST_KEY, TOKEN, "user_a"] {
        assert!(!text.contains(secret), "the folder holds {secret}");
    }
}

#[test]
fn offline_review_steps_replay_with_no_recorded_turns() {
    let (r, root) = retaining(PolicyConfig {
        review_enabled: true,
        ..sponsor(5, 5)
    });
    let h = headers(Some("user_a"), None);
    let body = json!({"paper": PAPER, "offline": true, "unit": "U1"});
    for step in ["plan", "section"] {
        let (s, out) = r.post(&format!("/v1/review/{step}"), &h, &body);
        assert_eq!(s, 200, "{step}");
        let replay = public_runs::replay(&folder(root.path(), &out["run_folder"]));
        assert_eq!(replay["status"], "REPLAYED", "{step}: {replay}");
        assert_eq!(replay["recorded_turns"], 0);
    }
    assert_eq!(r.spy.sends(), 0);
}

#[test]
fn a_refusal_is_retained_too() {
    let (r, root) = retaining(PolicyConfig::default());
    let (s, out) = r.post(
        "/v1/analyze",
        &headers(Some("user_a"), None),
        &json!({"seed": 3}),
    );
    assert_eq!(s, 400);
    let replay = public_runs::replay(&folder(root.path(), &out["run_folder"]));
    assert_eq!(replay["status"], "REPLAYED", "{replay}");
}

#[test]
fn an_edited_file_fails_verification_and_a_resealed_edit_fails_replay() {
    let (r, root) = retaining(PolicyConfig::default());
    let h = headers(Some("user_a"), None);
    let (_, out) = r.post("/v1/analyze", &h, &json!({"seed": SEED, "offline": true}));
    let dir = folder(root.path(), &out["run_folder"]);
    let forged = without_anchor(&out)
        .to_string()
        .replace("NOT_CALLED", "CHECKED");
    std::fs::write(dir.join(RESPONSE), &forged).unwrap();

    let replay = public_runs::replay(&dir);
    assert_eq!(replay["status"], "TYPED_RESIDUAL");
    assert_eq!(replay["residual"]["code"], "RUN_FOLDER_UNVERIFIED");

    // Someone who can rewrite the receipt still cannot make replay agree.
    std::fs::remove_file(dir.join("receipt.json")).unwrap();
    seal_run_folder(&dir, None, None, None).unwrap();
    verify_run_folder(&dir).expect("the forged folder is self-consistent");
    let replay = public_runs::replay(&dir);
    assert_eq!(replay["status"], "MISMATCH", "{replay}");
    assert!(replay["differences"][0]
        .as_str()
        .unwrap()
        .starts_with("response bytes differ"));
}

#[test]
fn a_body_holding_a_credential_is_withheld_and_its_replay_is_a_residual() {
    let (r, root) = retaining(PolicyConfig::default());
    let seed = format!("my key is {HOST_KEY}");
    let (_, out) = r.post(
        "/v1/analyze",
        &headers(Some("user_a"), None),
        &json!({"seed": seed, "offline": true}),
    );
    let dir = folder(root.path(), &out["run_folder"]);
    assert!(!dir.join(REQUEST_BODY).exists());
    verify_run_folder(&dir).unwrap();
    let replay = public_runs::replay(&dir);
    assert_eq!(
        replay["residual"]["code"], "REPLAY_BODY_WITHHELD",
        "{replay}"
    );
}

#[test]
fn a_workbench_step_is_kept_and_its_replay_names_the_state_it_needs() {
    let (r, root) = retaining(PolicyConfig::default());
    let (s, out) = r.post(
        "/v1/workbench/prepare",
        &headers(Some("alice"), None),
        &json!({"seed": "Write a welcome note for new staff.", "mode": "offline"}),
    );
    assert_eq!(s, 200, "{out}");
    let dir = folder(root.path(), &out["run_folder"]);
    verify_run_folder(&dir).unwrap();
    let replay = public_runs::replay(&dir);
    assert_eq!(replay["residual"]["code"], "REPLAY_STATEFUL_ROUTE");
}

#[test]
fn unauthorized_and_non_public_requests_keep_nothing() {
    let (r, root) = retaining(PolicyConfig::default());
    let mut h = headers(Some("user_a"), None);
    h.authorization = Some("Bearer wrong-token-wrong-token-wrong".to_owned());
    let (s, out) = r.post("/v1/analyze", &h, &json!({"seed": SEED}));
    assert_eq!(s, 401);
    assert!(out.get("run_folder").is_none());
    let (_, out) = r.app.route("GET", "/healthz", &headers(None, None), b"");
    assert!(out.get("run_folder").is_none());
    assert_eq!(
        std::fs::read_dir(root.path())
            .map(|d| d.count())
            .unwrap_or(0),
        0
    );
}

#[test]
fn without_retention_the_response_carries_no_anchor() {
    let r = rig(PolicyConfig::default());
    let (_, out) = r.post(
        "/v1/analyze",
        &headers(Some("user_a"), None),
        &json!({"seed": SEED, "offline": true}),
    );
    assert!(out.get("run_folder").is_none());
}

#[test]
fn the_runtime_action_replays_a_stored_run() {
    use omega_symbol_game::invoke::{
        dispatch_runtime_request, RuntimeRequestV1, RUNTIME_REQUEST_SCHEMA,
    };
    let (r, root) = retaining(PolicyConfig::default());
    let (_, out) = r.post(
        "/v1/analyze",
        &headers(Some("user_a"), None),
        &json!({"seed": SEED, "offline": true}),
    );
    let dir = folder(root.path(), &out["run_folder"]);
    let ask = |payload: Value| {
        dispatch_runtime_request(&RuntimeRequestV1 {
            schema_version: RUNTIME_REQUEST_SCHEMA.to_owned(),
            action: "public_run_replay".to_owned(),
            payload,
        })
    };
    let outcome = ask(json!({"run_dir": dir.display().to_string()}));
    assert!(outcome.success, "{:?}", outcome.error);
    assert_eq!(outcome.result.as_ref().unwrap()["status"], "REPLAYED");
    assert!(!ask(json!({"dir": "x"})).success);
    let missing = ask(json!({"run_dir": root.path().join("absent").display().to_string()}));
    assert_eq!(
        missing.result.as_ref().unwrap()["residual"]["code"],
        "RUN_FOLDER_UNVERIFIED"
    );
}
