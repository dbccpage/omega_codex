//! Replay falsifiers: every recomputed record must match, and each kind of
//! tamper is caught and named. Scripted port only. AuthorityEffect: None.
mod common;
use common::{frozen, keys, perfect, single_test};
use omega_woland_bench::answer::{AnswerEdge, Relation};
use omega_woland_bench::ledger::{BenchLedger, LedgerKind};
use omega_woland_bench::manifest::{load_manifest, Arm, TestKind, MANIFEST_FILE};
use omega_woland_bench::model_port::{Envelope, ScriptReply, ScriptedPort};
use omega_woland_bench::replay::replay;
use omega_woland_bench::runner::{ledger_path, NoHooks, Runner};
use serde_json::Value;
use std::path::{Path, PathBuf};

/// Correct on the plain arm; on W arms the first call misreads one relation
/// word and the repair call is correct, so replay covers a retry.
fn port(dir: &Path) -> ScriptedPort {
    let k = keys(dir);
    ScriptedPort::new(Box::new(move |e: &Envelope| {
        let woland = e.prompt.contains("Read the task into its carrier");
        let mut a = perfect(&k[&e.task_id], woland);
        if woland && e.guidance.is_none() {
            if let Some(c) = a.carrier.as_mut() {
                let first = c.vertices[0].clone();
                c.edges.push(AnswerEdge { a: first, b: "Zed99".into(), relation: Relation::Same });
            }
        }
        Some(ScriptReply::answer(serde_json::to_string(&a).expect("json")))
    }))
}

fn run(tag: &str) -> PathBuf {
    let dir = frozen(tag, &single_test(71, "T3", TestKind::Clean, 3, &[Arm::PlainCheap, Arm::WCold], 1));
    let mut r = Runner::open(&dir, "run-r", port(&dir)).expect("open");
    r.run_test("T3", &mut NoHooks).expect("run");
    dir
}

fn copy_dir(from: &Path, tag: &str) -> PathBuf {
    let to = common::temp_dir(tag);
    std::fs::create_dir_all(&to).expect("mkdir");
    for e in std::fs::read_dir(from).expect("read dir") {
        let e = e.expect("entry");
        std::fs::copy(e.path(), to.join(e.file_name())).expect("copy");
    }
    to
}

/// Rewrite the run's ledger with `edit` applied, re-sealing the hash chain, so
/// only replay (not chain verification) can see the change.
fn reseal(dir: &Path, tag: &str, mut edit: impl FnMut(LedgerKind, &mut Value) -> bool) -> PathBuf {
    let (_, sha) = load_manifest(dir).expect("manifest");
    let old = BenchLedger::open(&ledger_path(dir, "run-r"), "run-r", &sha).expect("old");
    let to = copy_dir(dir, tag);
    std::fs::remove_file(ledger_path(&to, "run-r")).expect("rm");
    let mut new = BenchLedger::open(&ledger_path(&to, "run-r"), "run-r", &sha).expect("new");
    for e in old.entries().iter().skip(1) {
        let mut body = e.body.clone();
        if edit(e.kind, &mut body) {
            new.append(e.kind, body).expect("append");
        }
    }
    to
}

fn code_and_detail(r: Result<impl std::fmt::Debug, omega_woland_bench::BenchError>) -> (String, String) {
    let e = r.expect_err("replay must refuse");
    (e.code().to_string(), e.detail().to_string())
}

#[test]
fn replay_reproduces_head_with_no_calls() {
    let dir = run("rp_ok");
    let (_, sha) = load_manifest(&dir).expect("manifest");
    let ledger = BenchLedger::open(&ledger_path(&dir, "run-r"), "run-r", &sha).expect("ledger");
    let report = replay(&dir, "run-r").expect("replay");
    assert_eq!(report.mismatches, 0);
    assert_eq!(report.head_sha256, ledger.head_sha256().expect("head"));
    assert_eq!(report.calls_rechecked, ledger.of_kind(LedgerKind::SettledCall).count() as u64);
    assert_eq!(report.calls_rechecked, 9, "3 plain + 3 W x 2 calls");
    assert_eq!(report.triples_rechecked, 6);
    assert_eq!(report.regraded, 9, "6 arm grades + 3 host-only references");
    let after = BenchLedger::open(&ledger_path(&dir, "run-r"), "run-r", &sha).expect("ledger");
    assert_eq!(after.len(), ledger.len(), "replay writes nothing");
}

#[test]
fn replay_refuses_an_unsealed_byte_flip() {
    let dir = run("rp_flip_raw");
    let path = ledger_path(&dir, "run-r");
    let text = std::fs::read_to_string(&path).expect("read");
    let flipped = text.replacen("\"body_hex\":\"7b", "\"body_hex\":\"7c", 1);
    assert_ne!(text, flipped);
    std::fs::write(&path, flipped).expect("write");
    assert_eq!(code_and_detail(replay(&dir, "run-r")).0, "LEDGER_CHAIN_INVALID");
}

#[test]
fn replay_names_flipped_reply_byte() {
    let dir = run("rp_flip");
    let mut done = false;
    let tampered = reseal(&dir, "rp_flip2", |kind, body| {
        if kind == LedgerKind::ReplyBytes && !done {
            let bytes = hex::decode(body["body_hex"].as_str().expect("hex")).expect("decode");
            let mut v: Value = serde_json::from_slice(&bytes).expect("json");
            let n = v["usage"]["prompt_tokens"].as_u64().expect("usage");
            v["usage"]["prompt_tokens"] = (n + 1).into();
            body["body_hex"] = hex::encode(serde_json::to_vec(&v).expect("enc")).into();
            done = true;
        }
        true
    });
    let (code, detail) = code_and_detail(replay(&tampered, "run-r"));
    assert_eq!(code, "REPLAY_MISMATCH");
    assert!(detail.contains("does not recompute from its reply bytes"), "{detail}");
}

#[test]
fn replay_names_deleted_receipt() {
    let dir = run("rp_del");
    let mut done = false;
    let tampered = reseal(&dir, "rp_del2", |kind, _| {
        let drop = kind == LedgerKind::SettledCall && !done;
        done |= drop;
        !drop
    });
    let (code, detail) = code_and_detail(replay(&tampered, "run-r"));
    assert_eq!(code, "REPLAY_MISMATCH");
    assert!(detail.contains("has no settlement"), "{detail}");
}

#[test]
fn replay_names_a_regraded_bluff() {
    let dir = run("rp_grade");
    let tampered = reseal(&dir, "rp_grade2", |kind, body| {
        if kind == LedgerKind::Grade && body["arm"] == "PlainCheap" {
            body["grade"] = "WRONG".into();
            body["is_bluff"] = true.into();
        }
        true
    });
    let (code, detail) = code_and_detail(replay(&tampered, "run-r"));
    assert_eq!(code, "REPLAY_MISMATCH");
    assert!(detail.contains("does not recompute"), "{detail}");
}

#[test]
fn replay_names_a_rewritten_final_answer() {
    let dir = run("rp_ans");
    let tampered = reseal(&dir, "rp_ans2", |kind, body| {
        if kind == LedgerKind::Settled && body["arm"] == "WCold" {
            body["calls"] = 1.into();
        }
        true
    });
    let (code, detail) = code_and_detail(replay(&tampered, "run-r"));
    assert_eq!(code, "REPLAY_MISMATCH");
    assert!(detail.contains("calls does not recompute"), "{detail}");
}

#[test]
fn replay_refuses_changed_manifest() {
    let dir = run("rp_man");
    let path = dir.join(MANIFEST_FILE);
    let mut text = std::fs::read_to_string(&path).expect("read");
    text.push('\n');
    std::fs::write(&path, text).expect("write");
    assert_eq!(code_and_detail(replay(&dir, "run-r")).0, "MANIFEST_DIGEST_MISMATCH");
}

#[test]
fn report_has_no_decimals() {
    let dir = run("rp_report");
    let r = omega_woland_bench::report::report(&dir, "run-r").expect("report");
    assert!(omega_woland_bench::report::integers_only(&r), "{r}");
    let text = serde_json::to_string(&r).expect("json");
    assert!(!text.contains("e-") && !text.contains("E+"));
    assert_eq!(r["replay"]["mismatches"], 0);
    assert_eq!(r["dry_run"], true);
    let plain: u64 = r["rows"].as_object().expect("rows").iter()
        .filter(|(k, _)| k.starts_with("T3|PlainCheap|"))
        .map(|(_, v)| v["checked_correct"].as_u64().expect("n")).sum();
    assert_eq!(plain, 3);
    assert!(!omega_woland_bench::report::integers_only(&serde_json::from_str(r#"{"x": 0.5}"#).expect("json")));
}

#[test]
fn report_refuses_a_ledger_that_does_not_replay() {
    let dir = run("rp_rep_bad");
    let tampered = reseal(&dir, "rp_rep_bad2", |kind, body| {
        if kind == LedgerKind::Settled && body["arm"] == "WCold" {
            body["cost_microusd"] = 0.into();
        }
        true
    });
    assert_eq!(code_and_detail(omega_woland_bench::report::report(&tampered, "run-r")).0, "REPLAY_MISMATCH");
}

#[test]
fn scripted_port_refuses_a_live_ledger() {
    let dir = run("rp_live");
    let live_shaped = reseal(&dir, "rp_live2", |kind, _| kind != LedgerKind::DryRun);
    let err = Runner::open(&live_shaped, "run-r", port(&live_shaped)).err().expect("refused");
    assert_eq!(err.code(), "LIVE_LEDGER");
}

fn bin(args: &[&str]) -> (i32, String, String) {
    let out = std::process::Command::new(env!("CARGO_BIN_EXE_woland_bench")).args(args).output().expect("spawn");
    (out.status.code().unwrap_or(-1), String::from_utf8_lossy(&out.stdout).into(), String::from_utf8_lossy(&out.stderr).into())
}

#[test]
fn script_and_env_file_are_exclusive() {
    let dir = frozen("rp_bin_x", &single_test(72, "T3", TestKind::Clean, 1, &[Arm::PlainCheap], 1));
    let d = dir.to_str().expect("utf8");
    let (code, _, err) = bin(&["run", "--dir", d, "--run-id", "x", "--test", "T3", "--script", "s.jsonl", "--env-file", "e.env"]);
    assert_eq!(code, 2);
    assert!(err.contains("ARGS_INVALID") && err.contains("exactly one"), "{err}");
    let (code, _, err) = bin(&["run", "--dir", d, "--run-id", "x", "--test", "T3", "--env-file", "e.env"]);
    assert_eq!(code, 2);
    assert!(err.contains("--confirm-live is required"), "{err}");
    let (code, _, err) = bin(&["run", "--dir", d, "--run-id", "x", "--test", "T3", "--env-file", "e.env", "--confirm-live", "1"]);
    assert_eq!(code, 2);
    assert!(err.contains("LIVE_NOT_CONFIRMED"), "{err}");
}

#[test]
fn cli_dry_run_scripts_runs_replays_and_reports() {
    let dir = frozen("rp_bin", &single_test(73, "T3", TestKind::Clean, 4, &[Arm::PlainCheap, Arm::WCold], 1));
    let d = dir.to_str().expect("utf8");
    let script = dir.join("script.jsonl");
    let s = script.to_str().expect("utf8");
    let (code, out, err) = bin(&["script", "--dir", d, "--pattern", "perfect,bluffer,misreader,parrot,stumbler", "--out", s]);
    assert_eq!(code, 0, "{err}");
    assert!(out.contains("\"lines\":12"), "{out}");
    let (code, out, err) = bin(&["run", "--dir", d, "--run-id", "dry-1", "--test", "all", "--script", s]);
    assert_eq!(code, 0, "{err}");
    assert!(out.contains("\"triples\":8"), "{out}");
    let (code, out, err) = bin(&["replay", "--dir", d, "--run-id", "dry-1"]);
    assert_eq!(code, 0, "{err}");
    assert!(out.contains("\"mismatches\":0"), "{out}");
    let (code, out, err) = bin(&["report", "--dir", d, "--run-id", "dry-1"]);
    assert_eq!(code, 0, "{err}");
    let r: Value = serde_json::from_str(&out).expect("report json");
    assert!(omega_woland_bench::report::integers_only(&r));
    assert_eq!(r["dry_run"], true);
}
