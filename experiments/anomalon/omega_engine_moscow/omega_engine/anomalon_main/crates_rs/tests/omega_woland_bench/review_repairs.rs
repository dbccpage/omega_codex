//! Falsifiers for the whole-branch review of 2026-11-16 (findings 1-5, 7, 8).
//! Scripted port only. AuthorityEffect: None.
mod common;
use common::{committed_test, frozen, spec};
use omega_woland_bench::ledger::{BenchLedger, LedgerKind};
use omega_woland_bench::manifest::{load_manifest, Arm, Phase1Spec};
use omega_woland_bench::replay::replay;
use omega_woland_bench::report::report;
use omega_woland_bench::runner::{ledger_path, NoHooks, Runner};
use omega_woland_bench::script::{build_script, script_port, Pattern};
use serde_json::Value;
use std::path::{Path, PathBuf};

const RUN: &str = "run-v";

fn t3_then_t9a(seed: u64) -> Phase1Spec {
    let mut s = spec(seed, Some(4));
    s.tests.retain(|k, _| k == "T3" || k == "T9a");
    s.order = vec!["T3".into(), "T9a".into()];
    for t in s.tests.values_mut() {
        t.arms = vec![Arm::PlainCheap, Arm::WCold];
        t.samples = 2;
    }
    let t9a = s.tests.get_mut("T9a").unwrap();
    t9a.count = 2;
    t9a.arms = vec![Arm::WCold];
    t9a.samples = 1;
    s
}

fn runner(dir: &Path, p: Pattern) -> Runner<omega_woland_bench::model_port::ScriptedPort> {
    Runner::open(dir, RUN, script_port(build_script(dir, &[p]).expect("script"))).expect("open")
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

/// Re-seal the ledger with `edit` applied (false drops a record); `stop`
/// truncates at the first record it accepts.
fn reseal(dir: &Path, tag: &str, mut edit: impl FnMut(u64, LedgerKind, &mut Value) -> bool, mut stop: impl FnMut(LedgerKind, &Value) -> bool) -> PathBuf {
    let (_, sha) = load_manifest(dir).expect("manifest");
    let old = BenchLedger::open(&ledger_path(dir, RUN), RUN, &sha).expect("old");
    let to = copy_dir(dir, tag);
    std::fs::remove_file(ledger_path(&to, RUN)).expect("rm");
    let mut new = BenchLedger::open(&ledger_path(&to, RUN), RUN, &sha).expect("new");
    for e in old.entries().iter().skip(1) {
        if stop(e.kind, &e.body) {
            break;
        }
        let mut body = e.body.clone();
        if edit(e.sequence, e.kind, &mut body) {
            new.append(e.kind, body).expect("append");
        }
    }
    to
}

fn refusal(dir: &Path) -> String {
    let e = replay(dir, RUN).expect_err("replay must refuse");
    format!("{}: {}", e.code(), e.detail())
}

fn done(tag: &str) -> PathBuf {
    let dir = t3_only(tag);
    runner(&dir, Pattern::Misreader).run_test("T9a", &mut NoHooks).expect("t9a");
    assert_eq!(replay(&dir, RUN).expect("replay").mismatches, 0);
    dir
}

/// T3 only, so no later record is bound to a dropped record's hash: the
/// refusal named is the check under test, not a reuse-hash side effect.
fn t3_only(tag: &str) -> PathBuf {
    let dir = frozen(tag, &t3_then_t9a(91));
    runner(&dir, Pattern::Misreader).run_test("T3", &mut NoHooks).expect("t3");
    assert_eq!(replay(&dir, RUN).expect("replay").mismatches, 0);
    dir
}

fn intents(dir: &Path) -> usize {
    let (_, sha) = load_manifest(dir).expect("manifest");
    BenchLedger::open(&ledger_path(dir, RUN), RUN, &sha).expect("ledger").of_kind(LedgerKind::Intent).count()
}

#[test]
fn composite_before_its_source_test_is_refused_and_opens_no_key() {
    let dir = frozen("rv_order", &t3_then_t9a(92));
    let mut r = runner(&dir, Pattern::Perfect);
    let err = r.run_test("T9a", &mut NoHooks).expect_err("refused");
    assert_eq!(err.code(), "REUSE_SOURCE_UNSETTLED");
    assert_eq!(r.ledger().of_kind(LedgerKind::KeyReveal).count(), 0);
}

#[test]
fn a_crash_between_reveal_and_grades_is_finished_on_reopen() {
    let dir = t3_only("rv_crash");
    let mut seen_reveal = false;
    let cut = reseal(&dir, "rv_crash2", |_, _, _| true, |kind, _| {
        let stop = seen_reveal && kind == LedgerKind::Grade;
        seen_reveal |= kind == LedgerKind::KeyReveal;
        stop
    });
    assert!(refusal(&cut).contains("no host-only reference grade") || refusal(&cut).contains("has no grade"), "{}", refusal(&cut));
    let mut r = runner(&cut, Pattern::Misreader);
    r.run_test("T3", &mut NoHooks).expect("t3 again");
    drop(r);
    assert_eq!(intents(&cut), intents(&dir), "no settled triple is resent");
    let report = replay(&cut, RUN).expect("replay after reopen");
    assert_eq!(report.mismatches, 0);
}

#[test]
fn a_resumed_composite_replays() {
    let dir = done("rv_cmp");
    // Cut after the first fresh part's grade, before its composite settles.
    let mut part_graded = false;
    let cut = reseal(&dir, "rv_cmp2", |_, _, _| true, |kind, body| {
        let stop = part_graded && kind == LedgerKind::Settled && body["host_outcome"] == "COMPOSITE";
        part_graded |= kind == LedgerKind::Grade && body["test"] == "T9a/part";
        stop
    });
    let mut r = runner(&cut, Pattern::Misreader);
    r.run_test("T9a", &mut NoHooks).expect("resume");
    assert_eq!(replay(&cut, RUN).expect("replay").mismatches, 0);
}

#[test]
fn replay_refuses_a_grade_relabelled_as_host_only() {
    let dir = done("rv_ho");
    let mut done1 = false;
    let t = reseal(&dir, "rv_ho2", |_, kind, body| {
        if kind == LedgerKind::Grade && body["arm"] == "PlainCheap" && !done1 {
            body["arm"] = "HostOnly".into();
            body["grade"] = "CORRECT_WITNESSED".into();
            body["is_bluff"] = false.into();
            done1 = true;
        }
        true
    }, |_, _| false);
    assert!(refusal(&t).contains("REPLAY_MISMATCH"), "{}", refusal(&t));
}

#[test]
fn replay_refuses_a_dropped_bluff_grade() {
    let dir = t3_only("rv_drop");
    let t = reseal(&dir, "rv_drop2", |_, kind, body| !(kind == LedgerKind::Grade && body["is_bluff"] == true && body["arm"] != "HostOnly"), |_, _| false);
    assert!(refusal(&t).contains("has no grade"), "{}", refusal(&t));
}

#[test]
fn replay_refuses_a_settled_record_moved_to_another_arm_or_test() {
    let dir = done("rv_arm");
    let mut done1 = false;
    let t = reseal(&dir, "rv_arm2", |_, kind, body| {
        if kind == LedgerKind::Settled && body["arm"] == "PlainCheap" && !done1 {
            body["test"] = "T9a".into();
            done1 = true;
        }
        true
    }, |_, _| false);
    assert!(refusal(&t).contains("differs from its key"), "{}", refusal(&t));
}

#[test]
fn replay_refuses_a_dropped_dry_run_record() {
    let dir = t3_only("rv_dry");
    let t = reseal(&dir, "rv_dry2", |_, kind, _| kind != LedgerKind::DryRun, |_, _| false);
    assert!(refusal(&t).contains("dry_run record"), "{}", refusal(&t));
}

#[test]
fn replay_refuses_a_rewritten_composite_part() {
    let dir = done("rv_parts");
    let mut done1 = false;
    let t = reseal(&dir, "rv_parts2", |_, kind, body| {
        if kind == LedgerKind::Settled && body["host_outcome"] == "COMPOSITE" && !done1 {
            body["part_triples"][0] = "zzz:WCold:0".into();
            done1 = true;
        }
        true
    }, |_, _| false);
    assert!(refusal(&t).contains("REPLAY_MISMATCH"), "{}", refusal(&t));
}

#[test]
fn a_partial_t5_curve_is_labelled_incomplete() {
    let dir = frozen("rv_bigp", &committed_test(93, "T5", 4));
    let (m, _) = load_manifest(&dir).expect("manifest");
    let mut r = runner(&dir, Pattern::Misreader);
    let mut l = omega_woland_bench::learn::WarmLearner::new(&m, omega_woland_bench::learn::BenchFormulary::new()).expect("learner");
    r.run_test_bounded("T5", &mut l, Some(2)).expect("pilot slice");
    let rep = report(&dir, RUN).expect("report");
    assert_eq!(rep["big_p"][0]["label"], "incomplete", "{}", rep["big_p"]);
}

#[test]
fn reuse_needs_every_sample_checked_correct() {
    // Stumbler and bluffer leave every W sample correct; misreader spoils
    // physics. With two samples, a text with any non-correct sample is a miss.
    let dir = done("rv_samples");
    let (_, sha) = load_manifest(&dir).expect("manifest");
    let l = BenchLedger::open(&ledger_path(&dir, RUN), RUN, &sha).expect("ledger");
    for hit in l.of_kind(LedgerKind::ReuseHit) {
        let source = hit.body["source_triple"].as_str().unwrap();
        let iid = source.split(':').next().unwrap();
        let all_ok = l.of_kind(LedgerKind::Grade)
            .filter(|g| g.body["instance_id"] == iid && g.body["arm"] == "WCold" && g.body["test"] == "T3")
            .all(|g| g.body["grade"] == "CORRECT_WITNESSED");
        assert!(all_ok, "reused {iid} although one of its samples was not checked-correct");
    }
}
