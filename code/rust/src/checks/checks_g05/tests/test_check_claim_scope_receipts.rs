#![cfg(feature = "grp_d")]
//! Tests for `check_claim_scope_receipts`. OPERATIONAL check.
//!
//! Ported from tests/test_check_claim_scope_receipts.py. The INJECTIONS list of that file
//! lives in the library (`claim_scope_receipts::injections`) as data, so that the mutation
//! census can feed each corrupted input to the check itself; each entry names one declared
//! refusal code and the check must emit exactly that code.

use checks_g05::claim_scope_receipts as m;
use checks_g05::claim_scope_receipts::fixture::{self, Run};
use checks_g05::jsonw::{self, Opts, J};
use std::collections::BTreeSet;
use std::process::Command;

fn set(mut j: J, k: &str, v: J) -> J {
    j.set(k, v);
    j
}

fn strs(items: &[&str]) -> J {
    J::arr(items.iter().map(|s| J::s(*s)))
}

fn node(title: &str, statement: &str) -> J {
    J::obj([("title", J::s(title)), ("statement", J::s(statement))])
}

fn labels(items: &[&str]) -> BTreeSet<String> {
    items.iter().map(|s| s.to_string()).collect()
}

/// The four PFP@8050c66 scope_falsifier_fixtures.json cases.
#[test]
fn pfp_fixture_cases() {
    let cases: [(&[&str], &[&str], bool); 4] = [
        (&["finite", "general"], &["finite"], true),
        (&["finite"], &["finite", "general"], false),
        (&["formal"], &["computed"], true),
        (&["computed"], &["computed"], false),
    ];
    for (claim, evidence, hit) in cases {
        assert_eq!(!m::scope_exceeds(claim, evidence).is_empty(), hit, "{claim:?} {evidence:?}");
    }
    assert_eq!(m::scope_exceeds(&["b", "a", "c"], &["c"]), ["a", "b"]);
}

#[test]
fn positive_fixture_passes() {
    let report = fixture::run(&Run::default());
    assert_eq!(report.g("refusals"), &J::Arr(vec![]));
    assert_eq!(report.g("claims"), &J::i(3));
}

#[test]
fn claim_labels_from_fixed_phrases() {
    let dag = fixture::dag();
    assert_eq!(
        m::claim_labels(&dag.g("nodes").items()[0]),
        labels(&["excludes:Classical.choice", "excludes:sorryAx", "theorem_count:2"])
    );
    assert!(m::claim_labels(&node("Choice-Free Toy", "")).contains("excludes:Classical.choice"));
    assert!(m::claim_labels(&node("Choice-Freedom Toy", "")).is_empty());
    assert_eq!(m::claim_labels(&node("", "Toy (Slice S2, 6 theorems, x)")), labels(&["theorem_count:6"]));
    assert_eq!(m::claim_labels(&node("", "Toy (Slices S2 and S3,  7 Lean theorems)")), labels(&["theorem_count:7"]));
    // a count that is not inside the parenthesis pattern is not a claim label
    assert!(m::claim_labels(&node("", "Toy, 3 theorems")).is_empty());
    assert!(m::claim_labels(&node("", "Toy (3 theoremsx)")).is_empty());
}

#[test]
fn slice_count_matches_node_theorems() {
    let dag = fixture::with_node_artifacts(
        &[("statement", J::s("Toy (Slice S1, 1 theorems): a toy."))],
        &[("lean_theorems", strs(&["a"]))],
    );
    assert!(fixture::codes_of(&Run { dag, ..Run::default() }).is_empty());
}

#[test]
fn auditor_reported_but_not_refused_by_default() {
    let report = fixture::run(&Run { dag: fixture::auditor_dag(), auditor: true, ..Run::default() });
    assert_eq!(report.g("refusals"), &J::Arr(vec![]));
    assert_eq!(m::row_codes(report.g("advisories")), ["AUDITOR_WIDER_THAN_CLAIM"]);
    // the binding also holds through artifacts.rust_modules
    let dag = fixture::with_node_artifacts(&[], &[("rust_modules", strs(&["pkg/toy.rs"]))]);
    let report = fixture::run(&Run { dag, auditor: true, ..Run::default() });
    assert_eq!(m::row_codes(report.g("advisories")), ["AUDITOR_WIDER_THAN_CLAIM"]);
    // and a node bound to no auditor package is not reported
    let report = fixture::run(&Run { auditor: true, ..Run::default() });
    assert_eq!(report.g("advisories"), &J::Arr(vec![]));
}

#[test]
fn auditor_allowed_axioms_are_read_from_source_text() {
    let allowed = m::auditor_allowed(&codex_check_common::repo_path(m::AUDITOR)).expect("auditor source");
    assert!(allowed.contains("Classical.choice"));
    assert!(allowed.contains("propext"));
    assert!(m::auditor_allowed(&codex_check_common::repo_path("no/such/auditor.rs")).is_none());
}

#[test]
fn injections_exact() {
    let all = m::injections();
    let declared: BTreeSet<&str> = all.iter().map(|i| i.code).collect();
    assert_eq!(declared, m::REFUSAL_CODES.iter().copied().collect::<BTreeSet<_>>());
    for inj in all {
        assert_eq!(m::census_entry(&inj.payload), [inj.code], "{}", inj.name);
    }
}

#[test]
fn inventory_rows_must_match_theorems_checked() {
    let one_row = jsonw::J::obj([("a", strs(&["propext"]))]);
    let codes = |r: Run| fixture::codes_of(&r);
    assert_eq!(
        codes(Run { receipt: set(fixture::receipt(), "dependencies", one_row), ..Run::default() }),
        ["INVENTORY_INCOMPLETE"]
    );
    assert_eq!(
        codes(Run { receipt: set(fixture::receipt(), "theorems_checked", J::Bool(true)), ..Run::default() }),
        ["INVENTORY_INCOMPLETE"]
    );
    assert_eq!(
        codes(Run { dag: fixture::with_node_artifacts(&[], &[("lean_theorems", J::Arr(vec![]))]), ..Run::default() }),
        ["INVENTORY_INCOMPLETE"]
    );
}

#[test]
fn malformed_rows_are_refused() {
    let deps = J::obj([("a", J::arr([strs(&["Classical.choice"])])), ("b", J::Arr(vec![]))]);
    assert_eq!(
        fixture::codes_of(&Run { receipt: set(fixture::receipt(), "dependencies", deps), ..Run::default() }),
        ["RECEIPT_UNVERIFIED"]
    );
    let inv = J::arr([J::obj([("module", J::s("Toy")), ("theorems_checked", J::s("x"))])]);
    assert_eq!(
        fixture::codes_of(&Run { dag: set(fixture::dag(), "lean_inventory", inv), ..Run::default() }),
        ["MALFORMED_DAG"]
    );
    assert_eq!(
        fixture::codes_of(&Run { dag: set(fixture::dag(), "lean_inventory", strs(&["Toy"])), ..Run::default() }),
        ["MALFORMED_DAG"]
    );
}

#[test]
fn receipt_path_outside_root_is_missing() {
    // A valid receipt outside the root must not be read as the node's evidence.
    let outside = m::TempDir::new("outside").unwrap();
    let path = outside.path().join("toy_verification.json");
    std::fs::write(&path, jsonw::dumps(&fixture::receipt(), Opts::default())).unwrap();
    let dag = fixture::with_node_artifacts(&[], &[("receipt_json", J::s(path.to_string_lossy().into_owned()))]);
    assert_eq!(fixture::codes_of(&Run { dag, ..Run::default() }), ["RECEIPT_MISSING"]);
}

#[test]
fn lean_theorems_count_phrase_is_parsed() {
    let dag = fixture::with_node(&[("statement", J::s("Toy (3 Lean theorems, zero sorry): x"))]);
    assert_eq!(fixture::codes_of(&Run { dag, ..Run::default() }), ["CLAIM_SCOPE_EXCEEDS_EVIDENCE"]);
}

#[test]
fn other_count_and_choice_phrases_are_listed() {
    for text in [
        "Toy, 3 theorems, zero sorry: x",
        "Toy: no Classical.choice anywhere.",
        "Toy: free of Classical.choice.",
        "Toy: 0 Classical.choice.",
        "Toy: all forms are axiom-free.",
    ] {
        let dag = fixture::with_node(&[("statement", J::s(format!("{text} (zero sorry)")))]);
        let report = fixture::run(&Run { dag, ..Run::default() });
        assert!(!report.g("unparsed_scope_phrases").items().is_empty(), "{text}");
    }
    let report = fixture::run(&Run::default());
    assert_eq!(report.g("unparsed_scope_phrases"), &J::Arr(vec![]));
}

#[test]
fn global_advisory_flag_moves_count_mismatch() {
    let dag = set(fixture::dag(), "claim_hygiene_scope", J::obj([("supports", J::s("75 derived results."))]));
    let report = fixture::run(&Run { dag, global_advisory: true, ..Run::default() });
    assert_eq!(report.g("refusals"), &J::Arr(vec![]));
    assert_eq!(m::row_codes(report.g("advisories")), ["GLOBAL_SCOPE_COUNT_MISMATCH"]);
}

#[test]
fn verdict_keys() {
    for k in ["verified", "STATUS", "is_ok", "has_proof", "lean_verified", "passed", "status\n"] {
        assert!(m::is_verdict_key(k), "{k}");
    }
    for k in ["nodes", "verifiedx", "statuses", "edges", "isok"] {
        assert!(!m::is_verdict_key(k), "{k}");
    }
}

#[test]
fn current_dag_has_no_receipt_overclaim() {
    let report = m::check_dag(&m::probe_positive().unwrap(), &m::Options::default());
    let codes = m::codes(&report);
    for absent in ["CLAIM_SCOPE_EXCEEDS_EVIDENCE", "MALFORMED_DAG", "INVENTORY_INCOMPLETE"] {
        assert!(!codes.iter().any(|c| c == absent), "{absent}: {codes:?}");
    }
    // GLOBAL_SCOPE_COUNT_MISMATCH is excluded on purpose: the claim_hygiene_scope text is
    // DAG prose that can be stale until the DAG is regenerated; the CLI exits 1 then.
    assert!(report.g("claims").as_int().unwrap() > &0.into());
    // some Lean module is bound to the axiom auditor on the current DAG
    assert!(!report.g("auditor_bound_modules").items().is_empty());
}

#[test]
fn cli_prints_sorted_report_and_verdict_line() {
    let out = Command::new(env!("CARGO_BIN_EXE_check_claim_scope_receipts")).arg("--global-advisory").output().unwrap();
    let text = String::from_utf8(out.stdout).unwrap();
    let code = out.status.code().unwrap();
    assert!(code == 0 || code == 1, "{text}");
    let last = text.trim_end().lines().last().unwrap();
    assert_eq!(last, if code == 0 { "PASS" } else { "REFUSED" });
    let body = &text[..text.trim_end().rfind('\n').unwrap()];
    let rep: serde_json::Value = serde_json::from_str(body).unwrap();
    assert_eq!(rep["label"], "OPERATIONAL");
    assert_eq!(rep["refusals"].as_array().unwrap().is_empty(), code == 0);
    assert!(body.starts_with("{\n \"advisories\": ["));

    let bad = Command::new(env!("CARGO_BIN_EXE_check_claim_scope_receipts")).args(["--dag", "no/such/dag.json"]).output().unwrap();
    assert_eq!(bad.status.code(), Some(2));
    assert!(String::from_utf8(bad.stdout).unwrap().contains("MALFORMED_DAG"));
}
