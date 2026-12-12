//! Tests for the environment axiom census (former
//! tests/test_check_environment_axiom_census.py). OPERATIONAL check.
//!
//! The decision and parsing are tested on output recorded from a Lean 4.33.0 run of the
//! generated census over three modules. The full census over every lakefile root runs
//! only with OMEGA_TEST_AXIOM_CENSUS=1 (it needs a built .lake).

use checks_g07::check_environment_axiom_census as m;
use codex_check_common::{repo_root, sha256_hex};
use serde_json::{json, Value};
use std::collections::BTreeMap;

fn modules() -> Vec<String> {
    ["PrimitiveDifference", "ZeroEquivalence", "WitnessedDifference.AxiomReport"].map(String::from).to_vec()
}

fn policies() -> m::Policies {
    let set = |xs: &[&str]| xs.iter().map(|s| s.to_string()).collect();
    BTreeMap::from([
        ("PrimitiveDifference".to_string(), set(&["propext"])),
        ("ZeroEquivalence".to_string(), set(&["propext", "Quot.sound"])),
    ])
}

fn declares() -> BTreeMap<String, bool> {
    BTreeMap::from([
        ("PrimitiveDifference".to_string(), true),
        ("ZeroEquivalence".to_string(), true),
        ("WitnessedDifference.AxiomReport".to_string(), false),
    ])
}

/// Recorded 2026-11-11, Lean (version 4.33.0, x86_64-unknown-linux-gnu), exit 0;
/// first_constants lists trimmed to one entry.
fn rows() -> Vec<Value> {
    vec![
        json!({"axioms": [{"axiom": "propext", "first_constants": [
            "OmegaCodex.PrimitiveDifference.reject_iff_identifies"]}],
            "constants": 55, "declared_axioms": [], "module": "PrimitiveDifference", "present": true,
            "theorems": 32}),
        json!({"axioms": [
            {"axiom": "Quot.sound", "first_constants": ["OmegaCodex.ZeroEquivalence.rich_not_exact_descends"]},
            {"axiom": "propext", "first_constants": ["OmegaCodex.ZeroEquivalence.rich_not_exact_descends"]}],
            "constants": 183, "declared_axioms": [], "module": "ZeroEquivalence", "present": true,
            "theorems": 114}),
        json!({"axioms": [], "constants": 0, "declared_axioms": [], "module": "WitnessedDifference.AxiomReport",
            "present": true, "theorems": 0}),
    ]
}

fn render(rows: &[Value], done: Option<usize>) -> String {
    let mut lines = vec!["info: unrelated line".to_string()];
    lines.extend(rows.iter().map(|r| format!("{}{}", m::MARKER, r)));
    if let Some(d) = done {
        lines.push(format!("{}{}", m::MARKER, json!({"done": d})));
    }
    lines.join("\n") + "\n"
}

/// The refusal codes of a decision on the recorded modules with the given stdout.
fn run_text(text: &str, rc: i32, declares: Option<&BTreeMap<String, bool>>) -> Vec<String> {
    m::codes(&m::decide(&modules(), &modules(), rc, text, &policies(), declares).refusals)
}

fn run_rows(rows: &[Value]) -> Vec<String> {
    run_text(&render(rows, Some(3)), 0, Some(&declares()))
}

fn edit(index: usize, changes: Value) -> Vec<Value> {
    let mut rows = rows();
    for (k, v) in changes.as_object().unwrap() {
        rows[index][k] = v.clone();
    }
    rows
}

fn with_axiom(index: usize, extra: Value) -> Value {
    let mut axioms = rows()[index]["axioms"].clone();
    axioms.as_array_mut().unwrap().push(extra);
    axioms
}

fn empty_dir(tag: &str) -> std::path::PathBuf {
    let dir = std::env::temp_dir().join(format!("omega-census-test-{}-{}", std::process::id(), tag));
    std::fs::create_dir_all(&dir).unwrap();
    dir
}

#[test]
fn recorded_run_passes() {
    let report = m::decide(&modules(), &modules(), 0, &render(&rows(), Some(3)), &policies(), Some(&declares()));
    assert!(report.refusals.is_empty(), "{:?}", report.refusals);
    assert_eq!(report.empty_by_source, Some(vec!["WitnessedDifference.AxiomReport".to_string()]));
    let got: Vec<&str> = report.modules.iter().map(|r| r.policy).collect();
    assert_eq!(got, [m::GATE_POLICY, m::GATE_POLICY, "ceiling"]);
}

#[test]
fn module_policy_is_per_module() {
    // Quot.sound is in the ceiling but outside PrimitiveDifference's own set.
    let rows = edit(0, json!({"axioms": with_axiom(0, json!({"axiom": "Quot.sound", "first_constants": []}))}));
    assert_eq!(run_rows(&rows), ["DISALLOWED_DEPENDENCY"]);
}

#[test]
fn classical_choice_never_allowed() {
    let p: m::Policies = BTreeMap::from([("X".to_string(), ["Classical.choice".to_string()].into())]);
    assert!(!m::allowed_for("X", &p).0.contains("Classical.choice"));
    let rows = edit(1, json!({"axioms": [{"axiom": "Classical.choice", "first_constants": []}]}));
    assert_eq!(run_rows(&rows), ["DISALLOWED_DEPENDENCY"]);
}

#[test]
fn zero_constants_refused_without_source_info() {
    assert_eq!(run_text(&render(&rows(), Some(3)), 0, None), ["MODULE_HAS_NO_CONSTANTS"]);
}

#[test]
fn malformed_axiom_rows_refused_not_raised() {
    for axioms in [json!([{"x": 1}]), json!([{"axiom": 3, "first_constants": []}]), json!(["propext"])] {
        assert_eq!(run_rows(&edit(0, json!({"axioms": axioms}))), ["MALFORMED_OUTPUT"], "{axioms}");
    }
    assert_eq!(run_rows(&edit(0, json!({"declared_axioms": [null]}))), ["MALFORMED_OUTPUT"]);
    assert_eq!(run_text(&format!("{}not json\n", m::MARKER), 0, Some(&declares())), ["MALFORMED_OUTPUT"]);
}

#[test]
fn build_refusal_is_the_one_main_reports() {
    let dir = empty_dir("build");
    let rows = m::build_refusals(&modules(), &dir);
    std::fs::remove_dir_all(&dir).unwrap();
    assert_eq!(m::codes(&rows), ["BUILD_MISSING"]);
    assert_eq!(rows.len(), 1);
    assert_eq!(rows[0].get("count"), Some(&checks_g07::pyjson::J::from(modules().len())));
}

/// Each injection must produce exactly its own refusal code.
#[test]
fn injections_exact() {
    let all = modules();
    let decide = |expected: &[String], requested: &[String], rc: i32, text: String| {
        m::codes(&m::decide(expected, requested, rc, &text, &policies(), Some(&declares())).refusals)
    };
    let full = || render(&rows(), Some(3));
    let fab = "OmegaCodex.ZeroEquivalence.fab";
    let dir = empty_dir("injection");
    let cases: Vec<(&str, &str, Vec<String>)> = vec![
        ("CENSUS_EXIT_NONZERO", "lean_exit_1", decide(&all, &all, 1, full())),
        ("MODULE_LIST_EMPTY", "no_modules", decide(&[], &[], 0, render(&[], Some(0)))),
        (
            "MODULE_LIST_SHORT",
            "one_module_dropped_from_request",
            decide(&all, &all[..2], 0, render(&rows()[..2], Some(2))),
        ),
        ("MODULE_NOT_REPORTED", "row_missing", decide(&all, &all, 0, render(&rows()[..2], Some(3)))),
        (
            "MODULE_HAS_NO_CONSTANTS",
            "declaring_module_empty",
            run_rows(&edit(0, json!({"constants": 0, "axioms": []}))),
        ),
        (
            "DECLARED_AXIOM",
            "axiom_declared",
            run_rows(&edit(
                1,
                json!({"declared_axioms": [fab], "axioms": with_axiom(1, json!({"axiom": fab, "first_constants": []}))}),
            )),
        ),
        (
            "DISALLOWED_DEPENDENCY",
            "sorryAx_dependency",
            run_rows(&edit(1, json!({"axioms": with_axiom(1, json!({"axiom": "sorryAx", "first_constants": ["x"]}))}))),
        ),
        ("MALFORMED_OUTPUT", "done_marker_missing", decide(&all, &all, 0, render(&rows(), None))),
        ("BUILD_MISSING", "empty_lake_dir", m::codes(&m::build_refusals(&all, &dir))),
    ];
    std::fs::remove_dir_all(&dir).unwrap();
    let covered: Vec<&str> = cases.iter().map(|c| c.0).collect();
    assert_eq!(covered, m::REFUSAL_CODES);
    for (code, name, got) in cases {
        assert_eq!(got, [code], "{name}");
    }
}

#[test]
fn lakefile_list_has_no_repeats() {
    let modules = m::lakefile_modules().unwrap();
    assert!(modules.len() > 200);
    let distinct: std::collections::BTreeSet<&String> = modules.iter().collect();
    assert_eq!(modules.len(), distinct.len());
    // Every listed root has a source file under its declared library srcDir.
    for module in &modules {
        let path = m::module_source(module, &repo_root()).expect("listed module has a source directory");
        assert!(path.is_file(), "{}", path.display());
    }
}

#[test]
fn lakefile_scanner_reads_names_and_roots() {
    let text = "name = \"pkg\"\n\n[[lean_lib]]\nname = \"A\" # trailing\nsrcDir = \"lean4\"\n\n[[lean_lib]]\n\
                name = \"B\"\nroots = [\n  \"B.One\", # first\n  \"B.Two\",\n]\n\n[other]\nname = \"C\"\n\n\
                [[lean_lib]]\nname = \"A\"\n";
    assert_eq!(m::modules_of_lakefile(text).unwrap(), ["A", "B.One", "B.Two"]);
    assert_eq!(m::source_of_lakefile(text, "A").unwrap(), std::path::PathBuf::from("lean4/A.lean"));
    assert_eq!(m::source_of_lakefile(text, "B.One").unwrap(), std::path::PathBuf::from("./B/One.lean"));
    assert!(m::source_of_lakefile(text, "C").is_none());
    let flat = "Aleph.«0.1.4.0.0.SeparationProgress»".to_owned();
    let dir = std::env::temp_dir().join(format!("aleph-census-object-{}", std::process::id()));
    let modules = [flat];
    std::fs::create_dir_all(dir.join("Aleph")).unwrap();
    let object = dir.join("Aleph/0.1.4.0.0.SeparationProgress.olean");
    std::fs::write(&object, []).unwrap();
    assert!(m::build_missing(&modules, &dir).is_empty());
    std::fs::remove_file(object).unwrap();
    assert_eq!(m::build_missing(&modules, &dir), modules);
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn rendered_program_names_every_module() {
    let src = m::render_lean(&modules());
    for module in modules() {
        assert!(src.contains(&format!("import {module}\n")));
        assert!(src.contains(&format!("`{module}")));
    }
    // SHA-256 of the program the Python script generated for the same three modules.
    assert_eq!(sha256_hex(src.as_bytes()), "7a415cb6cc782506d44a2fdc23919e311e20c649e8e0db521a3915147154d525");
}

#[test]
fn report_only_sources_detected() {
    assert!(!m::source_declares("WitnessedDifference.AxiomReport", &repo_root()));
    assert!(m::source_declares("PrimitiveDifference", &repo_root()));
    assert!(!m::source_declares("AutoPFiniteCore", &repo_root()));
    assert!(m::source_declares("AutoPFinite.Values", &repo_root()));
    assert!(m::text_declares("-- c\n  @[simp] private theorem t : True := trivial\n"));
    assert!(!m::text_declares("-- theorem in a comment\ndefinitely not\n#print axioms x\n"));
}

#[test]
fn gate_policies_load() {
    let p = m::gate_policies().unwrap();
    for (flat, original) in [
        ("Aleph.«0.0.2.0.0.PointedInitiality»", "WitnessedDifference.PointedInitiality"),
        ("Aleph.«0.0.2.0.1.OccurrenceSupport»", "WitnessedDifference.Beginning"),
        ("Aleph.«0.0.2.1.0.PrimitiveDifference»", "PrimitiveDifference"),
        ("Aleph.«0.0.2.1.1.ZeroEquivalence»", "ZeroEquivalence"),
        ("Aleph.«0.0.2.1.2.ApartnessSchemaPrices»", "WitnessedDifference.ApartnessSchemaPrices"),
        ("Aleph.«0.1.4.0.0.SeparationProgress»", "MinimalSeparation"),
    ] {
        assert_eq!(m::allowed_for(flat, &p), m::allowed_for(original, &p));
        assert_eq!(m::allowed_for(flat, &p).1, m::GATE_POLICY);
    }
    assert_eq!(p["PrimitiveDifference"], ["propext".to_string()].into());
    assert!(p.values().all(|set| set.iter().all(|a| a == "propext" || a == "Quot.sound")));
}

fn census_enabled() -> bool {
    if std::env::var("OMEGA_TEST_AXIOM_CENSUS").as_deref() == Ok("1") {
        return true;
    }
    eprintln!("skipped: set OMEGA_TEST_AXIOM_CENSUS=1 to run the Lean census (needs lake build)");
    false
}

#[test]
fn full_census_passes() {
    if !census_enabled() {
        return;
    }
    let modules = m::lakefile_modules().unwrap();
    assert!(m::build_missing(&modules, &m::default_lib_dir()).is_empty());
    let (rc, out, err, _) = m::run_census(&modules).unwrap();
    let declares: BTreeMap<String, bool> =
        modules.iter().map(|x| (x.clone(), m::source_declares(x, &repo_root()))).collect();
    let report = m::decide(&modules, &modules, rc, &out, &m::gate_policies().unwrap(), Some(&declares));
    assert!(report.refusals.is_empty(), "{:?}\n{}{}", report.refusals, out, err);
    assert_eq!(report.modules.len(), modules.len());
}

#[test]
fn short_live_list_refused() {
    if !census_enabled() {
        return;
    }
    let modules = m::lakefile_modules().unwrap();
    let (rc, out, _, _) = m::run_census(&modules[..3]).unwrap();
    let report = m::decide(&modules, &modules[..3], rc, &out, &m::gate_policies().unwrap(), None);
    assert!(m::codes(&report.refusals).contains(&"MODULE_LIST_SHORT".to_string()));
}
