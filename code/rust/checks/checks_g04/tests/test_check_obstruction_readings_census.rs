//! Tests for the obstruction readings census (port of
//! tests/test_check_obstruction_readings_census.py). FINITE_COMPUTATION at at most 3 terms.

use checks_g04::obstruction_readings as oc;
use checks_g04::pyjson::J;
use std::process::Command;
use std::sync::OnceLock;

fn result() -> &'static oc::CheckResult {
    static R: OnceLock<oc::CheckResult> = OnceLock::new();
    R.get_or_init(|| oc::run_checks(&oc::expected()))
}

#[test]
fn controls() {
    assert_eq!(result().collected.controls.len(), 6);
    for (name, value) in &result().collected.controls {
        assert!(value, "{name}");
    }
}

#[test]
fn negative_cases_refused() {
    let names: Vec<&str> = result().collected.negative.iter().map(|(k, _)| *k).collect();
    assert_eq!(names, ["wrong_reading_disagrees", "corrupted_depth_refused", "census_refuses_wrong_reading"]);
    for (name, value) in &result().collected.negative {
        assert!(value, "{name}");
    }
}

#[test]
fn wrong_reading_in_census() {
    let mut cost = 0;
    assert!(oc::readings_census(2, oc::m3_wrong, &mut cost).disagree_loopfree > 0);
    assert_eq!(oc::readings_census(2, oc::m2, &mut cost).disagree_loopfree, 0);
}

#[test]
fn loopy_witness_by_hand() {
    let loopy = oc::make(3, &[(0, 0)], Some((0, 1)));
    assert!(!oc::m1(&loopy, oc::Change::Identify(1, 2)));
    assert!(oc::m2(&loopy, oc::Change::Identify(1, 2)));
}

#[test]
fn counts_equal_expected() {
    for (key, value) in &oc::expected() {
        assert_eq!(result().collected.counts.get(key), Some(value), "{key}");
    }
    assert!(result().ok, "{:?}", result().mismatches);
}

#[test]
fn legacy_numbers() {
    let c = |k: &str| result().collected.counts[k].as_i64().unwrap();
    assert_eq!((c("replace_total"), c("perform_total")), (201, 1188));
    assert_eq!((c("written_named"), c("classes_named")), (137, 109));
    assert_eq!((c("written_nameless"), c("classes_nameless")), (69, 20));
    assert_eq!((c("term_exits"), c("round_unexpanded")), (874, 400));
    assert_eq!(c("m1m2_disagree_loopfree"), 0);
    assert!(c("m1m2_disagree_loopy") > 0);
}

#[test]
fn end_to_end_main() {
    let out = Command::new(env!("CARGO_BIN_EXE_check_obstruction_readings_census")).output().unwrap();
    let text = String::from_utf8_lossy(&out.stdout);
    assert_eq!(out.status.code(), Some(0));
    assert!(text.contains("PASS"));
    assert!(text.contains("FINITE_COMPUTATION"));
}

#[test]
fn mutation_names_the_count() {
    for key in ["replace_total", "written_named", "m1m2_disagree_loopfree"] {
        let mut mutated = oc::expected();
        let old = mutated[key].as_i64().unwrap();
        mutated.insert(key.to_string(), J::Int(old + 1));
        let res = oc::run_checks(&mutated);
        assert!(!res.ok);
        assert!(res.mismatched_counts().iter().any(|k| k == key), "{key}");
    }
}

#[test]
fn canonical_form_is_a_class_invariant() {
    // every renumbering of a state has the same canonical form, and orbit x stabilizer = n!
    let s = oc::make(3, &[(0, 1), (1, 2), (2, 2)], Some((0, 2)));
    let t = oc::make(3, &[(2, 0), (0, 1), (1, 1)], Some((2, 1)));
    assert_eq!(oc::canon(&s), oc::canon(&t));
    let (orbit, stab) = oc::orbit_and_stabilizer(&s);
    assert_eq!(orbit * stab, 6);
}
