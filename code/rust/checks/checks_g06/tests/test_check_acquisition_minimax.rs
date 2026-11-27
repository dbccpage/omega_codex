//! Tests for the check_acquisition_minimax binary's logic. FINITE_COMPUTATION, CW@15df75f.

use checks_g06::acquisition_minimax as m;
use checks_g06::jobj;
use checks_g06::pyjson::J;
use std::sync::OnceLock;

fn computed() -> &'static J {
    static C: OnceLock<J> = OnceLock::new();
    C.get_or_init(|| m::compute().expect("compute"))
}

fn result() -> &'static J {
    static R: OnceLock<J> = OnceLock::new();
    R.get_or_init(|| m::run_checks_with(&m::expected(), Some(computed()), m::compute))
}

fn strs(v: &[&str]) -> Vec<String> {
    v.iter().map(|s| s.to_string()).collect()
}

fn constant_only(f: &J) -> J {
    let mut f = f.clone();
    f.set("tests", jobj! { "constant" => constant() });
    f
}

fn constant() -> J {
    jobj! { "cost" => 1, "outcomes" => jobj! { "m1" => "0", "m2" => "0", "m3" => "0" } }
}

fn with_constant(f: &J) -> J {
    let mut tests = f["tests"].clone();
    tests.set("constant", constant());
    let mut f = f.clone();
    f.set("tests", tests);
    f
}

#[test]
fn pass() {
    assert_eq!(result()["ok"], J::Bool(true), "{:?}", result()["mismatches"]);
}

#[test]
fn fixture_values() {
    let f = m::institution();
    assert_eq!(m::solve(&f, "action").unwrap().0, Some(1));
    assert_eq!(m::solve(&f, "identity").unwrap().0, Some(11));
    assert_eq!(m::fixed_cost(&f, "action").unwrap(), Some(1));
    assert_eq!(m::fixed_cost(&f, "identity").unwrap(), Some(11));
    assert_eq!(m::brute_force(&f, "identity").unwrap().0, Some(11));
    assert_eq!(m::conflicts(&f).unwrap(), vec![strs(&["m1", "m2", "m3"])]);
    let g = m::four_models();
    assert_eq!((m::solve(&g, "action").unwrap().0, m::fixed_cost(&g, "action").unwrap()), (Some(2), Some(3)));
}

#[test]
fn no_solution_is_explicit() {
    let f = constant_only(&m::institution());
    assert_eq!(m::solve(&f, "action").unwrap(), (None, None));
    assert_eq!(m::fixed_cost(&f, "action").unwrap(), None);
    assert_eq!(m::impossible_class(&f, "action").unwrap(), Some(strs(&["m1", "m2", "m3"])));
    assert!(m::check_certificate(&f, Some(&strs(&["m1", "m2", "m3"])), "action").unwrap());
}

#[test]
fn counts() {
    let r = &result()["results"];
    assert_eq!(r["policy_census"], jobj! { "cases" => 585, "disagreements" => 0 });
    assert_eq!(r["two_model"], jobj! { "cases" => 144, "disagreements" => 0 });
    assert_eq!(r["census"]["brute_disagreements"], J::Int(0));
    assert_eq!(r["census_four"]["certificate_disagreements"], J::Int(0));
    assert!(r["census_four"]["adaptive_strictly_cheaper"].as_i128().unwrap() > 0);
}

#[test]
fn refusal_codes() {
    let rows = result()["results"]["refusals"].as_arr().unwrap();
    assert_eq!(rows.len(), 17);
    for row in rows {
        assert_eq!(row["raised"], row["expected"], "{:?}", row["name"]);
    }
    let mut f = m::institution();
    let mut tests = f["tests"].clone();
    let mut t2 = tests["t2"].clone();
    t2.set("cost", J::Int(0));
    tests.set("t2", t2);
    f.set("tests", tests);
    assert_eq!(m::solve(&f, "action").unwrap_err().code, "R_COST_NOT_POSITIVE");
    assert_eq!(m::solve(&m::institution(), "neither").unwrap_err().code, "R_TARGET");
}

#[test]
fn uninformative_test_in_tree_refused() {
    let rows = result()["results"]["refusals"].as_arr().unwrap();
    assert!(rows.iter().any(|r| r["name"] == J::s("tree_uninformative_test")));
    let f = with_constant(&m::institution());
    let (vi, ti) = m::solve(&m::institution(), "identity").unwrap();
    let tree = m::Tree::Node { test: "constant".into(), children: vec![("0".into(), ti.unwrap())] };
    let err = m::replay(&f, &tree, vi.unwrap() + 1, "identity").unwrap_err();
    assert_eq!(err.code, "R_TREE_BRANCHES");
}

#[test]
fn solver_trees_replay() {
    for target in ["action", "identity"] {
        let f = m::institution();
        let (v, t) = m::solve(&f, target).unwrap();
        assert!(m::replay(&f, &t.unwrap(), v.unwrap(), target).unwrap());
    }
}

#[test]
fn refusal_in_compute_is_fail_json() {
    let r = m::run_checks_with(&m::expected(), None, || Err(m::Refusal::new("R_TREE_COST", "injected")));
    assert_eq!(r["ok"], J::Bool(false));
    assert_eq!(r["mismatches"][0], jobj! { "count" => "compute", "got" => "R_TREE_COST", "expected" => J::Null });
}

#[test]
fn mutated_expectation_fails() {
    for (key, sub) in [("institution", "identity"), ("four_models", "fixed"), ("policy_census", "cases")] {
        let mut mutated = m::expected();
        let mut inner = mutated[key].clone();
        let bumped = inner[sub].as_i128().unwrap() + 1;
        inner.set(sub, J::Int(bumped));
        mutated.set(key, inner);
        let r = m::run_checks_with(&mutated, Some(computed()), m::compute);
        assert_eq!(r["ok"], J::Bool(false));
        let want = J::s(format!("{key}.{sub}"));
        assert!(r["mismatches"].as_arr().unwrap().iter().any(|x| x["count"] == want));
    }
}

#[test]
fn main_prints_pass() {
    let mut buf = Vec::new();
    let code = m::main_with(&mut buf);
    assert_eq!(code, 0);
    assert!(String::from_utf8(buf).unwrap().contains("PASS"));
}
