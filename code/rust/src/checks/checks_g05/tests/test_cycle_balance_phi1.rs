//! Tests for `check_cycle_balance_phi1` (integer cycle balance by Smith normal form, and
//! Phi1 by active-set enumeration with a zero-gap dual). FINITE_COMPUTATION.
//!
//! Ported from tests/test_cycle_balance_phi1.py. Dropped: `test_source_text_has_no_floats`
//! (it searched the Python source for "float("; the Rust types admit no float) and the four
//! float-injection controls. The case counts are therefore 31 = 15 + 16, not 35 = 15 + 20.

use checks_g05::cycle_balance_phi1 as cb;
use std::process::Command;
use std::time::Instant;

const BIN: &str = env!("CARGO_BIN_EXE_check_cycle_balance_phi1");

#[test]
fn every_case_ok() {
    let res = cb::run_cases();
    assert_eq!(res.len(), 31);
    assert_eq!(res.iter().filter(|r| r.expect == "accept").count(), 15);
    for r in &res {
        assert!(r.ok, "{}: {}", r.case, r.detail);
    }
    let names: Vec<&str> = res.iter().map(|r| r.case.as_str()).collect();
    for want in [
        "fixture:rp2_torsion",
        "fixture:phi1_degenerate_uncertified",
        "fixture:retract_06_k4_rank3_poisoned",
        "refusal:forged_cocycle_row",
        "refusal:active_set_default_cap_exceeded",
        "refusal:snf_broken_chain",
    ] {
        assert!(names.contains(&want), "{want}");
    }
}

#[test]
fn k0_values() {
    let r = cb::cycle_balance(&cb::k0_d1(), &cb::k0_d2(), &cb::k0_z()).unwrap();
    assert_eq!((r.verdict(), r.kind(), r.modulus()), ("OBSTRUCTED", Some("free"), Some(&cb::z(0))));
    cb::verify_cocycle_witness(&cb::k0_d2(), &cb::k0_z(), r.row().unwrap(), &cb::z(0)).unwrap();
    let b = cb::cycle_balance(&cb::k0_d1(), &cb::k0_d2_with_f1(), &cb::k0_z()).unwrap();
    assert_eq!(b.preimage(), Some(&cb::ivec(&[0, 1])));
}

#[test]
fn phi1_values() {
    for g in cb::graphs() {
        let (d0, w) = cb::graph_rows(g.vertices, &g.edges);
        let r = cb::phi1(&d0, &w).unwrap();
        assert_eq!(r.status, "CERTIFIED", "{}", g.id);
        assert_eq!(r.value, cb::q(if g.consistent { 0 } else { 1 }), "{}", g.id);
    }
}

#[test]
fn phi1_uncertified_is_not_optimum() {
    // A value whose dual is refused is never returned as CERTIFIED.
    let g = &cb::graphs()[2];
    let (d0, w) = cb::graph_rows(g.vertices, &g.edges);
    let r = cb::phi1_with(&d0, &w, cb::PHI1_CAP, &|_, _, _, _| cb::refuse("no dual")).unwrap();
    assert_eq!(r.status, "UNCERTIFIED");
    assert!(r.y.is_none());
}

#[test]
fn rational_data() {
    let r = cb::phi1(&cb::qmat(&[[1], [1]]), &[cb::qf(1, 2), cb::qf(3, 2)]).unwrap();
    assert_eq!(r.value, cb::q(1));
    assert_eq!(r.status, "CERTIFIED");
}

#[test]
fn rp2_complex_shape_and_minor_cross_check() {
    let (d1, d2, edges) = cb::build_rp2_complex();
    assert_eq!((d1.len(), edges.len(), d2[0].len()), (6, 15, 10));
    let mut want = cb::ivec(&[1; 9]);
    want.push(cb::z(2));
    assert_eq!(cb::minor_cross_check(&d2).unwrap(), want);
    assert_eq!(cb::det_exact(&cb::imat(&[[2, 1], [7, 5]])), cb::z(3));
    assert_eq!(cb::det_exact(&cb::imat(&[[0, 1], [1, 0]])), cb::z(-1));
}

#[test]
fn script_exit_and_summary() {
    let t = Instant::now();
    let p = Command::new(BIN).output().unwrap();
    let out = String::from_utf8(p.stdout).unwrap();
    assert_eq!(p.status.code(), Some(0), "{out}");
    assert!(out.contains("31/31 cases ok (15 valid accepted, 16 adversarial refused)"), "{out}");
    assert!(t.elapsed().as_secs() < 20);
}

#[test]
fn script_json() {
    let p = Command::new(BIN).arg("--json").output().unwrap();
    assert_eq!(p.status.code(), Some(0));
    let rep: serde_json::Value = serde_json::from_slice(&p.stdout).unwrap();
    assert_eq!(rep["ok"], serde_json::Value::Bool(true));
    assert_eq!(rep["label"], "FINITE_COMPUTATION");
    assert_eq!(rep["cases"].as_array().unwrap().len(), 31);
}

#[test]
fn script_rejects_unknown_flag() {
    let p = Command::new(BIN).arg("--nope").output().unwrap();
    assert_eq!(p.status.code(), Some(2));
}
