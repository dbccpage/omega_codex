//! Tests for the F2 degree-tower repair cost, the witness trichotomy on gauge boards and the
//! per-operation checker (port of tests/test_f2_degree_tower.py). FINITE_COMPUTATION.
//!
//! Not ported: `test_source_text_has_no_floats` (a scan of the Python source for `float(`;
//! the Rust module has no floating-point type to scan for) and the float/bool entry cases.

use checks_g04::f2_degree_tower as dt;
use std::collections::BTreeMap;
use std::process::Command;
use std::time::Instant;

#[test]
fn every_case_ok_by_name() {
    // the Python test generated one test per case; here every case is asserted in one loop
    let rows = dt::run_cases();
    assert_eq!(rows.len(), 48);
    for r in &rows {
        assert!(r.ok, "{}: {:?}", r.case, r.detail);
    }
}

// -- direct assertions on the values the source states

#[test]
fn simplex_dimensions_and_packets() {
    for (k, dims) in [(1, (3, 3)), (2, (6, 4)), (3, (10, 5)), (4, (15, 6)), (62, (2016, 64))] {
        let (seg, pk) = dt::unit_packet(k).unwrap();
        assert_eq!((seg.previous.domain_dim, seg.residual_dim()), dims);
        assert_eq!((pk.before.phi, pk.before.gamma), (1, 1));
        assert_eq!(pk.after.class, dt::Class::Exact);
        assert_eq!(pk.repair_cost, pk.before.phi);
    }
}

#[test]
fn phi_is_a_true_minimum() {
    // k = 2: phi of every residual equals the least weight of a repair into the image.
    let seg = dt::simplex_boundary_segment(2).unwrap();
    let image: Vec<u64> = (0u64..(1 << seg.previous.domain_dim)).map(|x| seg.previous.apply_mask(x)).collect();
    for r in 0u64..(1 << seg.residual_dim()) {
        let best = image.iter().map(|v| dt::weight(r ^ v)).min().unwrap();
        assert_eq!(seg.diagnose(r).unwrap().phi, best);
    }
}

#[test]
fn weight_two_above_bound_is_refused_not_guessed() {
    // domain 21 > 20 and a weight-2 residual outside the image: no answer is given.
    let m = dt::BinaryMap::new(21, &vec![vec![0; 21]; 3], "map").unwrap();
    assert_eq!(dt::phi(&m, 0b011).unwrap_err().code(), Some("ExhaustiveSearchTooLarge"));
    assert_eq!(dt::phi(&m, 0b001), Ok(1));
    assert_eq!(dt::phi(&m, 0), Ok(0));
}

#[test]
fn classifier_never_misses_a_separator() {
    // Every cochain on the loop and the torus gets a verdict that replays.
    for (d0, d1, n) in [(dt::tri_d0(), dt::loop_d1(), 3), (dt::torus_d0(), dt::torus_d1(), 8)] {
        for m in 0u64..(1 << n) {
            let a = dt::from_mask(m, n);
            let v = dt::classify(&d0, &d1, &a).unwrap();
            dt::verify_verdict(&d0, &d1, &a, &v).unwrap();
        }
    }
}

#[test]
fn torus_counts() {
    let mut counts: BTreeMap<String, usize> = BTreeMap::new();
    for m in 0u64..(1 << 8) {
        let v = dt::classify(&dt::torus_d0(), &dt::torus_d1(), &dt::from_mask(m, 8)).unwrap();
        *counts.entry(v.name().to_string()).or_insert(0) += 1;
    }
    // 2^8 cochains: |ker d1| = 2^5 (rank d1 = 3), |im d0| = 2^3 (rank d0 = 3).
    let want: BTreeMap<String, usize> =
        [("GAUGE_EXACT", 8), ("GLOBAL_H1_OBSTRUCTION", 24), ("LOCAL_CURVATURE", 224)].into_iter().map(|(k, v)| (k.to_string(), v)).collect();
    assert_eq!(counts, want);
}

#[test]
fn refusal_codes_are_exact() {
    let rows = dt::run_cases();
    let refusals: Vec<_> = rows.iter().filter(|r| !r.expect_accept).collect();
    assert_eq!(refusals.len(), 36);
    for r in refusals {
        assert!(r.ok, "{}: {:?}", r.case, r.detail);
        let code = r.code.as_deref().unwrap();
        assert!(r.detail.as_str().unwrap().starts_with(&format!("refused: {code}")), "{}", r.case);
    }
}

#[test]
fn a_forged_verdict_is_refused_with_its_code() {
    // mutation of an honest verdict: change the gauge by a vector outside ker D0
    let (d0, d1) = (dt::tri_d0(), dt::tri_d1());
    let honest = dt::classify(&d0, &d1, &[1, 0, 1]).unwrap();
    dt::verify_verdict(&d0, &d1, &[1, 0, 1], &honest).unwrap();
    let dt::Verdict::GaugeExact { lambda } = &honest else { panic!("expected a gauge") };
    let mut forged = lambda.clone();
    forged[0] ^= 1;
    assert_eq!(dt::verify_verdict(&d0, &d1, &[1, 0, 1], &dt::Verdict::GaugeExact { lambda: forged }).unwrap_err().code(), Some("ForgedGauge"));
    assert_eq!(dt::verify_verdict(&d0, &d1, &[1, 0, 1], &dt::Verdict::Unknown("X".into())).unwrap_err().code(), Some("UnknownVerdict"));
}

// -- binary as a whole

#[test]
fn binary_exit_and_summary() {
    let t = Instant::now();
    let out = Command::new(env!("CARGO_BIN_EXE_check_f2_degree_tower")).output().unwrap();
    let text = String::from_utf8_lossy(&out.stdout);
    assert_eq!(out.status.code(), Some(0), "{text}");
    assert!(text.contains("48/48 cases ok (12 valid accepted, 36 adversarial refused)"), "{text}");
    assert!(t.elapsed().as_secs() < 30);
}

#[test]
fn binary_json() {
    let out = Command::new(env!("CARGO_BIN_EXE_check_f2_degree_tower")).arg("--json").output().unwrap();
    assert_eq!(out.status.code(), Some(0));
    let rep = checks_g04::pyjson::parse(&String::from_utf8_lossy(&out.stdout)).unwrap();
    assert_eq!(rep.at("ok").as_bool(), Some(true));
    assert_eq!(rep.at("cases").arr().len(), 48);
}
