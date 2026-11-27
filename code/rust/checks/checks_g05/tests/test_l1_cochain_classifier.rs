#![cfg(feature = "grp_c")]
//! Tests for `check_l1_cochain_classifier` (exact rational cochain classifier and
//! weighted-L1 certificate checker). FINITE_COMPUTATION; rational data only.
//!
//! Ported from tests/test_l1_cochain_classifier.py. Dropped as Python-specific:
//! `test_float_refused_everywhere` (float and bool injection) and
//! `test_string_entry_refused` (a string entry); the Rust entries are `BigRational` by type.

use checks_g05::cycle_balance_phi1::{q, qf, qmat, qvec, QMat, Q};
use checks_g05::l1_cochain_classifier as m;
use num_traits::{One, Signed, Zero};
use omega_codex_kernels::wdp::cochains::FiniteComplex;
use omega_codex_kernels::wdp::obstruction::exact_quotient_l1;
use std::process::Command;

const BIN: &str = env!("CARGO_BIN_EXE_check_l1_cochain_classifier");

fn z3() -> Vec<Q> {
    qvec(&[0, 0, 0])
}

fn cert_tri(w: Vec<Q>, h: Vec<Q>, x: Vec<Q>, z: Vec<Q>) -> Result<m::CertificateReport, m::Refused> {
    m::verify_l1_certificate(&m::tri_d0(), &w, &h, &x, &z)
}

fn code<T: std::fmt::Debug>(r: Result<T, m::Refused>) -> &'static str {
    r.expect_err("accepted").code
}

// ---------------------------------------------------------------- fixtures

#[test]
fn unfilled_triangle_closed_nonexact() {
    let r = m::classify_cochain(&m::tri_d0(), &m::tri_h(), Some(&m::tri_d1_unfilled())).unwrap();
    assert_eq!(r.label, "CLOSED_NONEXACT");
}

#[test]
fn filled_triangle_closure_failure() {
    let r = m::classify_cochain(&m::tri_d0(), &m::tri_h(), Some(&m::tri_d1_filled())).unwrap();
    assert_eq!(r.label, "CLOSURE_FAILURE");
    assert_eq!(r.d1h, Some(vec![q(1)]));
}

#[test]
fn missing_d1_no_h1_claim() {
    let r = m::classify_cochain(&m::tri_d0(), &m::tri_h(), None).unwrap();
    assert_eq!(r.label, "NONEXACT_NO_H1_CLAIM");
}

#[test]
fn exact_cochain_potential() {
    let r = m::classify_cochain(&m::tri_d0(), &qvec(&[1, 2, 3]), Some(&m::tri_d1_filled())).unwrap();
    assert_eq!(r.label, "EXACT");
    assert_eq!(m::apply(&m::tri_d0(), &r.potential.unwrap()), qvec(&[1, 2, 3]));
}

#[test]
fn rational_not_integral() {
    let r = m::classify_cochain(&qmat(&[[2]]), &qvec(&[1]), None).unwrap();
    assert_eq!(r.label, "EXACT");
    let p = r.potential.unwrap();
    assert_eq!(p, vec![qf(1, 2)]);
    assert!(p.iter().all(|x| !x.denom().is_one()));
}

#[test]
fn triangle_certificate() {
    let r = cert_tri(m::tri_w(), m::tri_h(), z3(), m::tri_z()).unwrap();
    assert_eq!((r.status, r.lower_bound, r.primal_value), ("OPTIMALITY_VERIFIED", q(1), q(1)));
}

#[test]
fn square_certificate() {
    let r = m::verify_l1_certificate(&m::sq_d0(), &m::sq_w(), &m::sq_h(), &m::sq_x(), &m::sq_z()).unwrap();
    assert_eq!((r.status, r.lower_bound.clone(), r.primal_value.clone()), ("OPTIMALITY_VERIFIED", q(3), q(3)));
    assert!(r.nonrepairable);
}

#[test]
fn fractional_weights() {
    let r = cert_tri(vec![qf(1, 3); 3], m::tri_h(), z3(), vec![qf(1, 3), qf(1, 3), qf(-1, 3)]).unwrap();
    assert_eq!((r.status, r.lower_bound), ("OPTIMALITY_VERIFIED", qf(1, 3)));
}

#[test]
fn zero_optimum() {
    let r = cert_tri(m::tri_w(), qvec(&[1, 1, 2]), qvec(&[0, 1, 2]), z3()).unwrap();
    assert_eq!((r.status, r.primal_value.clone()), ("OPTIMALITY_VERIFIED", q(0)));
    assert!(!r.nonrepairable);
}

#[test]
fn row_swap() {
    let r = m::classify_cochain(&qmat(&[[0, 2], [1, 1]]), &qvec(&[1, 1]), None).unwrap();
    assert_eq!(r.potential, Some(vec![qf(1, 2), qf(1, 2)]));
}

#[test]
fn independent_search_triangle() {
    assert_eq!(m::brute_min(&m::tri_d0(), &m::tri_w(), &m::tri_h(), &q(3), &qf(1, 2)), q(1));
}

#[test]
fn independent_search_square() {
    assert_eq!(m::brute_min(&m::sq_d0(), &m::sq_w(), &m::sq_h(), &q(4), &q(1)), q(3));
}

#[test]
fn directed_triangle_cut_and_nearest_coboundary() {
    // Edge order is a→b, b→c, c→a. The last edge reverses tri_d0's orientation.
    let d0 = qmat(&[[-1, 1, 0], [0, -1, 1], [1, 0, -1]]);
    let weights = qvec(&[1, 2, 2]);
    let claims = qvec(&[1, 1, 1]);
    let dual = qvec(&[1, 1, 1]);
    let nearest = qvec(&[0, -2, -1]);
    let cut = qvec(&[0, 1, 2]);
    assert_eq!(m::apply(&d0, &nearest), qvec(&[-2, 1, 1]));
    let cut_claims = m::apply(&d0, &cut);
    assert_eq!(cut_claims, qvec(&[1, 1, -2]));
    assert_eq!(claims.iter().cloned().sum::<Q>(), q(3));
    assert_eq!(cut_claims.iter().cloned().sum::<Q>(), q(0));

    let optimum = m::verify_l1_certificate(&d0, &weights, &claims, &nearest, &dual).unwrap();
    assert_eq!(optimum.status, "OPTIMALITY_VERIFIED");
    assert_eq!((optimum.lower_bound, optimum.primal_value), (q(3), q(3)));
    let expensive = m::verify_l1_certificate(&d0, &weights, &claims, &cut, &dual).unwrap();
    assert_eq!((expensive.lower_bound, expensive.primal_value), (q(3), q(6)));
    let repaired = m::verify_l1_certificate(&d0, &weights, &cut_claims, &cut, &z3()).unwrap();
    assert_eq!(repaired.status, "OPTIMALITY_VERIFIED");
    assert_eq!((repaired.lower_bound, repaired.primal_value), (q(0), q(0)));
}

// ---------------------------------------------------------------- larger fixtures

/// Exact rank by elimination (independent of the module's solver).
fn rank(rows: &QMat) -> usize {
    let mut mm = rows.clone();
    let mut rank = 0;
    let ncols = mm.first().map_or(0, |r| r.len());
    for c in 0..ncols {
        let p = match (rank..mm.len()).find(|&i| !mm[i][c].is_zero()) {
            Some(p) => p,
            None => continue,
        };
        mm.swap(rank, p);
        let prow = mm[rank].clone();
        for i in rank + 1..mm.len() {
            if !mm[i][c].is_zero() {
                let f = &mm[i][c] / &prow[c];
                for (a, b) in mm[i].iter_mut().zip(&prow) {
                    *a = &*a - &f * b;
                }
            }
        }
        rank += 1;
    }
    rank
}

fn distinct_sorted(w: &[Q]) -> Vec<Q> {
    let mut v = w.to_vec();
    v.sort();
    v.dedup();
    v
}

#[test]
fn k9_shape_and_cycle_rank() {
    let (d0, w, h) = m::k9_instance();
    assert_eq!((d0.len(), d0[0].len(), w.len(), h.len()), (36, 9, 36, 36));
    assert_eq!(d0.len() - rank(&d0), 28);
    assert_eq!(distinct_sorted(&w), vec![qf(1, 3), qf(1, 2), q(1)]);
}

#[test]
fn torus_shape_and_cycle_rank() {
    let (d0, w, h) = m::torus6_instance();
    assert_eq!((d0.len(), d0[0].len(), w.len(), h.len()), (72, 36, 72, 72));
    assert_eq!(d0.len() - rank(&d0), 37);
    assert_eq!(distinct_sorted(&w), vec![qf(1, 4), qf(1, 2)]);
    // every vertex has two outgoing and two incoming edges
    for v in 0..36 {
        let out = d0.iter().filter(|row| row[v] == q(-1)).count();
        let inc = d0.iter().filter(|row| row[v] == q(1)).count();
        assert_eq!((out, inc), (2, 2));
    }
}

#[test]
fn k9_certificate() {
    let (d0, w, h) = m::k9_instance();
    let r = m::verify_l1_certificate(&d0, &w, &h, &m::k9_x(), &m::k9_z()).unwrap();
    assert_eq!((r.status, r.lower_bound, r.primal_value), ("OPTIMALITY_VERIFIED", qf(61, 12), qf(61, 12)));
    // the zero potential is optimal here: the optimum is the weighted L1 norm of h
    let norm = w.iter().zip(&h).fold(q(0), |s, (a, b)| s + a * b.abs());
    assert_eq!(norm, qf(61, 12));
}

#[test]
fn torus_certificate() {
    let (d0, w, h) = m::torus6_instance();
    let r = m::verify_l1_certificate(&d0, &w, &h, &m::torus6_x(), &m::torus6_z()).unwrap();
    assert!(r.nonrepairable);
    assert_eq!((r.status, r.lower_bound, r.primal_value), ("OPTIMALITY_VERIFIED", qf(29, 20), qf(29, 20)));
}

#[test]
fn torus_zero_potential_is_not_optimal() {
    let (d0, w, h) = m::torus6_instance();
    let r = m::verify_l1_certificate(&d0, &w, &h, &qvec(&[0; 36]), &m::torus6_z()).unwrap();
    assert_eq!((r.status, r.lower_bound, r.primal_value), ("NONREPAIRABLE", qf(29, 20), qf(8, 5)));
}

#[test]
fn no_2cells_classification() {
    for (d0, _, h) in [m::k9_instance(), m::torus6_instance()] {
        assert_eq!(m::classify_cochain(&d0, &h, Some(&Vec::new())).unwrap().label, "CLOSED_NONEXACT");
        assert_eq!(m::classify_cochain(&d0, &h, None).unwrap().label, "NONEXACT_NO_H1_CLAIM");
    }
}

#[test]
fn k9_dual_moved_inside_box_is_refused() {
    let (d0, w, h) = m::k9_instance();
    let mut z = m::k9_z();
    assert_eq!((z[2].clone(), w[2].clone()), (qf(1, 6), qf(1, 3)));
    z[2] = qf(1, 3);
    assert_eq!(code(m::verify_l1_certificate(&d0, &w, &h, &m::k9_x(), &z)), "NOT_ANNIHILATOR");
}

#[test]
fn torus_doubled_dual_is_refused_by_the_box_only() {
    let (d0, w, h) = m::torus6_instance();
    let z: Vec<Q> = m::torus6_z().iter().map(|a| a * q(2)).collect();
    assert!(m::apply_t(&d0, &z, 36).iter().all(|a| a.is_zero()));
    assert_eq!(code(m::verify_l1_certificate(&d0, &w, &h, &m::torus6_x(), &z)), "DUAL_OUT_OF_BOX");
}

#[test]
fn k9_untied_weights_break_the_certificate() {
    let (d0, _, h) = m::k9_instance();
    let r = m::verify_l1_certificate(&d0, &vec![qf(1, 3); 36], &h, &m::k9_x(), &m::k9_z());
    assert_eq!(code(r), "DUAL_OUT_OF_BOX");
}

/// Moving any one dual entry by 1/12 either leaves the box or breaks D0^T z = 0.
#[test]
fn every_single_entry_move_of_the_k9_dual_is_refused() {
    let (d0, w, h) = m::k9_instance();
    for e in 0..36 {
        for step in [qf(1, 12), qf(-1, 12)] {
            let mut z = m::k9_z();
            z[e] += step;
            let c = code(m::verify_l1_certificate(&d0, &w, &h, &m::k9_x(), &z));
            assert!(c == "NOT_ANNIHILATOR" || c == "DUAL_OUT_OF_BOX", "edge {e}: {c}");
        }
    }
}

/// Cross-check against the solver that produced the certificate literals (now the ported
/// kernel `omega_codex_kernels::wdp`). It is independent of the checker in the module,
/// not of the literals; the check that does not depend on any solver is weak duality in
/// `verify_l1_certificate`.
#[test]
fn optima_against_the_repository_exact_solver() {
    for ((d0, w, h), optimum) in [(m::k9_instance(), qf(61, 12)), (m::torus6_instance(), qf(29, 20))] {
        let pos = |row: &Vec<Q>, v: Q| row.iter().position(|a| *a == v).unwrap() as i64;
        let edges: Vec<(i64, i64)> = d0.iter().map(|row| (pos(row, q(-1)), pos(row, q(1)))).collect();
        let complex = FiniteComplex::new((0..d0[0].len() as i64).collect(), edges);
        let res = exact_quotient_l1(&complex, &h, Some(&w)).expect("the kernel solver accepts the instance");
        assert_eq!(res.value, optimum);
    }
}

// ---------------------------------------------------------------- controls

#[test]
fn wrong_annihilator() {
    assert_eq!(code(cert_tri(m::tri_w(), m::tri_h(), z3(), qvec(&[1, 0, 0]))), "NOT_ANNIHILATOR");
}

#[test]
fn dual_outside_box() {
    assert_eq!(code(cert_tri(m::tri_w(), m::tri_h(), z3(), qvec(&[2, 2, -2]))), "DUAL_OUT_OF_BOX");
}

#[test]
fn nonmatching_primal_gives_nonrepairable_not_optimal() {
    let r = cert_tri(m::tri_w(), m::tri_h(), qvec(&[1, 0, 0]), m::tri_z()).unwrap();
    assert_eq!(r.status, "NONREPAIRABLE");
    assert_eq!((r.lower_bound, r.primal_value), (q(1), q(3)));
}

#[test]
fn zero_bound_not_nonrepairable() {
    let r = cert_tri(m::tri_w(), m::tri_h(), z3(), z3()).unwrap();
    assert_eq!(r.status, "LOWER_BOUND_ONLY");
    assert!(!r.nonrepairable);
}

#[test]
fn negative_bound_not_nonrepairable() {
    let r = cert_tri(m::tri_w(), m::tri_h(), z3(), qvec(&[-1, -1, 1])).unwrap();
    assert!(!r.nonrepairable);
    assert_eq!((r.status, r.lower_bound), ("LOWER_BOUND_ONLY", q(-1)));
}

#[test]
fn zero_weight_with_zero_dual() {
    assert_eq!(code(cert_tri(qvec(&[1, 0, 1]), m::tri_h(), z3(), z3())), "BAD_WEIGHT");
}

#[test]
fn shape_refusals() {
    assert_eq!(code(cert_tri(m::tri_w(), m::tri_h(), z3(), qvec(&[1, 1]))), "SHAPE");
    let ragged = vec![qvec(&[1, 0]), qvec(&[1])];
    assert_eq!(code(m::classify_cochain(&ragged, &qvec(&[1, 1]), None)), "SHAPE");
    assert_eq!(code(m::classify_cochain(&m::tri_d0(), &qvec(&[1, 0]), None)), "SHAPE");
}

#[test]
fn zero_weight() {
    assert_eq!(code(cert_tri(qvec(&[1, 0, 1]), m::tri_h(), z3(), m::tri_z())), "BAD_WEIGHT");
}

#[test]
fn negative_weight() {
    assert_eq!(code(cert_tri(qvec(&[1, -1, 1]), m::tri_h(), z3(), m::tri_z())), "BAD_WEIGHT");
}

#[test]
fn d1_not_a_complex() {
    let r = m::classify_cochain(&m::tri_d0(), &m::tri_h(), Some(&qmat(&[[1, 0, 0]])));
    assert_eq!(code(r), "NOT_A_COMPLEX");
}

#[test]
fn forged_potential() {
    assert_eq!(code(m::check_potential(&m::tri_d0(), &qvec(&[1, 2, 3]), &qvec(&[0, 1, 2]))), "FORGED_POTENTIAL");
    m::check_potential(&m::tri_d0(), &qvec(&[1, 2, 3]), &qvec(&[0, 1, 3])).unwrap();
}

// ---------------------------------------------------------------- the check as a whole

#[test]
fn every_case_ok() {
    let res = m::run_all();
    assert!(res.len() >= 20);
    let bad: Vec<_> = res.iter().filter(|r| !r.ok).collect();
    assert!(bad.is_empty(), "{bad:?}");
}

#[test]
fn subprocess_exit_and_summary() {
    let p = Command::new(BIN).output().unwrap();
    let out = String::from_utf8(p.stdout).unwrap();
    assert_eq!(p.status.code(), Some(0), "{out}");
    assert!(out.contains("SUMMARY: 17/17 valid controls accepted, 15/15 adversarial controls"), "{out}");
    assert!(out.trim().ends_with("PASS"));
}

#[test]
fn subprocess_json() {
    let p = Command::new(BIN).arg("--json").output().unwrap();
    assert_eq!(p.status.code(), Some(0));
    let rep: serde_json::Value = serde_json::from_slice(&p.stdout).unwrap();
    assert_eq!(rep["summary"]["failed"], serde_json::json!([]));
    assert_eq!(rep["cases"].as_array().unwrap().len(), 32);
}
