use omega_core::obstruction_engine::evaluators::descent_evaluator::{
    DescentConfig, ObstructionCoordinates as DescentCoordinates, DescentEvaluator,
};
use omega_core::obstruction_engine::evaluators::evaluation_result::{DescentReason, EvaluationDecision};

fn accept_raw(
    old_phi: f64,
    old_gamma: f64,
    old_r_cl: f64,
    old_xi: f64,
    new_phi: f64,
    new_gamma: f64,
    new_r_cl: f64,
    new_xi: f64,
) -> (bool, DescentReason) {
    let old = DescentCoordinates {
        phi_1: old_phi,
        gamma_2: old_gamma,
        r_cl: old_r_cl,
        xi: old_xi,
        phi_1_solver: old_phi,
    };
    let new = DescentCoordinates {
        phi_1: new_phi,
        gamma_2: new_gamma,
        r_cl: new_r_cl,
        xi: new_xi,
        phi_1_solver: new_phi,
    };
    let config = DescentConfig::default();
    let (decision, reason) = DescentEvaluator::accept(old, new, &config);
    (decision == EvaluationDecision::Accept, reason)
}

#[test]
fn evaluator_rejects_nonfinite() {
    let (acc, reason) = accept_raw(1.0, 1.0, 1.0, 1.0, std::f64::NAN, 1.0, 1.0, 1.0);
    assert!(!acc);
    assert_eq!(reason, DescentReason::RejectedNonFinite);
}

#[test]
fn evaluator_accepts_phi_decrease_with_good_r_cl() {
    let (acc, reason) = accept_raw(1.0, 1.0, 1.0, 1.0, 0.5, 0.5, 1.0, 1.0);
    assert!(acc);
    assert_eq!(reason, DescentReason::Phi1StrictDescentGuarded);
}

#[test]
fn evaluator_rejects_phi_decrease_with_bad_r_cl() {
    let (acc, reason) = accept_raw(1.0, 1.0, 1.0, 1.0, 0.5, 1.0, 2.0, 1.0);
    assert!(!acc);
    assert_eq!(reason, DescentReason::RejectedClosureRatioExceeded);
}

#[test]
fn evaluator_accepts_gamma_tie_break() {
    let (acc, reason) = accept_raw(1.0, 1.0, 1.0, 1.0, 1.0, 0.5, 0.5, 1.0);
    assert!(acc);
    assert_eq!(reason, DescentReason::Gamma2TieBreak);
}

#[test]
fn evaluator_accepts_xi_tie_break() {
    let (acc, reason) = accept_raw(1.0, 1.0, 1.0, 1.0, 1.0, 1.0, 1.0, 0.5);
    assert!(acc);
    assert_eq!(reason, DescentReason::XiTieBreak);
}

#[test]
fn evaluator_rejects_no_descent() {
    let (acc, reason) = accept_raw(1.0, 1.0, 1.0, 1.0, 1.0, 1.0, 1.0, 1.0);
    assert!(!acc);
    assert_eq!(reason, DescentReason::RejectedNoDescent);
}

#[test]
fn evaluator_rejects_xi_descent_when_gamma_increased() {
    let (acc, reason) = accept_raw(1.0, 1.0, 1.0, 1.0, 1.0, 1.5, 1.5, 0.5);
    assert!(!acc);
    assert_eq!(reason, DescentReason::RejectedNoDescent);
}

#[test]
fn evaluator_zero_phi_zero_gamma() {
    let (acc, reason) = accept_raw(1.0, 1.0, 1.0, 1.0, 0.0, 0.0, 0.0, 1.0);
    assert!(acc);
    assert_eq!(reason, DescentReason::Phi1StrictDescentGuarded);
}

#[test]
fn evaluator_respects_epsilon_ties() {
    let eps = 1e-9;
    // new_phi = old_phi - eps/2 should not count as strict descent
    let (acc, reason) = accept_raw(1.0, 1.0, 1.0, 1.0, 1.0 - eps / 2.0, 1.0, 1.0, 1.0);
    assert!(!acc);
    assert_eq!(reason, DescentReason::RejectedNoDescent);
}

#[test]
fn evaluator_rejects_solver_mismatch() {
    let old = DescentCoordinates {
        phi_1: 1.0,
        gamma_2: 1.0,
        r_cl: 1.0,
        xi: 1.0,
        phi_1_solver: 1.0,
    };
    let new = DescentCoordinates {
        phi_1: 0.5, // strict descent in heuristic
        gamma_2: 1.0,
        r_cl: 1.0,
        xi: 1.0,
        phi_1_solver: 0.8, // mismatch with heuristic > eps
    };
    let config = DescentConfig::default();
    let (decision, reason) = DescentEvaluator::accept(old, new, &config);
    assert_eq!(decision, EvaluationDecision::Reject);
    assert_eq!(reason, DescentReason::RejectedSolverMismatch);
}

use omega_core::obstruction_engine::functionals::gamma2::{gamma2, r_cl};
use omega_core::obstruction_engine::types::{FinitePosetGraph, TwoCell, TwoCellComplex};

#[test]
fn test_triangle_two_cell_boundary_and_closure() {
    let graph = FinitePosetGraph::from_pairs(&[(0, 1), (1, 2), (0, 2)]);
    // Triangle AB, BC, AC where AC is from 0 to 2.
    // Boundary of 0->1->2 should be AB + BC - AC.
    let complex = TwoCellComplex {
        graph,
        two_cells: vec![TwoCell {
            boundary: vec![(0, 1), (1, 1), (2, -1)],
        }],
    };

    // h1 that closes: e.g. [1.0, 1.0, 2.0]
    // apply_d1 = 1.0(1) + 1.0(1) + 2.0(-1) = 0.0 => Gamma2 = 0.0
    let h1_closes = vec![1.0, 1.0, 2.0];
    let g2_closes = gamma2(&complex, &h1_closes).unwrap();
    assert_eq!(g2_closes, 0.0);

    // h1 that does not close: e.g. [1.0, 1.0, 1.0]
    // apply_d1 = 1.0(1) + 1.0(1) + 1.0(-1) = 1.0 => Gamma2 = 1.0
    let h1_not_closes = vec![1.0, 1.0, 1.0];
    let g2_not_closes = gamma2(&complex, &h1_not_closes).unwrap();
    assert_eq!(g2_not_closes, 1.0);
}

#[test]
fn test_r_cl_zero_phi_positive_gamma() {
    // zero Phi and positive Gamma2 => infinite R_cl
    let r = r_cl(0.0, 1.0, 1e-9).unwrap();
    assert_eq!(r, std::f64::INFINITY);
}

#[test]
fn test_r_cl_zero_phi_zero_gamma() {
    // zero Phi and zero Gamma2 => zero R_cl
    let r = r_cl(0.0, 0.0, 1e-9).unwrap();
    assert_eq!(r, 0.0);
}
