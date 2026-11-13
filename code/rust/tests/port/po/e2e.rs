//! Ports of tests/e2e/test_e2e_caqd_adaptive_simulation.py,
//! test_e2e_po000_full_lifecycle.py, test_e2e_po001_covering_edge_workflow.py
//! and test_e2e_relational_spacetime_curvature.py.

use std::collections::BTreeMap;

use num_bigint::BigUint;
use num_traits::{Signed, Zero};

use omega_codex_kernels::po::caqd::{adapt_cluster_partition, trapezoidal_defect_bound};
use omega_codex_kernels::po::core_types::{q, qr, qv};
use omega_codex_kernels::po::covering_edge::{
    compute_operator_cocycle_bianchi, evaluate_prime002_budget, CurvatureCochain, FinitePoset,
};
use omega_codex_kernels::po::dual_certifier::{
    classify_diagnostic_trichotomy, solve_projection_obstruction, verify_dual_witness_certificate,
    DiagnosticTrichotomy,
};
use omega_codex_kernels::po::relational_spacetime::RelationalSpacetimeComplex;
use omega_codex_kernels::po::simplicial::SimplicialComplex;

use super::unit::cluster;

#[test]
fn caqd_adaptive_simulation() {
    let init = [cluster(&[0], 2), cluster(&[1], 2), cluster(&[2], 2), cluster(&[3], 2)];
    let defects = [((0, 1), qr(1, 10)), ((1, 2), qr(9, 10)), ((2, 3), qr(2, 10))];
    let out = adapt_cluster_partition(&init, &defects, &qr(1, 2));
    assert_eq!(out.len(), 3);
    assert_eq!(out[0].sites(), &[0]);
    assert_eq!(out[1].sites(), &[1, 2]);
    assert_eq!(out[1].dim(), &BigUint::from(4u32));
    assert_eq!(out[2].sites(), &[3]);

    let times = vec![q(0), qr(1, 4), qr(1, 2)];
    let rates = vec![
        qv(&[0, 0, 0]),
        vec![qr(1, 10), qr(9, 10), qr(2, 10)],
        vec![qr(2, 10), q(1), qr(3, 10)],
    ];
    assert!(trapezoidal_defect_bound(&rates, &times, &q(1)).unwrap().is_positive());
}

#[test]
fn po000_full_lifecycle() {
    let c3 = SimplicialComplex::cycle(3).unwrap();
    let d0 = c3.coboundary_matrix(0);
    let d1 = c3.coboundary_matrix(1);
    let residuals = qv(&[1, 1, -1]);
    let cert = solve_projection_obstruction(&d0, &residuals, None).unwrap();
    assert!(cert.duality_gap.is_zero());
    assert_eq!(cert.primal_value, cert.dual_value);
    verify_dual_witness_certificate(&cert, &d0, &residuals).unwrap();
    assert_eq!(classify_diagnostic_trichotomy(&cert, &d1).unwrap(), DiagnosticTrichotomy::ClosedResidual);

    let times = vec![q(0), qr(1, 10), qr(2, 10)];
    let row = vec![residuals[0].clone(), residuals[1].clone(), residuals[2].abs()];
    let rates = vec![row.clone(), row.clone(), row];
    assert!(trapezoidal_defect_bound(&rates, &times, &q(1)).unwrap().is_positive());
}

#[test]
fn po001_covering_edge_workflow() {
    let poset = FinitePoset::diamond();
    assert_eq!(poset.chains_between("0", "3").unwrap().len(), 2);
    let t = |a: &str, b: &str, c: &str| (a.to_string(), b.to_string(), c.to_string());
    let cochain = CurvatureCochain::new(vec![t("0", "1", "3"), t("0", "2", "3")], qv(&[0, 0])).unwrap();
    assert!(cochain.is_flat());
    assert_eq!(cochain.get_defect("0", "1", "3"), q(0));
    assert_eq!(compute_operator_cocycle_bianchi(&[q(0), q(0), q(0), q(0)]), q(0));
    assert!(evaluate_prime002_budget(&q(0), &q(10), "evaluator", "authorizer").is_ok());
}

#[test]
fn relational_spacetime_curvature() {
    let rel = RelationalSpacetimeComplex::new(SimplicialComplex::tetrahedron());
    assert_eq!(rel.codimension_2_bones().len(), 6);
    assert!(rel.bone_incident_simplices(&[0, 1]).contains(&vec![0, 1, 2, 3]));
    let angles: BTreeMap<_, _> = [(vec![0, 1, 2, 3], qr(1, 2))].into_iter().collect();
    assert_eq!(rel.evaluate_deficit_holonomy(&[0, 1], &angles, &q(2)), qr(3, 2));
}
