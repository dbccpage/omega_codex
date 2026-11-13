//! Ports of tests/mutation/test_adversarial_caqd_budget_and_refusal.py,
//! test_adversarial_certificate_tampering.py,
//! test_adversarial_simplicial_mutations.py, test_gauge_selection_mutation.py,
//! the non-float parts of test_adversarial_float_firewall_mutations.py, and
//! the po / gauge_selection classes of
//! test_tier5_adversarial_genesis_calculi_po.py.

use std::collections::BTreeMap;

use num_bigint::BigUint;
use num_rational::BigRational;
use num_traits::{Signed, Zero};

use omega_codex_kernels::gauge_selection::gs000_coord_additivity::*;
use omega_codex_kernels::gauge_selection::gs001_m_compatible::*;
use omega_codex_kernels::gauge_selection::gs002_so_k::*;
use omega_codex_kernels::gauge_selection::gs003_observer_geometries::*;
use omega_codex_kernels::po::caqd::{adapt_cluster_partition, trapezoidal_defect_bound, QuantumCluster};
use omega_codex_kernels::po::core_types::{q, qr, qv, RationalMatrix, RefusalCode};
use omega_codex_kernels::po::covering_edge::{evaluate_prime002_budget, FinitePoset};
use omega_codex_kernels::po::dual_certifier::*;
use omega_codex_kernels::po::higher_cell::HigherCellOperatorSpace;
use omega_codex_kernels::po::relational_spacetime::RelationalSpacetimeComplex;
use omega_codex_kernels::po::simplicial::SimplicialComplex;

use super::unit::cluster;

// ------------------------------------------------------------- caqd ----

#[test]
fn adversarial_caqd_mutations() {
    let r = vec![qv(&[1]), qv(&[1])];
    let msg = |e: Result<BigRational, omega_codex_kernels::po::core_types::Refused>| e.unwrap_err().message;
    assert!(msg(trapezoidal_defect_bound(&r, &qv(&[0, 1]), &q(-1))).contains("cannot be negative"));
    assert!(msg(trapezoidal_defect_bound(&r, &qv(&[1, 0]), &q(1))).contains("Non-monotone"));
    assert!(msg(trapezoidal_defect_bound(&[qv(&[1])], &qv(&[0, 1]), &q(1))).contains("length must match"));
}

#[test]
fn caqd_cluster_validation_and_adapt() {
    assert!(QuantumCluster::new(vec![2, 1], BigUint::from(4u32)).unwrap_err().message.contains("strictly sorted"));
    assert!(QuantumCluster::new(vec![0, 1], BigUint::from(0u32))
        .unwrap_err()
        .message
        .contains("dimension must be >= 1"));
    let cs = [cluster(&[0], 2), cluster(&[1], 2), cluster(&[2], 2)];
    let merged = adapt_cluster_partition(&cs, &[((0, 1), qr(3, 2)), ((1, 2), qr(1, 4))], &q(1));
    assert_eq!(merged.len(), 2);
    assert_eq!(merged[0].sites(), &[0, 1]);
    assert_eq!(merged[0].dim(), &BigUint::from(4u32));
    assert_eq!(merged[1].sites(), &[2]);
}

// ------------------------------------------------------ certificates ----

fn tamper_cases(cert: &DualWitnessCertificate) -> Vec<DualWitnessCertificate> {
    let mut a = cert.clone();
    a.primal_value += q(1);
    let mut b = cert.clone();
    b.optimal_residual_r[0] = q(99);
    let mut c = cert.clone();
    c.dual_witness_y[0] = q(100);
    let mut d = cert.clone();
    d.primal_value = q(999);
    let mut e = cert.clone();
    e.dual_witness_y[0] = q(5);
    e.is_subgradient_certified = false;
    let mut f = cert.clone();
    f.is_zero_gap = false;
    let mut g = cert.clone();
    g.optimal_gauge_t[0] += q(1);
    let mut h = cert.clone();
    h.weights.pop();
    vec![a, b, c, d, e, f, g, h]
}

#[test]
fn adversarial_certificate_tampering() {
    let d0 = SimplicialComplex::unfilled_triangle().coboundary_matrix(0);
    for h in [qv(&[1, 1, -1]), qv(&[1, 0, 0])] {
        let cert = solve_projection_obstruction(&d0, &h, None).unwrap();
        verify_dual_witness_certificate(&cert, &d0, &h).unwrap();
        for bad in tamper_cases(&cert) {
            let e = verify_dual_witness_certificate(&bad, &d0, &h).unwrap_err();
            assert_eq!(e.code.as_str(), "CERTIFICATE_MISMATCH");
        }
    }
}

#[test]
fn projection_obstruction_unfilled_triangle_values() {
    let d0 = SimplicialComplex::unfilled_triangle().coboundary_matrix(0);
    let d1 = SimplicialComplex::unfilled_triangle().coboundary_matrix(1);
    let h_exact = d0.matvec(&qv(&[1, 2, 0])).unwrap();
    let ce = solve_projection_obstruction(&d0, &h_exact, None).unwrap();
    assert_eq!(ce.primal_value, q(0));
    assert_eq!(ce.dual_value, q(0));
    assert!(ce.is_zero_gap);
    verify_dual_witness_certificate(&ce, &d0, &h_exact).unwrap();
    assert_eq!(classify_diagnostic_trichotomy(&ce, &d1).unwrap(), DiagnosticTrichotomy::ExactClass);

    let h = qv(&[1, 0, 0]);
    let cc = solve_projection_obstruction(&d0, &h, None).unwrap();
    assert_eq!(cc.primal_value, q(1));
    assert_eq!(cc.dual_value, q(1));
    assert!(cc.is_zero_gap && cc.is_cocycle_certified && cc.is_subgradient_certified);
    verify_dual_witness_certificate(&cc, &d0, &h).unwrap();
    assert_eq!(classify_diagnostic_trichotomy(&cc, &d1).unwrap(), DiagnosticTrichotomy::ClosedResidual);
}

#[test]
fn solver_refusals() {
    let d0 = SimplicialComplex::unfilled_triangle().coboundary_matrix(0);
    let e = solve_projection_obstruction(&d0, &qv(&[1, 2]), None).unwrap_err();
    assert_eq!(e.code, RefusalCode::InvalidInput);
    // Non-positive weights: the Python caught the solver's ValueError as NUMERICAL_REFUSAL.
    let e = solve_projection_obstruction(&d0, &qv(&[1, 2, 3]), Some(&qv(&[1, 0, 1]))).unwrap_err();
    assert_eq!(e.code, RefusalCode::NumericalRefusal);
    let e = solve_projection_obstruction(&d0, &qv(&[1, 2, 3]), Some(&qv(&[1, 1]))).unwrap_err();
    assert_eq!(e.code, RefusalCode::NumericalRefusal);
    // Iteration cap.
    let e = solve_exact_l1_lp(&d0.data, &qv(&[1, 0, 0]), None, 0).unwrap_err();
    assert!(e.message.contains("did not converge"));
}

// --------------------------------------------------------- simplicial ----

#[test]
fn adversarial_simplicial_mutations() {
    let msg = |s: Vec<Vec<i64>>| SimplicialComplex::new(s).unwrap_err().message;
    assert!(msg(vec![vec![0, 1, 1]]).contains("strictly sorted without duplicate"));
    assert!(msg(vec![vec![1, 0]]).contains("strictly sorted without duplicate"));
    assert!(msg(vec![vec![]]).contains("Empty simplex"));
    assert!(msg(vec![vec![0, 1, 2], vec![0, 1], vec![0, 2]]).contains("downward closure violation"));
    assert!(msg(vec![vec![0], vec![1], vec![2], vec![0, 1], vec![1, 2], vec![0, 1, 2]])
        .contains("downward closure violation"));
    assert!(msg(vec![vec![0], vec![1], vec![1, 0]]).contains("must be strictly sorted"));
    assert!(msg(vec![vec![0], vec![0, 0]]).contains("duplicate vertices"));
    assert!(SimplicialComplex::cycle(2).is_err());
}

#[test]
fn laplacian_symmetry_tetrahedron() {
    let tet = SimplicialComplex::tetrahedron();
    assert!(tet.check_nilpotence(2) && tet.check_nilpotence(3));
    for k in 0..3 {
        let l = tet.laplacian(k);
        assert_eq!(l, l.transpose());
    }
}

// ---------------------------------------------- posets, budget, cells ----

#[test]
fn finite_poset_adversarial_validation() {
    let s = |v: &[&str]| v.iter().map(|x| x.to_string()).collect::<Vec<_>>();
    let e = |a: &str, b: &str| (a.to_string(), b.to_string());
    assert!(FinitePoset::new(s(&["a", "b", "a"]), vec![e("a", "b")]).unwrap_err().message.contains("Duplicate node IDs"));
    assert!(FinitePoset::new(s(&["a", "b"]), vec![e("a", "c")]).unwrap_err().message.contains("references unknown node"));
    assert!(FinitePoset::new(s(&["a", "b"]), vec![e("a", "a")]).unwrap_err().message.contains("Self-loop"));
}

#[test]
fn prime002_self_authorization_and_budget() {
    let e = evaluate_prime002_budget(&q(5), &q(10), "evaluator_1", "evaluator_1").unwrap_err();
    assert_eq!(e.code, RefusalCode::NoRule);
    assert!(e.message.contains("Self-authorization refusal"));
    let e = evaluate_prime002_budget(&q(15), &q(10), "evaluator_1", "admin_root").unwrap_err();
    assert_eq!(e.code, RefusalCode::BudgetExhausted);
    assert_eq!(evaluate_prime002_budget(&q(8), &q(10), "evaluator_1", "admin_root").unwrap(), q(8));
}

#[test]
fn higher_cell_projector_invariants() {
    let s = HigherCellOperatorSpace::new(3, vec![2, 3, 2], None).unwrap();
    assert_eq!(s.total_dim(), 23);
    let p = s.tangent_projector();
    let qm = s.normal_projector();
    assert_eq!(p.add(&qm).unwrap(), RationalMatrix::identity(23));
    assert_eq!(p.matmul(&p).unwrap(), p);
    assert_eq!(qm.matmul(&qm).unwrap(), qm);
    assert_eq!(p.matmul(&qm).unwrap(), RationalMatrix::zeros(23, 23));
    assert_eq!(qm.matmul(&p).unwrap(), RationalMatrix::zeros(23, 23));
    assert!(s.is_1_local_annihilated(0, &qv(&[3, -1])).unwrap());
    assert!(s.is_2_local_detected(0, 1, &qv(&[1, 0, 0, 0, 0, 0])).unwrap());
    // The zero pair vector is not "detected".
    assert!(!s.is_2_local_detected(0, 1, &qv(&[0, 0, 0, 0, 0, 0])).unwrap());
}

#[test]
fn relational_spacetime_tetrahedron_bones_and_friction() {
    let tet = SimplicialComplex::tetrahedron();
    let rst = RelationalSpacetimeComplex::new(tet.clone());
    let bones = rst.codimension_2_bones();
    assert_eq!(bones.len(), 6);
    assert!(bones.iter().all(|b| b.len() == 2));
    let dihedrals: BTreeMap<_, _> = [(vec![0, 1, 2, 3], qr(1, 3))].into_iter().collect();
    assert_eq!(rst.evaluate_deficit_holonomy(&[0, 1], &dihedrals, &q(2)), qr(5, 3));
    let exact = tet.coboundary_matrix(0).matvec(&qv(&[1, 2, 3, 4])).unwrap();
    assert_eq!(rst.projection_friction(&exact, None).unwrap(), q(0));
    let e = rst.projection_friction(&qv(&[1, 2, 3]), None).unwrap_err();
    assert_eq!(e.code, RefusalCode::InvalidInput);
}

#[test]
fn rational_matrix_shape_refusals() {
    assert!(RationalMatrix::from_rows(vec![qv(&[1, 2]), qv(&[1])]).is_err());
    let a = RationalMatrix::from_i64(&[&[1, 2]]);
    assert!(a.matmul(&a).is_err());
    assert!(a.matvec(&qv(&[1])).is_err());
}

// ---------------------------------------------------------- GS-000 ----

#[test]
fn gs000_quadratic_fails_homogeneity() {
    let quad = |v: &[BigRational]| v.iter().map(|x| x * x).sum::<BigRational>();
    let p = check_coord_additivity_axioms(quad, 3).unwrap();
    assert!(!p.h4_homogeneity);
    assert!(p.h5_positivity);
}

#[test]
fn gs000_linf_fails_disjoint_additivity() {
    let linf = |v: &[BigRational]| v.iter().map(|x| x.abs()).max().unwrap();
    let p = check_coord_additivity_axioms(linf, 3).unwrap();
    assert!(!p.h1_disjoint_additivity);
    assert!(p.h4_homogeneity);
}

#[test]
fn gs000_cross_coupling_fails_disjoint_additivity() {
    let coupled = |v: &[BigRational]| {
        let mut s = l1_norm(v);
        for i in 0..v.len() {
            for j in i + 1..v.len() {
                s += (&v[i] * &v[j]).abs();
            }
        }
        s
    };
    assert!(!check_coord_additivity_axioms(coupled, 3).unwrap().h1_disjoint_additivity);
}

#[test]
fn gs000_asymmetric_weights_fail_permutation_symmetry() {
    let w = qv(&[1, 2, 3]);
    let g = |v: &[BigRational]| weighted_l1_norm(v, &w).unwrap();
    let p = check_coord_additivity_axioms(g, 3).unwrap();
    assert!(!p.h2_permutation_symmetry);
    assert!(p.h1_disjoint_additivity);
}

#[test]
fn gs000_signed_form_fails_positivity() {
    let g = |v: &[BigRational]| v[0].abs() - v[1].abs();
    assert!(!check_coord_additivity_axioms(g, 3).unwrap().h5_positivity);
}

#[test]
fn gs000_refusals() {
    assert!(check_coord_additivity_axioms(l1_norm, 0).unwrap_err().message.contains("positive"));
    assert!(weighted_l1_norm(&qv(&[1, 2, 3]), &qv(&[1, 2])).unwrap_err().message.contains("length mismatch"));
}

#[test]
fn gs000_l1_passes_all_probes() {
    for dim in 1..=4 {
        assert!(check_coord_additivity_axioms(l1_norm, dim).unwrap().all());
    }
}

// ---------------------------------------------------------- GS-001 ----

fn mat(rows: &[&[i64]]) -> Generator {
    rows.iter().map(|r| qv(r)).collect()
}

#[test]
fn gs001_perturbed_weights_on_cycle_generator_fail() {
    let p3 = mat(&[&[0, 0, 1], &[1, 0, 0], &[0, 1, 0]]);
    assert!(is_m_compatible([&p3], &qv(&[1, 1, 1])).unwrap());
    assert!(!is_m_compatible([&p3], &[q(1), q(1), qr(4, 3)]).unwrap());
}

#[test]
fn gs001_dilation_and_shear_fail() {
    assert!(!is_m_compatible([&mat(&[&[2, 0], &[0, 1]])], &qv(&[1, 1])).unwrap());
    assert!(!is_m_compatible([&mat(&[&[1, 1], &[0, 1]])], &qv(&[1, 1])).unwrap());
}

#[test]
fn gs001_column_condition_is_not_isometry() {
    // Documented limitation: this rank-one map passes the column check.
    assert!(is_m_compatible([&mat(&[&[1, 1], &[0, 0]])], &qv(&[1, 1])).unwrap());
}

#[test]
fn gs001_order_reversal_refusals_and_contraction() {
    let perm = mat(&[&[0, 1], &[1, 0]]);
    let flip = mat(&[&[-1, 0], &[0, 1]]);
    let id2 = mat(&[&[1, 0], &[0, 1]]);
    let e = order_reversal_check(&[perm.clone()], &[flip], &[qv(&[1, 1])]).unwrap_err();
    assert!(e.message.contains("m1 must be a subset of m2"));

    let cands = vec![qv(&[1, 1]), qv(&[1, 2]), qv(&[3, 1])];
    assert!(order_reversal_check(&[], &[perm.clone()], &cands).unwrap());
    let g_empty = cands.iter().filter(|w| is_m_compatible([], w).unwrap()).count();
    let g_perm = cands.iter().filter(|w| is_m_compatible([&perm], w).unwrap()).count();
    assert_eq!((g_empty, g_perm), (3, 1));

    assert!(order_reversal_check(&[id2.clone()], &[id2, perm], &[qv(&[1, 1]), qv(&[1, 2])]).unwrap());
}

#[test]
fn gs001_shape_and_weight_refusals() {
    assert!(is_m_compatible([&mat(&[&[1]])], &qv(&[1, 1])).unwrap_err().message.contains("dimension"));
    assert!(is_m_compatible([], &[]).is_err());
    assert!(is_m_compatible([], &qv(&[1, 0])).is_err());
}

// ---------------------------------------------------------- GS-002 ----

fn rotate(edges: &[Vec<BigRational>], c: &BigRational, s: &BigRational) -> Vec<Vec<BigRational>> {
    edges
        .iter()
        .map(|v| vec![c * &v[0] - s * &v[1], s * &v[0] + c * &v[1]])
        .collect()
}

#[test]
fn gs002_pythagorean_rotation_invariance() {
    let edges = vec![qv(&[1, 2]), qv(&[3, -1]), qv(&[-2, 4])];
    let w = qv(&[2, 1, 3]);
    let base = so_k_cycle_obstruction_norm(&edges, &w).unwrap();
    assert_eq!(so_k_cycle_obstruction_norm(&rotate(&edges, &qr(3, 5), &qr(4, 5)), &w).unwrap(), base);

    let edges = vec![qv(&[3, 4]), qv(&[-1, 2])];
    let w = qv(&[2, 3]);
    let base = so_k_cycle_obstruction_norm(&edges, &w).unwrap();
    assert_eq!(so_k_cycle_obstruction_norm(&rotate(&edges, &qr(5, 13), &qr(12, 13)), &w).unwrap(), base);
}

#[test]
fn gs002_shear_and_dilation_change_value() {
    let w = qv(&[1, 1]);
    let edges = vec![qv(&[1, 2]), qv(&[2, -1])];
    let sheared: Vec<_> = edges.iter().map(|v| vec![&v[0] + &v[1], v[1].clone()]).collect();
    assert_ne!(so_k_cycle_obstruction_norm(&sheared, &w).unwrap(), so_k_cycle_obstruction_norm(&edges, &w).unwrap());
    let edges = vec![qv(&[1, 1]), qv(&[2, 2])];
    let scaled: Vec<_> = edges.iter().map(|v| vec![q(2) * &v[0], v[1].clone()]).collect();
    assert_ne!(so_k_cycle_obstruction_norm(&scaled, &w).unwrap(), so_k_cycle_obstruction_norm(&edges, &w).unwrap());
}

#[test]
fn gs002_reversal_closed_loop_and_weight_scaling() {
    let edges = vec![qv(&[2, -1]), qv(&[1, 3])];
    let w = qv(&[2, 1]);
    let neg: Vec<_> = edges.iter().map(|v| v.iter().map(|x| -x).collect()).collect();
    assert_eq!(so_k_cycle_obstruction_norm(&neg, &w).unwrap(), so_k_cycle_obstruction_norm(&edges, &w).unwrap());

    let closed = vec![qv(&[2, 3]), qv(&[-1, -1]), qv(&[-1, -2])];
    let w3 = qv(&[3, 2, 4]);
    assert!(so_k_cycle_obstruction_norm(&closed, &w3).unwrap().is_zero());
    let perturbed = vec![vec![q(2) + qr(1, 10), q(3)], qv(&[-1, -1]), qv(&[-1, -2])];
    assert!(so_k_cycle_obstruction_norm(&perturbed, &w3).unwrap().is_positive());

    let one = vec![qv(&[1, 1])];
    let base = so_k_cycle_obstruction_norm(&one, &qv(&[2])).unwrap();
    assert_eq!(so_k_cycle_obstruction_norm(&one, &qv(&[6])).unwrap(), q(9) * base);
}

#[test]
fn gs002_refusals() {
    assert!(so_k_cycle_obstruction_norm(&[qv(&[1, 2]), qv(&[1, 2, 3])], &qv(&[1, 1]))
        .unwrap_err()
        .message
        .contains("identical dimension k"));
    assert!(mixed_l2_l1_norm(&[qv(&[1, 2])], &qv(&[1, 2])).unwrap_err().message.contains("Edge count does not match"));
    assert!(so_k_cycle_obstruction_norm(&[qv(&[1, 2])], &qv(&[1, 2])).is_err());
    assert!(so_k_cycle_obstruction_norm(&[], &[]).is_err());
    assert_eq!(mixed_l2_l1_norm(&[qv(&[1, 2]), qv(&[3, 0])], &qv(&[2, 1])).unwrap(), q(19));
}

// ---------------------------------------------------------- GS-003 ----

#[test]
fn gs003_l1_l2_separation_gap() {
    let (p11, p21) = triangle_separation_benchmark().unwrap();
    assert_eq!(&p11 * &p11 - p21, q(2));
}

#[test]
fn gs003_trace_distance_metric_checks() {
    let (r0, r1, r2) = (qv(&[1, 0]), vec![qr(1, 2), qr(1, 2)], qv(&[0, 1]));
    let d = |a: &[BigRational], b: &[BigRational]| helstrom_trace_distance_qubit(a, b).unwrap();
    assert_eq!(d(&r0, &r0), q(0));
    assert!(d(&r0, &r1).is_positive());
    assert_eq!(d(&r0, &r1), d(&r1, &r0));
    assert!(d(&r0, &r2) <= d(&r0, &r1) + d(&r1, &r2));
    assert_eq!((d(&r0, &r2), d(&r0, &r1), d(&r1, &r2)), (q(1), qr(1, 2), qr(1, 2)));

    let (p0, p1, p2) = (qv(&[1, 0, 0]), vec![qr(1, 3), qr(1, 3), qr(1, 3)], qv(&[0, 0, 1]));
    let d3 = |a: &[BigRational], b: &[BigRational]| helstrom_trace_distance(a, b).unwrap();
    assert_eq!(d3(&p0, &p0), q(0));
    assert!(d3(&p0, &p1).is_positive());
    assert_eq!(d3(&p0, &p1), d3(&p1, &p0));
    assert!(d3(&p0, &p2) <= d3(&p0, &p1) + d3(&p1, &p2));
    assert_eq!(d3(&p0, &p2), q(1));
}

#[test]
fn gs003_refusals() {
    assert!(helstrom_trace_distance_qubit(&[qr(1, 2), qr(2, 3)], &qv(&[1, 0]))
        .unwrap_err()
        .message
        .contains("unit trace"));
    assert!(helstrom_trace_distance_qubit(&qv(&[1, 0, 0]), &qv(&[0, 1, 0]))
        .unwrap_err()
        .message
        .contains("2 diagonal entries"));
    assert!(helstrom_trace_distance(&qv(&[2, -1]), &qv(&[0, 1])).unwrap_err().message.contains("non-negative"));
    assert!(helstrom_trace_distance(&qv(&[1]), &qv(&[1])).is_err());
}
