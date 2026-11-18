//! Ports of test_cochains_unit.py, test_obstruction_unit.py,
//! test_quotient_certificate_input_firewall.py, test_adversarial_certificate_mutations.py,
//! test_adversarial_boundary_mutations.py, test_pipeline_cochain_to_obstruction.py.
use omega_codex_kernels::wdp::cochains::*;
use omega_codex_kernels::wdp::core_types::{rat, rint, Rat, RefusalCode};
use omega_codex_kernels::wdp::discrete_gauge_and_topology::{edge_sign_gauge_transport, lggr_quotient_verdict};
use omega_codex_kernels::wdp::obstruction::*;
use omega_codex_kernels::wdp::sameness_and_refinement::antisymmetrized_excess;

use super::common::{square, tetrahedron, triangle};

fn v(xs: &[i64]) -> Vec<Rat> {
    xs.iter().map(|&x| rint(x)).collect()
}

#[test]
fn d0_matrix_structure() {
    let d0 = d0_matrix(&triangle()).unwrap();
    assert_eq!(d0, vec![v(&[-1, 1, 0]), v(&[0, -1, 1]), v(&[-1, 0, 1])]);
}

#[test]
fn d1_matrix_and_nilpotence() {
    assert_eq!(d1_matrix(&triangle()).unwrap(), vec![v(&[1, 1, -1])]);
    assert!(check_nilpotence_d1_d0(&triangle()).unwrap());
    assert!(check_nilpotence_d1_d0(&square()).unwrap());
    assert!(check_nilpotence_d1_d0(&tetrahedron()).unwrap());
}

#[test]
fn d2_matrix_and_nilpotence() {
    let d2 = d2_matrix(&tetrahedron()).unwrap();
    assert_eq!(d2.len(), 1);
    assert_eq!(d2[0].len(), 4);
    assert!(check_nilpotence_d2_d1(&tetrahedron()).unwrap());
}

#[test]
fn missing_cells_are_refused() {
    let bad_edge = FiniteComplex::new(vec![0, 1], vec![(0, 2)]);
    assert_eq!(d0_matrix(&bad_edge).unwrap_err().code, RefusalCode::InvalidInput);
    let bad_face = FiniteComplex::new(vec![0, 1, 2], vec![(0, 1)]).with_faces(vec![(0, 1, 2)]);
    assert_eq!(d1_matrix(&bad_face).unwrap_err().code, RefusalCode::InvalidInput);
    let bad_tet = triangle().with_tetrahedra(vec![(0, 1, 2, 3)]);
    assert_eq!(d2_matrix(&bad_tet).unwrap_err().code, RefusalCode::InvalidInput);
}

#[test]
fn d0_adjoint_total_divergence_vanishes() {
    let div = d0_adjoint(&triangle(), &[rint(3), rat(-5, 2), rat(7, 4)]).unwrap();
    assert_eq!(div.iter().fold(Rat::from_integer(0.into()), |a, x| a + x), rint(0));
    let t = tetrahedron();
    let flow: Vec<Rat> = (0..t.edges.len() as i64).map(|i| rat(i, 3)).collect();
    let div = d0_adjoint(&t, &flow).unwrap();
    assert_eq!(div.iter().fold(rint(0), |a, x| a + x), rint(0));
    assert_eq!(d0_adjoint(&t, &flow[1..]).unwrap_err().code, RefusalCode::InvalidInput);
}

#[test]
fn d1_operator_norm() {
    assert_eq!(d1_operator_norm_1to1(&triangle(), None).unwrap(), rint(1));
    assert_eq!(d1_operator_norm_1to1(&triangle(), Some(&v(&[1, 2, 1])[..])).unwrap(), rint(1));
    assert_eq!(
        d1_operator_norm_1to1(&triangle(), Some(&[rat(1, 2), rint(1), rint(1)][..])).unwrap(),
        rint(2)
    );
}

#[test]
fn complete_graph_combinatorics() {
    for (n, e, c) in [(2, 1, 0), (3, 3, 1), (4, 6, 3), (5, 10, 6)] {
        assert_eq!(complete_graph_edges(n).unwrap(), e);
        assert_eq!(complete_graph_cycle_rank(n), c);
    }
    assert!(complete_graph_edges(-1).is_err());
}

#[test]
fn standard_lp_simple() {
    let costs = v(&[1, 2]);
    let a = vec![v(&[1, 1])];
    let b = v(&[1]);
    let sol = solve_standard_lp(&costs, &a, &b, DEFAULT_MAX_PIVOTS).unwrap();
    assert_eq!(sol.primal, v(&[1, 0]));
    assert_eq!(sol.value, rint(1));
    assert!(verify_standard_lp(&costs, &a, &b, &sol));
}

#[test]
fn standard_lp_refusals() {
    // x1 + x2 = -1 with x >= 0 is infeasible.
    let r = solve_standard_lp(&v(&[1, 1]), &[v(&[1, 1])], &v(&[-1]), DEFAULT_MAX_PIVOTS).unwrap_err();
    assert_eq!(r.code, RefusalCode::NoRule);
    // min -x1 s.t. x1 - x2 = 0 is unbounded.
    let r = solve_standard_lp(&v(&[-1, 0]), &[v(&[1, -1])], &v(&[0]), DEFAULT_MAX_PIVOTS).unwrap_err();
    assert_eq!(r.code, RefusalCode::Unbounded);
    // A zero pivot budget cannot reach optimality.
    let r = solve_standard_lp(&v(&[1, 2]), &[v(&[1, 1])], &v(&[1]), 0).unwrap_err();
    assert_eq!(r.code, RefusalCode::BudgetExhausted);
    let r = solve_standard_lp(&v(&[1, 2]), &[v(&[1])], &v(&[1]), 10).unwrap_err();
    assert_eq!(r.code, RefusalCode::InvalidInput);
}


#[test]
fn standard_lp_cleanup_pivots_obey_budget() {
    // A has two dependent zero-RHS rows with cancelling column sums.
    // Phase 1 is already optimal with both artificial variables basic.
    // Cleanup still needs one genuine pivot to replace the first artificial.
    let costs = v(&[0]);
    let a = vec![v(&[1]), v(&[-1])];
    let b = v(&[0, 0]);
    assert_eq!(
        solve_standard_lp(&costs, &a, &b, 0).unwrap_err().code,
        RefusalCode::BudgetExhausted
    );
    let sol = solve_standard_lp(&costs, &a, &b, 1).unwrap();
    assert_eq!(sol.pivots, 1, "the artificial-basis cleanup pivot must be charged");
    assert_eq!(sol.primal, v(&[0]));
    assert_eq!(sol.value, rint(0));
    assert!(verify_standard_lp(&costs, &a, &b, &sol));
}

#[test]
fn quotient_of_coboundary_is_zero_and_verifies() {
    let cert = exact_quotient_l1(&triangle(), &v(&[2, 3, 5]), None).unwrap();
    assert_eq!(cert.value, rint(0));
    assert_eq!(verify_quotient_certificate(&cert).unwrap(), cert);
}

#[test]
fn quotient_of_non_exact_cochain_verifies() {
    let cert = exact_quotient_l1(&triangle(), &v(&[1, 1, -1]), None).unwrap();
    assert_eq!(cert.value, rint(3));
    assert!(verify_quotient_certificate(&cert).is_ok());
    // Weighted: the cheapest edge absorbs the circulation.
    let w = [rint(3), rat(1, 2), rint(2)];
    let cert = exact_quotient_l1(&triangle(), &v(&[1, 1, -1]), Some(&w[..])).unwrap();
    assert_eq!(cert.value, rat(3, 2));
    assert!(verify_quotient_certificate(&cert).is_ok());
}

#[test]
fn quotient_on_cycles_equals_absolute_circulation() {
    // Unit-weight m-cycle carrying circulation c on one edge: Phi1 = |c|.
    for m in 3..6i64 {
        let edges: Vec<(i64, i64)> = (0..m).map(|i| (i, (i + 1) % m)).collect();
        let c = FiniteComplex::new((0..m).collect(), edges);
        let mut h = vec![rint(0); m as usize];
        h[0] = rint(-2);
        let cert = exact_quotient_l1(&c, &h, None).unwrap();
        assert_eq!(cert.value, rint(2));
        assert!(verify_quotient_certificate(&cert).is_ok());
    }
}

#[test]
fn diagnostic_trichotomy() {
    assert_eq!(classify_signature(&rint(0), &rint(0)).unwrap(), DiagnosticClass::ExactClass);
    assert_eq!(classify_signature(&rat(3, 2), &rint(0)).unwrap(), DiagnosticClass::ClosedResidual);
    assert_eq!(
        classify_signature(&rint(1), &rint(2)).unwrap(),
        DiagnosticClass::ActiveClosureFailure
    );
    let r = classify_signature(&rint(0), &rint(1)).unwrap_err();
    assert!(r.message.contains("Fourth quadrant"));
    assert!(classify_signature(&rint(-1), &rint(0)).is_err());
}

#[test]
fn obstruction_signature_on_triangle() {
    let sig = compute_obstruction_signature(&triangle(), &v(&[1, 1, 0]), None).unwrap();
    assert_eq!(sig.phi1, rint(2));
    assert_eq!(sig.gamma2, rint(2));
    assert_eq!(sig.closure_ratio, Some(rint(1)));
    assert_eq!(sig.diagnostic_class, DiagnosticClass::ActiveClosureFailure);
    // Hollow triangle: closed residual.
    let hollow = FiniteComplex::new(vec![0, 1, 2], vec![(0, 1), (1, 2), (0, 2)]);
    let sig = compute_obstruction_signature(&hollow, &v(&[1, 1, 0]), None).unwrap();
    assert_eq!(sig.diagnostic_class, DiagnosticClass::ClosedResidual);
}

fn edge_cert() -> QuotientCertificate {
    let c = FiniteComplex::new(vec![0, 1], vec![(0, 1)]);
    exact_quotient_l1(&c, &v(&[1]), Some(&v(&[1])[..])).unwrap()
}

fn triangle_cert() -> QuotientCertificate {
    let k3 = FiniteComplex::new(vec![0, 1, 2], vec![(0, 1), (1, 2), (0, 2)]);
    let c = exact_quotient_l1(&k3, &v(&[1, 1, 0]), None).unwrap();
    assert!(c.value > rint(0));
    c
}

#[test]
fn certificate_firewall_lengths_and_weights() {
    assert!(verify_quotient_certificate(&edge_cert()).is_ok());
    assert!(verify_quotient_certificate(&triangle_cert()).is_ok());
    let base = edge_cert();
    let mm = |c: QuotientCertificate| verify_quotient_certificate(&c).unwrap_err();
    assert_eq!(mm(QuotientCertificate { potential: vec![], ..base.clone() }).code, RefusalCode::CertificateMismatch);
    assert_eq!(mm(QuotientCertificate { dual: vec![], ..base.clone() }).code, RefusalCode::CertificateMismatch);
    let mut long = base.potential.clone();
    long.push(rint(7));
    let r = mm(QuotientCertificate { potential: long, ..base.clone() });
    assert_eq!(r.code, RefusalCode::CertificateMismatch);
    assert!(r.message.contains("potential"));
    let mut long = base.dual.clone();
    long.push(rint(0));
    assert_eq!(mm(QuotientCertificate { dual: long, ..base.clone() }).code, RefusalCode::CertificateMismatch);
    let t = triangle_cert();
    for field in 0..5 {
        let mut c = t.clone();
        let vec = match field {
            0 => &mut c.cochain,
            1 => &mut c.weights,
            2 => &mut c.potential,
            3 => &mut c.residual,
            _ => &mut c.dual,
        };
        vec.pop();
        assert_eq!(mm(c).code, RefusalCode::CertificateMismatch);
    }
    for bad in [rint(0), rint(-1)] {
        let mut c = t.clone();
        c.weights[0] = bad;
        assert_eq!(mm(c).code, RefusalCode::InvalidInput);
    }
    let k3 = FiniteComplex::new(vec![0, 1, 2], vec![(0, 1), (1, 2), (0, 2)]);
    let forged = QuotientCertificate {
        complex: k3,
        cochain: v(&[1, 1, 0]),
        weights: v(&[-1, 1, 1]),
        potential: v(&[0, 0, 0]),
        residual: v(&[1, 1, 0]),
        value: rint(0),
        dual: v(&[0, 0, 0]),
    };
    assert_eq!(mm(forged).code, RefusalCode::InvalidInput);
}

#[test]
fn certificate_mutations_are_refused() {
    let cert = exact_quotient_l1(&triangle(), &v(&[1, 1, 0]), Some(&v(&[1, 1, 1])[..])).unwrap();
    assert!(verify_quotient_certificate(&cert).is_ok());
    let mm = |c: QuotientCertificate| verify_quotient_certificate(&c).unwrap_err().code;
    let mut c = cert.clone();
    c.potential[0] += rat(1, 1000);
    assert_eq!(mm(c), RefusalCode::CertificateMismatch);
    let mut c = cert.clone();
    c.dual[0] += rat(1, 10);
    assert_eq!(mm(c), RefusalCode::CertificateMismatch);
    let mut c = cert.clone();
    c.dual[0] = &cert.weights[0] + rint(1);
    assert_eq!(mm(c), RefusalCode::CertificateMismatch);
    let mut c = cert.clone();
    c.value += rat(1, 100);
    assert_eq!(mm(c), RefusalCode::CertificateMismatch);
}

#[test]
fn nonpositive_weights_are_refused_by_solver() {
    for w in [v(&[1, -1, 1]), v(&[1, 0, 1])] {
        let r = exact_quotient_l1(&triangle(), &v(&[1, 1, 0]), Some(&w[..])).unwrap_err();
        assert_eq!(r.code, RefusalCode::InvalidInput);
        assert!(r.message.contains("strictly positive"));
    }
    let r = exact_quotient_l1(&triangle(), &v(&[1, 1, 0]), Some(&v(&[1, 1])[..])).unwrap_err();
    assert_eq!(r.code, RefusalCode::InvalidInput);
}

#[test]
fn corrupted_d1_breaks_nilpotence() {
    let d0 = d0_matrix(&triangle()).unwrap();
    let mut d1 = d1_matrix(&triangle()).unwrap();
    d1[0][0] = -d1[0][0].clone();
    let composite: Vec<Rat> = (0..3)
        .map(|c| (0..3).fold(rint(0), |a, k| a + &d1[0][k] * &d0[k][c]))
        .collect();
    assert!(composite.iter().any(|x| *x != rint(0)));
}

#[test]
fn empty_and_single_vertex_complexes() {
    let empty = FiniteComplex::new(vec![], vec![]);
    let c = exact_quotient_l1(&empty, &[], None).unwrap();
    assert_eq!(c.value, rint(0));
    let single = FiniteComplex::new(vec![0], vec![]);
    let c = exact_quotient_l1(&single, &[], None).unwrap();
    assert_eq!(c.potential, v(&[0]));
    assert!(verify_quotient_certificate(&c).is_ok());
}

#[test]
fn pipeline_cochain_to_obstruction() {
    let t = triangle();
    assert!(check_nilpotence_d1_d0(&t).unwrap());
    let h = v(&[2, 1, 3]);
    let cert = exact_quotient_l1(&t, &h, None).unwrap();
    assert_eq!(cert.value, rint(0));
    assert_eq!(verify_quotient_certificate(&cert).unwrap(), cert);
    let sig = compute_obstruction_signature(&t, &h, None).unwrap();
    assert_eq!(sig.diagnostic_class, DiagnosticClass::ExactClass);
    assert!(lggr_quotient_verdict(&sig.phi1, &sig.gamma2));
    assert_eq!(edge_sign_gauge_transport(&t, &h, &[1, -1, 1]).unwrap(), v(&[2, -1, 3]));
    let e = |x: &i64, y: &i64| rint(x - y);
    assert_eq!(antisymmetrized_excess(e, &3, &1), rint(4));
}

// Regression cases from the external review of 2026-11-17 (pinned at fd79b734).

#[test]
fn standard_lp_review_artificial_left_in_basis() {
    // min -x0 s.t. -x0 = 0, x0 + x1 = 1: the only feasible point is (0, 1), value 0.
    let costs = v(&[-1, 0]);
    let a = vec![v(&[-1, 0]), v(&[1, 1])];
    let b = v(&[0, 1]);
    let sol = solve_standard_lp(&costs, &a, &b, DEFAULT_MAX_PIVOTS).unwrap();
    assert_eq!(sol.primal, v(&[0, 1]));
    assert_eq!(sol.value, rint(0));
    assert!(verify_standard_lp(&costs, &a, &b, &sol));
}

#[test]
fn standard_lp_review_single_degenerate_row() {
    // min -x0 s.t. -x0 = 0: x0 = 0 is the unique feasible point, not unbounded.
    let costs = v(&[-1]);
    let a = vec![v(&[-1])];
    let b = v(&[0]);
    let sol = solve_standard_lp(&costs, &a, &b, DEFAULT_MAX_PIVOTS).unwrap();
    assert_eq!(sol.primal, v(&[0]));
    assert_eq!(sol.value, rint(0));
}

#[test]
fn standard_lp_review_empty_dimensions() {
    // No variables, one row 0 = 1: infeasible.
    let r = solve_standard_lp(&[], &[vec![]], &v(&[1]), DEFAULT_MAX_PIVOTS).unwrap_err();
    assert_eq!(r.code, RefusalCode::NoRule);
    // No variables, one row 0 = 0: feasible, empty solution.
    let sol = solve_standard_lp(&[], &[vec![]], &v(&[0]), DEFAULT_MAX_PIVOTS).unwrap();
    assert!(sol.primal.is_empty());
    // No rows, min -x0: unbounded.
    let r = solve_standard_lp(&v(&[-1]), &[], &[], DEFAULT_MAX_PIVOTS).unwrap_err();
    assert_eq!(r.code, RefusalCode::Unbounded);
    // No rows, min x0: optimum x0 = 0, with a primal of full length.
    let sol = solve_standard_lp(&v(&[1]), &[], &[], DEFAULT_MAX_PIVOTS).unwrap();
    assert_eq!(sol.primal, v(&[0]));
    assert_eq!(sol.value, rint(0));
    // No variables, no matrix rows, but one rhs entry: invalid dimensions.
    let r = solve_standard_lp(&[], &[], &v(&[0]), DEFAULT_MAX_PIVOTS).unwrap_err();
    assert_eq!(r.code, RefusalCode::InvalidInput);
}

/// Exhaustive sweep: every quotient certificate on small complexes, cochains in
/// {-2..2}^E (triangle, square) and {-1..1}^E (tetrahedron), unit and mixed weights,
/// must verify, and its primal LP point must be feasible. Prints the sum of values so
/// a run before and after a solver change can be compared.
#[test]
fn quotient_certificates_verify_on_small_sweep() {
    let mut failures = Vec::new();
    let mut total = rint(0);
    let mut count = 0usize;
    for (name, cx, lo, hi) in [("triangle", triangle(), -2i64, 2i64), ("square", square(), -2, 2), ("tetrahedron", tetrahedron(), -1, 1)] {
        let n_e = cx.edges.len();
        let span = (hi - lo + 1) as usize;
        let mut idx = vec![0usize; n_e];
        loop {
            let h: Vec<Rat> = idx.iter().map(|&k| rint(lo + k as i64)).collect();
            let mixed: Vec<Rat> = (0..n_e).map(|e| rint(1 + (e as i64 % 2))).collect();
            for w in [None, Some(&mixed[..])] {
                match exact_quotient_l1(&cx, &h, w) {
                    Ok(cert) => {
                        total = &total + &cert.value;
                        count += 1;
                        if verify_quotient_certificate(&cert).is_err() {
                            failures.push(format!("{name} h={h:?} w={}", w.is_some()));
                        }
                    }
                    Err(r) => failures.push(format!("{name} h={h:?} w={} refused {:?}", w.is_some(), r.code)),
                }
            }
            let mut k = 0;
            loop {
                if k == n_e { break; }
                idx[k] += 1;
                if idx[k] < span { break; }
                idx[k] = 0;
                k += 1;
            }
            if k == n_e { break; }
        }
    }
    println!("sweep: {count} certificates, value sum {total}, {} failures", failures.len());
    for f in failures.iter().take(20) { println!("  {f}"); }
    assert!(failures.is_empty(), "{} certificates failed", failures.len());
}
