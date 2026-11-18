use omega_codex_kernels::{
    replay_admission_ledger, DirectedEdge, ExactRat, FiniteComplex2D,
    FourStateTable, LedgerEvent, OrientedTriangle, PrimeTriadResidue,
};

#[test]
fn test_exact_rat_reduction_and_arithmetic() {
    let a = ExactRat::new(6, -8).unwrap();
    assert_eq!(a.num(), -3);
    assert_eq!(a.den(), 4);

    let b = ExactRat::new(1, 2).unwrap();
    let sum = a.add(b);
    assert_eq!(sum, ExactRat::new(-1, 4).unwrap());

    let prod = a.mul(b);
    assert_eq!(prod, ExactRat::new(-3, 8).unwrap());

    assert!(ExactRat::new(1, 0).is_err());
    assert!(a.div(ExactRat::zero()).is_err());
}

#[test]
fn test_coboundary_exactness_d1_d0_is_zero() {
    let edges = vec![
        DirectedEdge(0, 1),
        DirectedEdge(1, 2),
        DirectedEdge(0, 2),
    ];
    let triangles = vec![OrientedTriangle(0, 1, 2)];
    let complex = FiniteComplex2D::new(3, edges, triangles).unwrap();

    let f = vec![
        ExactRat::from_int(5),
        ExactRat::from_int(-2),
        ExactRat::from_int(11),
    ];
    let d0f = complex.coboundary_d0(&f).unwrap();
    let d1d0f = complex.coboundary_d1(&d0f).unwrap();
    assert_eq!(
        d1d0f.get(&OrientedTriangle(0, 1, 2)).copied(),
        Some(ExactRat::zero())
    );
}

#[test]
fn test_higher_cell_projection_idempotence_and_marginal_preservation() {
    let p = FourStateTable([
        ExactRat::new(3, 8).unwrap(),
        ExactRat::new(1, 8).unwrap(),
        ExactRat::new(1, 8).unwrap(),
        ExactRat::new(3, 8).unwrap(),
    ]);
    let p1 = p.project_one_local();
    let p2 = p1.project_one_local();

    assert_eq!(p1, p2);
    assert_eq!(p1.total_mass(), p.total_mass());
    assert_eq!(p1.marginal_x(), p.marginal_x());
    assert_eq!(p1.marginal_y(), p.marginal_y());
    assert_eq!(p1.parity_correlator(), ExactRat::zero());
}

#[test]
fn test_prime_triad_router_bijection_mod_30() {
    for x in 0..30 {
        let triad = PrimeTriadResidue::encode(x);
        let recovered = triad.decode_mod30().unwrap();
        assert_eq!(recovered, x);
    }
}

#[test]
fn test_multi_ledger_replay_acceptance_and_budget() {
    let events = vec![
        LedgerEvent::InscribeMark(1),
        LedgerEvent::InscribeMark(2),
        LedgerEvent::RetainDifference(1, 2),
        LedgerEvent::ComposeStep(3),
    ];
    let rec = replay_admission_ledger(&events, 10).unwrap();
    assert!(rec.accepted);
    assert_eq!(rec.distinct_marks, 2);
    assert_eq!(rec.retention_cost, 4);
    assert_eq!(rec.composition_cost, 3);
    assert_eq!(rec.total_cost, 7);
}

#[test]
fn test_exact_rat_256bit_comparison_and_overflow_guards() {
    let m = ExactRat::new(i128::MAX, 1).unwrap();
    let half = ExactRat::new(1, 2).unwrap();
    let neg_m = ExactRat::new(-i128::MAX, 1).unwrap();
    let neg_half = ExactRat::new(-1, 2).unwrap();

    assert!(m > half);
    assert!(half < m);
    assert!(neg_m < neg_half);
    assert!(neg_half > neg_m);

    assert!(ExactRat::new(i128::MIN, 1).is_err());
    assert!(ExactRat::new(1, i128::MIN).is_err());
    assert!(m.checked_add(ExactRat::one()).is_err());
    let min_int = ExactRat::from_int(i128::MIN);
    assert!(min_int.checked_add(ExactRat::one()).is_err());
    assert!(min_int.checked_sub(ExactRat::one()).is_err());
    assert!(min_int.checked_mul(ExactRat::one()).is_err());
    assert!(min_int.checked_div(ExactRat::one()).is_err());
    assert!(min_int.checked_abs().is_err());

    let overflow_trace = [
        LedgerEvent::InscribeMark(1),
        LedgerEvent::ComposeStep(u64::MAX),
    ];
    assert!(replay_admission_ledger(&overflow_trace, 0).is_err());
}


/// Review of 2026-11-17, finding 6: with private fields every ExactRat is reduced with a
/// positive denominator, so derived equality and hashing agree with the cross-multiplied order.
#[test]
fn test_exact_rat_equality_agrees_with_order() {
    use std::cmp::Ordering;
    use std::collections::HashSet;
    let half = ExactRat::new(1, 2).unwrap();
    let two_quarters = ExactRat::new(2, 4).unwrap();
    let neg = ExactRat::new(-1, -2).unwrap();
    assert_eq!(half, two_quarters);
    assert_eq!(half, neg);
    assert_eq!(half.cmp(&two_quarters), Ordering::Equal);
    assert_eq!((two_quarters.num(), two_quarters.den()), (1, 2));
    let set: HashSet<ExactRat> = [half, two_quarters, neg].into_iter().collect();
    assert_eq!(set.len(), 1);
    assert!(ExactRat::new(1, 0).is_err());
    assert_eq!(ExactRat::new(3, -6).unwrap().den(), 2);
    const C: ExactRat = ExactRat::new_reduced(1, 1_000_000_000_000);
    assert_eq!(C, ExactRat::new(2, 2_000_000_000_000).unwrap());
}

#[test]
#[should_panic(expected = "lowest terms")]
fn test_exact_rat_new_reduced_refuses_unreduced() {
    let _ = ExactRat::new_reduced(2, 4);
}
