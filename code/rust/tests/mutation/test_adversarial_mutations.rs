use omega_codex_kernels::{
    replay_admission_ledger, DirectedEdge, DualCirculationWitness, ExactRat, FiniteComplex2D,
    LedgerEvent, OrientedTriangle, PrimeTriadResidue,
};
use std::collections::BTreeMap;

#[test]
fn test_adversarial_mutations_refused_fail_closed() {
    // Mutation 1: Empty complex or self-loop edge must fail closed
    assert!(FiniteComplex2D::new(0, vec![], vec![]).is_err());
    assert!(FiniteComplex2D::new(2, vec![DirectedEdge(1, 1)], vec![]).is_err());
    assert!(FiniteComplex2D::new(
        3,
        vec![DirectedEdge(0, 1)],
        vec![OrientedTriangle(0, 1, 2)]
    )
    .is_err());

    // Mutation 2: Non-divergence-free dual witness or over-capacity flow must fail closed
    let e01 = DirectedEdge(0, 1);
    let e12 = DirectedEdge(1, 2);
    let e02 = DirectedEdge(0, 2);
    let complex = FiniteComplex2D::new(
        3,
        vec![e01, e12, e02],
        vec![OrientedTriangle(0, 1, 2)],
    )
    .unwrap();
    let mut omega = BTreeMap::new();
    omega.insert(e01, ExactRat::one());
    omega.insert(e12, ExactRat::one());
    omega.insert(e02, ExactRat::one());
    let weights = BTreeMap::new();

    let mut broken_div_flow = BTreeMap::new();
    broken_div_flow.insert(e01, ExactRat::one());
    assert!(DualCirculationWitness {
        flow: broken_div_flow
    }
    .certify_lower_bound(&complex, &omega, &weights)
    .is_err());

    let mut over_cap_flow = BTreeMap::new();
    over_cap_flow.insert(e01, ExactRat::from_int(2));
    over_cap_flow.insert(e12, ExactRat::from_int(2));
    over_cap_flow.insert(e02, ExactRat::from_int(-2));
    assert!(DualCirculationWitness {
        flow: over_cap_flow
    }
    .certify_lower_bound(&complex, &omega, &weights)
    .is_err());

    // Mutation 3: Out-of-range Prime Triad residue must fail closed
    let bad_triad = PrimeTriadResidue {
        r2: 2,
        r3: 0,
        r5: 0,
    };
    assert!(bad_triad.decode_mod30().is_err());

    // Mutation 4: Ledger reflexive difference, unadmitted mark, or zero-weight step must fail closed
    assert!(replay_admission_ledger(&[], 10).is_err());
    assert!(replay_admission_ledger(
        &[LedgerEvent::InscribeMark(1), LedgerEvent::RetainDifference(1, 1)],
        10
    )
    .is_err());
    assert!(replay_admission_ledger(
        &[LedgerEvent::InscribeMark(1), LedgerEvent::RetainDifference(1, 99)],
        10
    )
    .is_err());
    assert!(replay_admission_ledger(
        &[LedgerEvent::InscribeMark(1), LedgerEvent::ComposeStep(0)],
        10
    )
    .is_err());

    // Mutation 5: Finding 4 — i128::MAX flow on triangle against capacity 1/2 must be rejected in debug & release
    let max_flow_val = ExactRat::new(i128::MAX, 1).unwrap();
    let neg_max_flow_val = ExactRat::new(-i128::MAX, 1).unwrap();
    let half_cap = ExactRat::new(1, 2).unwrap();
    assert!(max_flow_val > half_cap);
    assert!(neg_max_flow_val.checked_abs().unwrap() > half_cap);

    let mut half_weights = BTreeMap::new();
    half_weights.insert(e01, half_cap);
    half_weights.insert(e12, half_cap);
    half_weights.insert(e02, half_cap);

    let mut max_triangle_flow = BTreeMap::new();
    max_triangle_flow.insert(e01, max_flow_val);
    max_triangle_flow.insert(e12, max_flow_val);
    max_triangle_flow.insert(e02, neg_max_flow_val);

    assert!(DualCirculationWitness {
        flow: max_triangle_flow
    }
    .certify_lower_bound(&complex, &omega, &half_weights)
    .is_err());

    // Mutation 6: Finding 4 — [InscribeMark(1), ComposeStep(u64::MAX)] with budget 0 must be rejected in debug & release
    assert!(replay_admission_ledger(
        &[
            LedgerEvent::InscribeMark(1),
            LedgerEvent::ComposeStep(u64::MAX)
        ],
        0
    )
    .is_err());
}

