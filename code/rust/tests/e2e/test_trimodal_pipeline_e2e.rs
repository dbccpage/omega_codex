use omega_codex_kernels::{
    replay_admission_ledger, DirectedEdge, DualCirculationWitness, ExactRat, FiniteComplex2D,
    FourStateTable, LedgerEvent, OrientedTriangle, PrimeTriadResidue,
};
use std::collections::BTreeMap;

#[test]
fn test_end_to_end_genesis_to_obstruction_and_projection_pipeline() {
    // Stage 1: Genesis inscription & retention ledger
    let ledger = vec![
        LedgerEvent::InscribeMark(0),
        LedgerEvent::InscribeMark(1),
        LedgerEvent::InscribeMark(2),
        LedgerEvent::RetainDifference(0, 1),
        LedgerEvent::RetainDifference(1, 2),
        LedgerEvent::RetainDifference(0, 2),
        LedgerEvent::ComposeStep(5),
    ];
    let receipt = replay_admission_ledger(&ledger, 20).unwrap();
    assert!(receipt.accepted);
    assert_eq!(receipt.distinct_marks, 3);
    assert_eq!(receipt.total_cost, 14);

    // Stage 2: Prime triad routing of total ledger cost
    let triad = PrimeTriadResidue::encode(receipt.total_cost as i128);
    assert_eq!(triad.decode_mod30().unwrap(), 14);

    // Stage 3: Simplicial 1-cochain holonomy & dual certificate
    let e01 = DirectedEdge(0, 1);
    let e12 = DirectedEdge(1, 2);
    let e02 = DirectedEdge(0, 2);
    let complex = FiniteComplex2D::new(
        receipt.distinct_marks,
        vec![e01, e12, e02],
        vec![OrientedTriangle(0, 1, 2)],
    )
    .unwrap();

    let mut omega = BTreeMap::new();
    omega.insert(e01, ExactRat::from_int(triad.r2));
    omega.insert(e12, ExactRat::from_int(triad.r3));
    omega.insert(e02, ExactRat::from_int(-triad.r5));

    let weights = BTreeMap::new();
    let f = vec![
        ExactRat::zero(),
        ExactRat::from_int(triad.r2),
        ExactRat::from_int(triad.r2 + triad.r3),
    ];
    let primal = complex.weighted_l1_residual(&omega, &f, &weights).unwrap();

    let mut flow = BTreeMap::new();
    flow.insert(e01, ExactRat::one());
    flow.insert(e12, ExactRat::one());
    flow.insert(e02, ExactRat::from_int(-1));
    let dual = DualCirculationWitness { flow }
        .certify_lower_bound(&complex, &omega, &weights)
        .unwrap();
    assert_eq!(primal, dual);

    // Stage 4: Higher-cell projection annihilates 2-body parity while keeping 1-local marginals
    let table = FourStateTable([
        ExactRat::new(2, 5).unwrap(),
        ExactRat::new(1, 10).unwrap(),
        ExactRat::new(1, 10).unwrap(),
        ExactRat::new(2, 5).unwrap(),
    ]);
    let proj = table.project_one_local();
    assert_eq!(proj.parity_correlator(), ExactRat::zero());
    assert_eq!(proj.total_mass(), ExactRat::one());
}
