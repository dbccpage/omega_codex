use omega_codex_kernels::{
    DirectedEdge, DualCirculationWitness, ExactRat, FiniteComplex2D, OrientedTriangle,
};
use std::collections::BTreeMap;

#[test]
fn test_l1_weak_and_strong_duality_on_frustrated_triangle() {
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
    omega.insert(e01, ExactRat::from_int(1));
    omega.insert(e12, ExactRat::from_int(1));
    omega.insert(e02, ExactRat::from_int(-1));

    let mut weights = BTreeMap::new();
    weights.insert(e01, ExactRat::one());
    weights.insert(e12, ExactRat::one());
    weights.insert(e02, ExactRat::one());

    // Holonomy around (0,1,2) is 1 + 1 - (-1) = 3
    let curv = complex.coboundary_d1(&omega).unwrap();
    assert_eq!(
        curv.get(&OrientedTriangle(0, 1, 2)).copied(),
        Some(ExactRat::from_int(3))
    );

    // Primal potential f = [0, 1, 2] gives d0(f) = (1, 1, 2), residual on e02 is |-1 - 2| = 3
    let f_opt = vec![
        ExactRat::from_int(0),
        ExactRat::from_int(1),
        ExactRat::from_int(2),
    ];
    let primal_cost = complex
        .weighted_l1_residual(&omega, &f_opt, &weights)
        .unwrap();
    assert_eq!(primal_cost, ExactRat::from_int(3));

    // Dual circulation witness z = (+1 on e01, +1 on e12, -1 on e02) is divergence-free and achieves 3
    let mut flow = BTreeMap::new();
    flow.insert(e01, ExactRat::from_int(1));
    flow.insert(e12, ExactRat::from_int(1));
    flow.insert(e02, ExactRat::from_int(-1));
    let dual = DualCirculationWitness { flow };
    let dual_bound = dual.certify_lower_bound(&complex, &omega, &weights).unwrap();

    assert_eq!(primal_cost, dual_bound);
}
