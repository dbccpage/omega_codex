use omega_codex_kernels::lggr_recovery::batch01::cochains::{
    chord_circulation, fiber_costs, open_chain_residual, repair_l1,
};

#[test]
fn triangle_repair_is_one_and_at_least_one() {
    assert_eq!(repair_l1(1, 1, 1, 0, 1, 2), 1);
    for x0 in -2..=2 {
        for x1 in -2..=2 {
            for x2 in -2..=2 {
                assert!(repair_l1(1, 1, 1, x0, x1, x2) >= 1);
            }
        }
    }
}

#[test]
fn chord_circulation_and_open_chain() {
    assert_eq!(chord_circulation(1, 1, 1), 1);
    assert_ne!(chord_circulation(1, 1, 0), 0);
    assert_eq!(chord_circulation(4, -1, 3), 0);
    for h1 in -3..=3 {
        for h2 in -3..=3 {
            assert_eq!(open_chain_residual(h1, h2), 0);
        }
    }
}

#[test]
fn two_point_fiber_meets_the_gap() {
    let (a, b, m) = (0i64, 4, 2);
    assert_eq!(a + b, 2 * m);
    for z in -2..=6 {
        let (path, twice_far) = fiber_costs(a, b, z);
        assert!(path >= b - a);
        assert!(twice_far >= b - a);
    }
    assert_eq!(fiber_costs(a, b, m).0, b - a);
    let outside = fiber_costs(a, b, b + 1).0;
    assert!(outside > b - a);
}
