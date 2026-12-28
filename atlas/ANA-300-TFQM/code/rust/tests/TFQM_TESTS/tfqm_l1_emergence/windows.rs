use std::collections::BTreeSet;

fn l1(x: i32, y: i32) -> i32 {
    x.abs() + y.abs()
}

fn weighted(w1: i32, w2: i32, x: i32, y: i32) -> i32 {
    w1 * x.abs() + w2 * y.abs()
}

fn signed_permutation(swap: bool, negate_x: bool, negate_y: bool, x: i32, y: i32) -> (i32, i32) {
    let x = if negate_x { -x } else { x };
    let y = if negate_y { -y } else { y };
    if swap {
        (y, x)
    } else {
        (x, y)
    }
}

#[test]
fn signed_permutations_preserve_l1_and_act_faithfully_on_one_two() {
    let mut orbit = Vec::new();
    for swap in [false, true] {
        for negate_x in [false, true] {
            for negate_y in [false, true] {
                orbit.push(signed_permutation(swap, negate_x, negate_y, 1, 2));
                for x in -4..=4 {
                    for y in -4..=4 {
                        let (u, v) = signed_permutation(swap, negate_x, negate_y, x, y);
                        assert_eq!(l1(u, v), l1(x, y));
                    }
                }
            }
        }
    }
    assert_eq!(
        orbit,
        [
            (1, 2),
            (1, -2),
            (-1, 2),
            (-1, -2),
            (2, 1),
            (-2, 1),
            (2, -1),
            (-2, -1)
        ]
    );
    let distinct: BTreeSet<_> = orbit.into_iter().collect();
    let lean_orbit = [
        (1, 2),
        (-1, 2),
        (1, -2),
        (-1, -2),
        (2, 1),
        (2, -1),
        (-2, 1),
        (-2, -1),
    ];
    assert_eq!(distinct.len(), 8);
    assert_eq!(distinct, BTreeSet::from(lean_orbit));
}

#[test]
fn coordinate_additivity_and_absolute_homogeneity() {
    for x in -6..=6 {
        for y in -6..=6 {
            assert_eq!(l1(x, 0) + l1(0, y), l1(x, y));
            for k in -5..=5 {
                assert_eq!(l1(k * x, k * y), k.abs() * l1(x, y));
            }
        }
    }
}

#[test]
fn swap_invariance_and_the_unit_axis_weight_criterion() {
    for w1 in 0..=4 {
        for w2 in 0..=4 {
            let invariant = (-3..=3)
                .all(|x| (-3..=3).all(|y| weighted(w1, w2, x, y) == weighted(w1, w2, y, x)));
            assert_eq!(invariant, w1 == w2);
            if w1 == w2 {
                for x in -4..=4 {
                    for y in -4..=4 {
                        assert_eq!(weighted(w1, w2, x, y), w1 * l1(x, y));
                    }
                }
            }
        }
    }
    for w1 in 0..=7 {
        for w2 in 0..=7 {
            assert_eq!(weighted(w1, w2, 1, 0) == weighted(w1, w2, 0, 1), w1 == w2);
        }
    }
    let axis_x = weighted(1, 2, 1, 0);
    let axis_y = weighted(1, 2, 0, 1);
    assert_eq!(axis_x, 1);
    assert_eq!(axis_y, 2);
    assert_ne!(axis_x, axis_y);
}

fn squares(x: i32, y: i32) -> i32 {
    x * x + y * y
}

#[test]
fn equal_squared_lengths_can_have_different_l1_values() {
    assert_eq!(squares(3, 4), 25);
    assert_eq!(squares(5, 0), 25);
    assert_eq!(l1(3, 4), 7);
    assert_eq!(l1(5, 0), 5);
    assert_ne!(l1(3, 4), l1(5, 0));
}

#[test]
fn replica_scaling() {
    for (c, a, b) in [
        (0, 0, 0),
        (1, 3, 4),
        (2, 3, 4),
        (5, 7, 1),
        (8, 9, 2),
        (4, 0, 6),
    ] {
        assert_eq!(c * a + c * b, c * (a + b));
        assert_eq!(squares(c * a, c * b), c * c * squares(a, b));
    }
    let (a, b, c) = (3, 4, 2);
    let sum = a + b;
    let square_sum = squares(a, b);
    let scaled_squares = squares(c * a, c * b);
    assert_eq!(sum, 7);
    assert_eq!(square_sum, 25);
    assert_eq!(squares(5, 0), 25);
    assert_eq!(sum * sum, 49);
    assert_ne!(square_sum, sum * sum);
    assert_eq!(c * sum, 14);
    assert_eq!(scaled_squares, 100);
    assert_eq!(c * square_sum, 50);
    assert_ne!(scaled_squares, c * square_sum);
    assert_eq!(c * c * square_sum, 100);
}
