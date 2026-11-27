//! Checks for DER-11040 (`WitnessedDifference.DisjointAdditiveGauge`, Rust module
//! `omega_codex_kernels::spine::information::disjoint_additive_gauge`).
//!
//! What is compared with what, on vectors of length 2 and 3 with entries in `-3..=3`:
//! - for five gauges, the two properties (additive on disjoint supports, homogeneous on each
//!   axis) against "equal to the weighted L1 whose weights are the gauges of the unit vectors"
//!   (Lean `disjoint_additive_is_weighted_l1`): every gauge with both properties is that
//!   weighted L1 on the whole box;
//! - the gauge with weights 1, 2, 5 has both properties and differs from the unweighted L1
//!   (Lean `weighted_has_both_properties`, `weighted_is_not_l1`);
//! - the sum of squares is additive and not homogeneous; the largest absolute entry and the
//!   absolute value of the sum are homogeneous on each axis and not additive. So each property
//!   is needed. The first two of these are the gauges TFQ-0357 already separates.
//!
//! The box is finite. The statement for every integer vector of finite support is the Lean
//! module.

use omega_codex_kernels::spine::information::disjoint_additive_gauge::{
    abs_of_sum, axis_homogeneous_on_box, axis_weights, box_vectors, disjoint_additive_on_box, l1, l2_squared, max_abs,
    single, weighted_125, weighted_l1, Gauge,
};

const BOUND: i64 = 3;

fn gauges() -> Vec<(&'static str, Gauge, bool, bool)> {
    // name, gauge, additive on disjoint supports, homogeneous on each axis
    vec![
        ("l1", l1 as Gauge, true, true),
        ("weighted_125", weighted_125 as Gauge, true, true),
        ("l2_squared", l2_squared as Gauge, true, false),
        ("max_abs", max_abs as Gauge, false, true),
        ("abs_of_sum", abs_of_sum as Gauge, false, true),
    ]
}

#[test]
fn the_two_properties_of_each_gauge() {
    for n in [2usize, 3] {
        for (name, f, additive, homogeneous) in gauges() {
            assert_eq!(disjoint_additive_on_box(f, n, BOUND), additive, "{name} additive, n = {n}");
            assert_eq!(axis_homogeneous_on_box(f, n, BOUND), homogeneous, "{name} homogeneous, n = {n}");
        }
    }
}

#[test]
fn both_properties_give_the_weighted_l1_of_the_unit_vectors() {
    for n in [2usize, 3] {
        for (name, f, additive, homogeneous) in gauges() {
            let w = axis_weights(f, n);
            let is_weighted_l1 = box_vectors(n, BOUND).iter().all(|x| f(x) == weighted_l1(&w, x));
            if additive && homogeneous {
                assert!(is_weighted_l1, "{name}, n = {n}");
            } else {
                // Each of the three other gauges differs from its own weighted L1 somewhere.
                assert!(!is_weighted_l1, "{name}, n = {n}");
            }
        }
    }
}

#[test]
fn the_weighted_gauge_is_not_the_unweighted_l1() {
    assert_eq!(axis_weights(weighted_125, 3), vec![1, 2, 5]);
    assert_eq!(axis_weights(l1, 3), vec![1, 1, 1]);
    let e1 = single(2, 1, 1);
    assert_eq!((weighted_125(&e1), l1(&e1)), (2, 1));
    // With equal unit gauges the weighted L1 is a multiple of L1.
    for x in box_vectors(3, BOUND) {
        assert_eq!(weighted_l1(&[4, 4, 4], &x), 4 * l1(&x));
    }
}

#[test]
fn witnesses_for_the_failing_properties() {
    // Sum of squares: 2 on an axis gives 4, not 2.
    assert_eq!(l2_squared(&single(2, 0, 2)), 4);
    assert_eq!(2 * l2_squared(&single(2, 0, 1)), 2);
    // Largest entry: (1,0) and (0,1) are disjoint, the sum has gauge 1, not 2.
    assert_eq!(max_abs(&[1, 1]), 1);
    assert_eq!(max_abs(&[1, 0]) + max_abs(&[0, 1]), 2);
    // Absolute value of the sum: (1,0) and (0,-1) are disjoint, the sum has gauge 0, not 2.
    assert_eq!(abs_of_sum(&[1, -1]), 0);
    assert_eq!(abs_of_sum(&[1, 0]) + abs_of_sum(&[0, -1]), 2);
}
