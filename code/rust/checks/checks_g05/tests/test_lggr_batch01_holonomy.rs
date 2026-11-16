use omega_codex_kernels::lggr_recovery::batch01::holonomy::{
    abs_i64, closed_walk_sums_to_zero, coboundary, sum, within_tolerances,
};

#[test]
fn closed_walk_cancels_and_a_broken_return_does_not() {
    assert!(closed_walk_sums_to_zero(&[0, 3, -1, 4, 0]));
    assert!(closed_walk_sums_to_zero(&[7, 7]));
    assert!(!closed_walk_sums_to_zero(&[0, 3, -1, 4, 1]));
    assert_eq!(sum(&coboundary(&[])), 0);
    assert_eq!(sum(&coboundary(&[5])), 0);
}

#[test]
fn positive_tolerance_field_and_triangle_bound() {
    // Matches positive_tolerances_admit_nonzero_field: length at least 3 and every tolerance > 0.
    let tolerances = [2i64, 1, 5, 1];
    let field = [2i64, 0, 0, 0];
    assert!(tolerances.len() >= 3);
    assert!(tolerances.iter().all(|t| *t > 0));
    assert!(within_tolerances(&field, &tolerances));
    assert_ne!(sum(&field), 0);
    assert!(abs_i64(sum(&field)) <= sum(&tolerances));
    // tolerance_bound_sharp is abs(sum t) = sum t for a nonnegative list, including a zero.
    let sharp = [2i64, 0, 5, 1];
    assert!(sharp.iter().all(|t| *t >= 0));
    assert_eq!(abs_i64(sum(&sharp)), sum(&sharp));
    assert!(!within_tolerances(&[3, 0, 0, 0], &tolerances));
    assert!(!within_tolerances(&[0, 1, 0, 0], &sharp));
}
