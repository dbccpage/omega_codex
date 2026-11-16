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
    let tolerances = [2i64, 0, 5, 1];
    let field = [2i64, 0, 0, 0];
    assert!(within_tolerances(&field, &tolerances));
    assert_ne!(sum(&field), 0);
    assert!(abs_i64(sum(&field)) <= sum(&tolerances));
    let sharp = tolerances;
    assert!(within_tolerances(&sharp, &tolerances));
    assert_eq!(abs_i64(sum(&sharp)), sum(&tolerances));
    let over = [3i64, 0, 0, 0];
    assert!(!within_tolerances(&over, &tolerances));
}
