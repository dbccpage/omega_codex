//! Independent checks for the batch-01 history arithmetic, plus rejected mutations.
use omega_codex_kernels::lggr_recovery::batch01::histories as h;

#[test]
fn telescope_matches_endpoint_on_a_box() {
    for x0 in -3..=3 {
        for x1 in -3..=3 {
            for x2 in -3..=3 {
                assert_eq!(h::two_step(x0, x1, x2), i128::from(x2 - x0));
                for x3 in -3..=3 {
                    assert_eq!(h::three_step(x0, x1, x2, x3), i128::from(x3 - x0));
                    let sum = h::telescope(&[x0, x1, x2, x3]).unwrap();
                    assert_eq!(sum, x3 - x0);
                }
            }
        }
    }
    assert_eq!(h::telescope(&[]), None);
    assert_eq!(h::telescope(&[7]), Some(0));
}

#[test]
fn step_bounds_do_not_give_the_endpoint() {
    let (steps, endpoint) = h::local_steps_endpoint_flags();
    assert!(steps);
    assert!(!endpoint);
    // A mutation that widens the budget removes the separation.
    assert!(h::abs_i64(2 - 0) <= 2);
}

#[test]
fn splice_witness_and_mutated_budget() {
    assert!(h::splice_witness_breaches(2, 2, 3));
    assert!(!h::splice_witness_breaches(2, 2, 4));
    assert!(!h::splice_witness_breaches(2, -2, 3));
    assert!(!h::splice_witness_breaches(2, 2, 0));
}

#[test]
fn unsigned_collision_and_prefix_separation() {
    assert_eq!(h::unsigned_report(&[0, 1, 0]), vec![1, 1]);
    assert_eq!(h::unsigned_report(&[0, 1, 2]), vec![1, 1]);
    assert!(h::endpoint_bounded(1, &[0, 1, 0]));
    assert!(!h::endpoint_bounded(1, &[0, 1, 2]));
    assert!(h::endpoint_bounded(1, &[0, 1, 2, 1]));
    assert!(!h::prefix_bounded(1, &[0, 1, 2, 1]));
    assert!(h::prefix_bounded(1, &[]));
    // Reversing the excursion removes the prefix breach.
    assert!(h::prefix_bounded(1, &[0, 1, 0, 1]));
}

#[test]
fn prefix_breach_survives_extension() {
    let h0 = [0i64, 2];
    assert!(!h::prefix_bounded(1, &h0));
    let mut ext = h0.to_vec();
    ext.extend_from_slice(&[1, 0]);
    assert!(!h::prefix_bounded(1, &ext));
}

#[test]
fn history_arithmetic_handles_integer_endpoints() {
    let (lo, hi) = (i64::MIN, i64::MAX);
    assert_eq!(h::unsigned_report(&[lo, hi]), vec![u64::MAX]);
    assert_eq!(h::two_step(lo, hi, lo), 0);
    assert_eq!(h::telescope(&[lo, hi, lo]), Some(0));
    assert_eq!(h::telescope(&[lo, hi]), None);
    assert!(!h::prefix_bounded(hi, &[lo, hi, lo]));
    assert!(!h::endpoint_bounded(hi, &[lo, hi]));
    assert!(h::splice_witness_breaches(hi, hi, hi));
}
