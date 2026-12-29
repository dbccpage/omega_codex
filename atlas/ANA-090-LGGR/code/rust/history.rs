//! Unsigned and signed step reports, and every-prefix displacement checks.
//!
//! AuthorityEffect: None. These functions do not grant authority.

/// Absolute consecutive steps. Subtraction is in `i128` before `abs`.
pub fn unsigned_report(xs: &[i64]) -> Vec<i128> {
    xs.windows(2)
        .map(|w| (i128::from(w[1]) - i128::from(w[0])).abs())
        .collect()
}

/// Signed consecutive steps. Subtraction is in `i128`.
pub fn signed_report(xs: &[i64]) -> Vec<i128> {
    xs.windows(2)
        .map(|w| i128::from(w[1]) - i128::from(w[0]))
        .collect()
}

/// Every absolute displacement from the first state is within `total_bound`.
///
/// The bound and each displacement are widened to `i128` before comparison.
/// A negative bound is false. An empty history is true when the bound is nonnegative.
pub fn every_prefix_ok(xs: &[i64], total_bound: i64) -> bool {
    if total_bound < 0 {
        return false;
    }
    let bound = i128::from(total_bound);
    let Some(&first) = xs.first() else {
        return true;
    };
    let origin = i128::from(first);
    xs.iter()
        .all(|&state| (i128::from(state) - origin).abs() <= bound)
}

#[cfg(test)]
mod tests {
    #[test]
    fn unsigned_report_010_and_012_are_1_1() {
        assert_eq!(super::unsigned_report(&[0, 1, 0]), [1_i128, 1]);
        assert_eq!(super::unsigned_report(&[0, 1, 2]), [1_i128, 1]);
        assert_eq!(
            super::unsigned_report(&[i64::MIN, i64::MAX]),
            [i128::from(u64::MAX)]
        );
        assert_eq!(super::unsigned_report(&[]), [0_i128; 0]);
        assert_eq!(super::unsigned_report(&[0]), [0_i128; 0]);
    }

    #[test]
    fn signed_report_010_is_1_neg1_and_012_is_1_1() {
        assert_eq!(super::signed_report(&[0, 1, 0]), [1_i128, -1]);
        assert_eq!(super::signed_report(&[0, 1, 2]), [1_i128, 1]);
        assert_eq!(
            super::signed_report(&[i64::MAX, i64::MIN]),
            [-i128::from(u64::MAX)]
        );
        assert_eq!(super::signed_report(&[]), [0_i128; 0]);
        assert_eq!(super::signed_report(&[0]), [0_i128; 0]);
    }

    #[test]
    fn every_prefix_ok_0121_bound_1_false_and_0123_bound_3_true() {
        assert_eq!(super::every_prefix_ok(&[0, 1, 2, 1], 1), false);
        assert_eq!(super::every_prefix_ok(&[0, 1, 2, 3], 3), true);
        assert_eq!(
            super::every_prefix_ok(&[i64::MIN, i64::MAX], i64::MAX),
            false
        );
        assert_eq!(super::every_prefix_ok(&[0, 1], -1), false);
        assert_eq!(super::every_prefix_ok(&[], -1), false);
        assert_eq!(super::every_prefix_ok(&[], 0), true);
    }
}
