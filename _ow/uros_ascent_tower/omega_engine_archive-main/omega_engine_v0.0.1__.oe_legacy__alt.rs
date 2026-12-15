
pub fn alternating_sum(terms: &[f64]) -> f64 {
    terms
        .iter()
        .enumerate()
        .map(|(k, &a)| if k % 2 == 0 { a } else { -a })
        .sum()
}

pub fn leibniz_error_bound(next_term: f64) -> f64 {
    next_term.abs()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_alternating_sum_ln2() {
        let terms: Vec<f64> = (1..=1000).map(|k| 1.0 / k as f64).collect();
        let result = alternating_sum(&terms);
        let ln2 = std::f64::consts::LN_2;
        assert!((result - ln2).abs() < 0.001);
    }

    #[test]
    fn test_sign_from_ontology() {
        use crate::ascent::algebra::lambdas::l004::symmetry::Sign;
        assert_eq!(Sign::Positive.compose(Sign::Negative), Sign::Negative);
        assert_eq!(Sign::Negative.compose(Sign::Negative), Sign::Positive);
    }

    #[derive(Debug)]
    struct LeibnizVerification {
        is_positive: bool,
        is_decreasing: bool,
        limit_is_zero: bool,
        converges: bool,
    }

    fn verify_leibniz_conditions(n_start: u64, n_check: u64) -> LeibnizVerification {
        let is_positive = (n_start..=n_check).all(|n| 1.0 / (n as f64).sqrt() > 0.0);

        let is_decreasing = (n_start..n_check).all(|n| {
            let a_n = 1.0 / (n as f64).sqrt();
            let a_n1 = 1.0 / ((n + 1) as f64).sqrt();
            a_n1 < a_n
        });

        let a_large = 1.0 / (n_check as f64).sqrt();
        let limit_is_zero = a_large < 0.1; // Should be small for large n_check

        let converges = is_positive && is_decreasing && limit_is_zero;

        LeibnizVerification {
            is_positive,
            is_decreasing,
            limit_is_zero,
            converges,
        }
    }

    fn alternating_sqrt_partial_sum(n: u64) -> f64 {
        (1..=n)
            .map(|k| {
                let sign = if k % 2 == 0 { 1.0 } else { -1.0 };
                sign / (k as f64).sqrt()
            })
            .sum()
    }

    fn leibniz_strict_error_bound(n: u64) -> f64 {
        1.0 / ((n + 1) as f64).sqrt()
    }

    #[test]
    fn test_05_alternating_series_leibniz_criterion() {

        let verification = verify_leibniz_conditions(1, 10000);

        println!("Leibniz Verification for a_n = 1/sqrt(n):");
        println!("  Positive: {}", verification.is_positive);
        println!("  Decreasing: {}", verification.is_decreasing);
        println!("  Limit zero: {}", verification.limit_is_zero);
        println!("  Converges: {}", verification.converges);

        assert!(verification.is_positive, "a_n must be positive");
        assert!(verification.is_decreasing, "a_n must be decreasing");
        assert!(verification.limit_is_zero, "lim a_n must be 0");
        assert!(verification.converges, "Series must converge by Leibniz");

        let s_50 = alternating_sqrt_partial_sum(50);
        let s_100 = alternating_sqrt_partial_sum(100);
        let s_500 = alternating_sqrt_partial_sum(500);
        let s_1000 = alternating_sqrt_partial_sum(1000);

        println!("\nPartial sums:");
        println!("  S_50  = {:.6}", s_50);
        println!("  S_100 = {:.6}", s_100);
        println!("  S_500 = {:.6}", s_500);
        println!("  S_1000 = {:.6}", s_1000);

        let diff_50_100 = (s_100 - s_50).abs();
        let diff_100_500 = (s_500 - s_100).abs();
        let diff_500_1000 = (s_1000 - s_500).abs();

        assert!(
            diff_500_1000 < diff_100_500,
            "Partial sums should converge: diff(500,1000)={} should < diff(100,500)={}",
            diff_500_1000,
            diff_100_500
        );

        let error_bound_100 = leibniz_strict_error_bound(100);
        let expected_bound = 1.0 / 101.0_f64.sqrt();

        println!("\n100th Error Bound:");
        println!(
            "  |S - S_100| ≤ a_101 = 1/sqrt(101) = {:.6}",
            expected_bound
        );
        println!("  Computed bound: {:.6}", error_bound_100);

        assert!(
            (error_bound_100 - expected_bound).abs() < 1e-10,
            "TEST 05 ASSERTION: 100th error bound must equal 1/sqrt(101)"
        );

        let s_10000 = alternating_sqrt_partial_sum(10000);

        let actual_error = (s_10000 - s_100).abs();

        println!("\nError verification:");
        println!("  S_10000 (estimate of limit) = {:.6}", s_10000);
        println!("  Actual error |S_10000 - S_100| = {:.6}", actual_error);
        println!("  Leibniz bound = {:.6}", error_bound_100);

        assert!(
            actual_error < error_bound_100,
            "Actual error ({}) must be less than Leibniz bound ({})",
            actual_error,
            error_bound_100
        );

        let strict_bound = 1.0 / 101.0_f64.sqrt();
        assert!(
            (error_bound_100 - strict_bound).abs() < 1e-12,
            "TEST 05 FINAL ASSERTION: Strict upper bound on 100th error = 1/sqrt(101) = {:.10}",
            strict_bound
        );

        println!("\nFINAL RESULT:");
        println!(
            "  Strict upper bound on 100th error term = {:.10}",
            strict_bound
        );
        println!("  ≈ {:.6}", strict_bound);
    }
}
