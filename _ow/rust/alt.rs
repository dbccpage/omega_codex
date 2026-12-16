// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l004__alt.rs bytes=9425 sha256=74d2eeeab08ac2690d5a5584e9173cc48041700a31cbe762190a717cb3bf3cd2
//! --- yaml
//! title: alt
//! file_name: alt.rs
//! status: Coal
//! invariance_level: Tier 0
//! logic_system: Alternating Series
//! substrate: Rust
//! version: 4
//! ---
//! # L004 — Alternating Series
//!
//! Alternating series operators: Σ(-1)ᵏaₖ and the Leibniz error bound.
//! These are composable functors on sequences (operators, not type defs).
//!
//! **Type definitions (Sign, Z₂)** live in `l004/symmetry.rs`.
//!
//! Tower bridges:
//!   down → l001 (powers with alternating sign: (-1)ⁿ), l003 (|·| for error bounds)
//!   up   → l097/meron_cluster (sign cancellation), l165 (Z₂ cocycles)

/// Partial sum of alternating series: Σ_{k=0}^{n} (-1)ᵏ aₖ.
/// `terms[k]` must be non-negative and decreasing to 0 for convergence.
pub fn alternating_sum(terms: &[f64]) -> f64 {
    terms
        .iter()
        .enumerate()
        .map(|(k, &a)| if k % 2 == 0 { a } else { -a })
        .sum()
}

/// Leibniz error bound: if series converges, |error| ≤ |aₙ₊₁|.
pub fn leibniz_error_bound(next_term: f64) -> f64 {
    next_term.abs()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_alternating_sum_ln2() {
        // ln(2) = 1 - 1/2 + 1/3 - 1/4 + ... (slow convergence, 1000 terms)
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

    // ═══════════════════════════════════════════════════════════════════════
    // TEST 05: Alternating Series Leibniz Criterion for Σ (-1)^n / sqrt(n)
    // ═══════════════════════════════════════════════════════════════════════
    //
    // The Leibniz criterion states:
    //   If {a_n} is positive, decreasing, and lim a_n = 0, then
    //   Σ (-1)^n a_n converges.
    //
    // Moreover, the error after n terms is bounded:
    //   |S - S_n| ≤ a_{n+1}
    //
    // For a_n = 1/sqrt(n):
    //   - a_n > 0 for all n ≥ 1                    (positive)
    //   - a_{n+1} = 1/sqrt(n+1) < 1/sqrt(n) = a_n  (decreasing)
    //   - lim_{n→∞} 1/sqrt(n) = 0                  (limit zero)
    //
    // Therefore Σ_{n=1}^{∞} (-1)^n / sqrt(n) CONVERGES.
    //
    // The strict upper bound on the 100th error term is a_{101} = 1/sqrt(101).
    //
    // Tower bridges:
    //   down → L001 (power for sqrt), L003 (comparison for decrease)
    //   up   → L097 (meron cluster sign cancellation), L165 (Z₂ cocycles)

    /// Verify the three conditions of the Leibniz criterion for a sequence.
    #[derive(Debug)]
    struct LeibnizVerification {
        is_positive: bool,
        is_decreasing: bool,
        limit_is_zero: bool,
        converges: bool,
    }

    /// Check Leibniz conditions for a_n = 1/sqrt(n) starting at n_start.
    fn verify_leibniz_conditions(n_start: u64, n_check: u64) -> LeibnizVerification {
        // Condition 1: a_n > 0 for all n
        let is_positive = (n_start..=n_check).all(|n| 1.0 / (n as f64).sqrt() > 0.0);

        // Condition 2: a_{n+1} < a_n for all n (decreasing)
        let is_decreasing = (n_start..n_check).all(|n| {
            let a_n = 1.0 / (n as f64).sqrt();
            let a_n1 = 1.0 / ((n + 1) as f64).sqrt();
            a_n1 < a_n
        });

        // Condition 3: lim a_n = 0
        // We verify this by checking that a_n decreases sufficiently at large n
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

    /// Compute the partial sum S_n = Σ_{k=1}^{n} (-1)^k / sqrt(k)
    fn alternating_sqrt_partial_sum(n: u64) -> f64 {
        (1..=n)
            .map(|k| {
                let sign = if k % 2 == 0 { 1.0 } else { -1.0 };
                sign / (k as f64).sqrt()
            })
            .sum()
    }

    /// The Leibniz error bound: |S - S_n| ≤ a_{n+1}
    fn leibniz_strict_error_bound(n: u64) -> f64 {
        1.0 / ((n + 1) as f64).sqrt()
    }

    #[test]
    fn test_05_alternating_series_leibniz_criterion() {
        // ════════════════════════════════════════════════════════════════
        // TEST 05: Leibniz Criterion for Σ (-1)^n / sqrt(n)
        // ════════════════════════════════════════════════════════════════
        //
        // Evaluate the Leibniz criterion and compute the strict upper bound
        // on the 100th error term.

        // Part 1: Verify Leibniz conditions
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

        // Part 2: Compute partial sums and verify convergence
        let s_50 = alternating_sqrt_partial_sum(50);
        let s_100 = alternating_sqrt_partial_sum(100);
        let s_500 = alternating_sqrt_partial_sum(500);
        let s_1000 = alternating_sqrt_partial_sum(1000);

        println!("\nPartial sums:");
        println!("  S_50  = {:.6}", s_50);
        println!("  S_100 = {:.6}", s_100);
        println!("  S_500 = {:.6}", s_500);
        println!("  S_1000 = {:.6}", s_1000);

        // The partial sums should converge (oscillate around the limit)
        // S_100 and S_500 should be closer to each other than S_50 and S_100
        let diff_50_100 = (s_100 - s_50).abs();
        let diff_100_500 = (s_500 - s_100).abs();
        let diff_500_1000 = (s_1000 - s_500).abs();

        assert!(
            diff_500_1000 < diff_100_500,
            "Partial sums should converge: diff(500,1000)={} should < diff(100,500)={}",
            diff_500_1000,
            diff_100_500
        );

        // Part 3: Compute the strict upper bound on the 100th error term
        let error_bound_100 = leibniz_strict_error_bound(100);
        let expected_bound = 1.0 / 101.0_f64.sqrt();

        println!("\n100th Error Bound:");
        println!(
            "  |S - S_100| ≤ a_101 = 1/sqrt(101) = {:.6}",
            expected_bound
        );
        println!("  Computed bound: {:.6}", error_bound_100);

        // THE LEIBNIZ ERROR BOUND ASSERTION
        assert!(
            (error_bound_100 - expected_bound).abs() < 1e-10,
            "TEST 05 ASSERTION: 100th error bound must equal 1/sqrt(101)"
        );

        // Part 4: Verify the error bound is actually valid
        // Estimate the true limit by computing many terms
        let s_10000 = alternating_sqrt_partial_sum(10000);

        // The actual error at n=100 should be less than the bound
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

        // Part 5: The definitive Leibniz criterion assertion
        // The series Σ (-1)^n / sqrt(n) converges with error bound 1/sqrt(n+1)
        let strict_bound = 1.0 / 101.0_f64.sqrt();
        assert!(
            (error_bound_100 - strict_bound).abs() < 1e-12,
            "TEST 05 FINAL ASSERTION: Strict upper bound on 100th error = 1/sqrt(101) = {:.10}",
            strict_bound
        );

        // Numerical value of the bound
        println!("\nFINAL RESULT:");
        println!(
            "  Strict upper bound on 100th error term = {:.10}",
            strict_bound
        );
        println!("  ≈ {:.6}", strict_bound);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l004__alt.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__alt.rs bytes=5283 sha256=4b9fae1c5059055ce5abc1d9624676c0f71d8b53c568261a238e80c6618ec206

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
// --- end source: omega_engine_v0.0.1__.oe_legacy__alt.rs
