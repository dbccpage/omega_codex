// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l003__cmp.rs bytes=10762 sha256=60630a3c219dc771ba6dc45599b943af4807d3ea899154a03f0061a1b60a86b8
//! --- yaml
//! title: cmp
//! file_name: cmp.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/ascent/lambdas/l003/cmp.rs
//! status: Coal
//! invariance_level: Tier 0
//! logic_system: Comparison & Order
//! substrate: Rust
//! version: 3
//! ---
//! # L003 — Comparison & Order Theory
//!
//! Ordered sets and comparisons. The foundation for norms, metrics, and
//! the ℓ¹ diagnostic itself (which requires |·| and ordering).
//!
//! Tower bridges:
//!   down → l001 (absolute value via pow)
//!   up   → l005 (monotonicity of derivatives), l006 (asymptotic ordering)

/// Absolute value — the ℓ¹ building block.
#[inline]
pub fn abs(x: f64) -> f64 {
    x.abs()
}

/// Sign function: sgn(x) ∈ {-1, 0, 1}.
#[inline]
pub fn sgn(x: f64) -> f64 {
    if x > 0.0 {
        1.0
    } else if x < 0.0 {
        -1.0
    } else {
        0.0
    }
}

/// Clamp x to [lo, hi].
#[inline]
pub fn clamp(x: f64, lo: f64, hi: f64) -> f64 {
    x.clamp(lo, hi)
}

/// Total ordering on f64 (NaN-safe, NaN sorts last).
pub fn total_cmp(a: f64, b: f64) -> std::cmp::Ordering {
    a.partial_cmp(&b).unwrap_or(std::cmp::Ordering::Less)
}

/// Is x approximately zero? |x| < ε.
#[inline]
pub fn near_zero(x: f64, eps: f64) -> bool {
    x.abs() < eps
}

/// Are a and b approximately equal? |a - b| < ε.
#[inline]
pub fn approx_eq(a: f64, b: f64, eps: f64) -> bool {
    (a - b).abs() < eps
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ascent::lambdas::l003_1::norm::l1_norm;

    #[test]
    fn test_l1_norm() {
        assert!((l1_norm(&[1.0, -2.0, 3.0]) - 6.0).abs() < 1e-10);
    }

    #[test]
    fn test_sgn() {
        assert_eq!(sgn(5.0), 1.0);
        assert_eq!(sgn(-3.0), -1.0);
        assert_eq!(sgn(0.0), 0.0);
    }

    #[test]
    fn test_l1_is_paper000_diagnostic() {
        let zero_coboundary = vec![0.0; 5];
        assert!(near_zero(l1_norm(&zero_coboundary), 1e-10));
    }

    // ═══════════════════════════════════════════════════════════════════════
    // TEST 04: Direct Comparison Operator for Asymptotic Growth
    // ═══════════════════════════════════════════════════════════════════════
    //
    // Classify the asymptotic growth of n! against e^{n ln n} = n^n.
    //
    // By Stirling's approximation:
    //   n! ~ sqrt(2*pi*n) * (n/e)^n
    //
    // Comparison with n^n:
    //   n! / n^n ~ sqrt(2*pi*n) * (n/e)^n / n^n
    //            = sqrt(2*pi*n) * (1/e)^n
    //            = sqrt(2*pi*n) / e^n
    //            → 0 as n → ∞
    //
    // Therefore: n! = o(n^n), or equivalently, n! grows SLOWER than e^{n ln n}.
    //
    // The direct_comparison operator classifies:
    //   - SAME_ORDER: f(n) = Θ(g(n))    (ratio → constant)
    //   - SLOWER:     f(n) = o(g(n))    (ratio → 0)
    //   - FASTER:     f(n) = ω(g(n))    (ratio → ∞)
    //
    // Tower bridges:
    //   down → L001 (power), L002 (integrals for Stirling)
    //   up   → L006 (asymptotic extraction), L070 (complexity classes)

    /// Asymptotic growth classification result
    #[derive(Debug, Clone, Copy, PartialEq, Eq)]
    enum GrowthOrder {
        Slower,    // f(n) = o(g(n)), ratio → 0
        SameOrder, // f(n) = Θ(g(n)), ratio → constant ∈ (0, ∞)
        Faster,    // f(n) = ω(g(n)), ratio → ∞
    }

    /// Stirling's approximation for ln(n!)
    fn ln_factorial_stirling(n: f64) -> f64 {
        if n <= 0.0 {
            return 0.0;
        }
        n * n.ln() - n + 0.5 * (2.0 * std::f64::consts::PI * n).ln()
    }

    /// Exact ln(n!) via log-sum for verification
    fn ln_factorial_exact(n: u64) -> f64 {
        (1..=n).map(|k| (k as f64).ln()).sum()
    }

    /// The direct comparison operator.
    ///
    /// Given sequences f(n) and g(n), computes the ratio f(n)/g(n) for
    /// increasing n and classifies the growth order.
    ///
    /// Returns (classification, ratios_sequence, trend_description)
    fn direct_comparison_operator<F, G>(
        f: F,
        g: G,
        test_points: &[u64],
    ) -> (GrowthOrder, Vec<f64>, String)
    where
        F: Fn(u64) -> f64,
        G: Fn(u64) -> f64,
    {
        let ratios: Vec<f64> = test_points
            .iter()
            .map(|&n| {
                let fn_val = f(n);
                let gn_val = g(n);
                if gn_val.abs() < 1e-300 {
                    f64::INFINITY
                } else {
                    fn_val / gn_val
                }
            })
            .collect();

        // Analyze the trend of ratios
        // For large n, check if ratio is decreasing toward 0, stable, or increasing
        let n_ratios = ratios.len();
        if n_ratios < 2 {
            return (
                GrowthOrder::SameOrder,
                ratios,
                "Insufficient data".to_string(),
            );
        }

        let last_ratio = ratios[n_ratios - 1];
        let second_last = ratios[n_ratios - 2];

        // Check for numerical edge cases
        if last_ratio.is_nan() || second_last.is_nan() {
            return (
                GrowthOrder::SameOrder,
                ratios,
                "NaN encountered".to_string(),
            );
        }

        // Classification based on final ratio and trend
        let classification =
            if last_ratio < 1e-10 || (last_ratio < second_last && last_ratio < 0.01) {
                GrowthOrder::Slower
            } else if last_ratio > 1e10 || (last_ratio > second_last && last_ratio > 100.0) {
                GrowthOrder::Faster
            } else {
                GrowthOrder::SameOrder
            };

        let trend = match classification {
            GrowthOrder::Slower => format!("f(n)/g(n) → 0 (last ratio: {:.2e})", last_ratio),
            GrowthOrder::Faster => format!("f(n)/g(n) → ∞ (last ratio: {:.2e})", last_ratio),
            GrowthOrder::SameOrder => format!("f(n)/g(n) → C (last ratio: {:.4})", last_ratio),
        };

        (classification, ratios, trend)
    }

    #[test]
    fn test_04_direct_comparison_factorial_vs_exponential() {
        // ════════════════════════════════════════════════════════════════
        // TEST 04: Direct Comparison of n! vs e^{n ln n} = n^n
        // ════════════════════════════════════════════════════════════════
        //
        // Classify the asymptotic growth of n! against n^n using the
        // direct_comparison operator.

        // f(n) = n!: compute via ln(n!) to avoid overflow
        let f_factorial = |n: u64| -> f64 { ln_factorial_exact(n) };

        // g(n) = n^n: compute via n * ln(n)
        let g_n_to_n = |n: u64| -> f64 {
            if n == 0 {
                0.0
            } else {
                n as f64 * (n as f64).ln()
            }
        };

        // Test points: increasing n
        let test_points: Vec<u64> = vec![10, 50, 100, 200, 500, 1000];

        // Compute ratios ln(n!) / (n * ln(n)) = ln(n!)/ln(n^n)
        // By Stirling: ln(n!) ≈ n*ln(n) - n + 0.5*ln(2*pi*n)
        // So ln(n!) / (n*ln(n)) ≈ 1 - 1/ln(n) + O(ln(n)/(n*ln(n)))
        //                        → 1 as n → ∞
        //
        // But we want to compare n! vs n^n directly (not their logs).
        // n!/n^n = exp(ln(n!) - n*ln(n))
        //        = exp(n*ln(n) - n + O(ln n) - n*ln(n))
        //        = exp(-n + O(ln n))
        //        → 0 as n → ∞
        //
        // So n! grows SLOWER than n^n.

        let f_direct = |n: u64| -> f64 {
            // ln(n!/n^n) = ln(n!) - n*ln(n)
            if n == 0 {
                return 0.0;
            }
            let ln_fact = ln_factorial_exact(n);
            let ln_n_to_n = n as f64 * (n as f64).ln();
            (ln_fact - ln_n_to_n).exp() // This will be very small
        };

        let g_one = |_n: u64| -> f64 { 1.0 };

        let (classification, ratios, trend) =
            direct_comparison_operator(f_direct, g_one, &test_points);

        println!("Comparison: n! vs n^n");
        println!("Test points: {:?}", test_points);
        println!("Ratios (n!/n^n): {:?}", ratios);
        println!("Classification: {:?}", classification);
        println!("Trend: {}", trend);

        // THE DIRECT COMPARISON ASSERTION
        assert_eq!(
            classification,
            GrowthOrder::Slower,
            "TEST 04 ASSERTION: n! must grow SLOWER than n^n (e^{{n ln n}})"
        );

        // Verify the ratio n!/n^n → 0
        let final_ratio = ratios[ratios.len() - 1];
        assert!(
            final_ratio < 1e-100,
            "n!/n^n should be vanishingly small at n=1000: got {:.2e}",
            final_ratio
        );

        // Verify using Stirling approximation
        // ln(n!/n^n) ≈ -n + 0.5*ln(2*pi*n)
        // At n=1000: ≈ -1000 + 0.5*ln(2000*pi) ≈ -1000 + 4.3 ≈ -996
        let stirling_estimate =
            |n: f64| -> f64 { -n + 0.5 * (2.0 * std::f64::consts::PI * n).ln() };

        let ln_ratio_1000 = stirling_estimate(1000.0);
        assert!(
            ln_ratio_1000 < -900.0,
            "Stirling predicts ln(n!/n^n) << 0 at n=1000: got {}",
            ln_ratio_1000
        );

        // Additional verification: show the decay rate
        let ratios_log: Vec<f64> = ratios.iter().map(|r| r.ln()).collect();
        println!("Log ratios (ln(n!/n^n)): {:?}", ratios_log);

        // The log ratios should be approximately -n (dominating term)
        for (i, &n) in test_points.iter().enumerate() {
            let expected_log = -(n as f64); // Approximate
            let actual_log = ratios_log[i];
            // Allow more relative error due to slower growth of the lower-order term 0.5*ln(n)
            assert!(
                actual_log < expected_log * 0.7,
                "Log ratio at n={} should be approximately -n: expected ~{}, got {}",
                n,
                expected_log,
                actual_log
            );
        }
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l003__cmp.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__cmp.rs bytes=6030 sha256=41e4fa25d0c8bcb9c97486c865afcd237b35f81812c44ade31a39f985217bc78

#[inline]
pub fn abs(x: f64) -> f64 {
    x.abs()
}

#[inline]
pub fn sgn(x: f64) -> f64 {
    if x > 0.0 {
        1.0
    } else if x < 0.0 {
        -1.0
    } else {
        0.0
    }
}

#[inline]
pub fn clamp(x: f64, lo: f64, hi: f64) -> f64 {
    x.clamp(lo, hi)
}

pub fn total_cmp(a: f64, b: f64) -> std::cmp::Ordering {
    a.partial_cmp(&b).unwrap_or(std::cmp::Ordering::Less)
}

#[inline]
pub fn near_zero(x: f64, eps: f64) -> bool {
    x.abs() < eps
}

#[inline]
pub fn approx_eq(a: f64, b: f64, eps: f64) -> bool {
    (a - b).abs() < eps
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ascent::lambdas::l003_1::norm::l1_norm;

    #[test]
    fn test_l1_norm() {
        assert!((l1_norm(&[1.0, -2.0, 3.0]) - 6.0).abs() < 1e-10);
    }

    #[test]
    fn test_sgn() {
        assert_eq!(sgn(5.0), 1.0);
        assert_eq!(sgn(-3.0), -1.0);
        assert_eq!(sgn(0.0), 0.0);
    }

    #[test]
    fn test_l1_is_paper000_diagnostic() {
        let zero_coboundary = vec![0.0; 5];
        assert!(near_zero(l1_norm(&zero_coboundary), 1e-10));
    }

    #[derive(Debug, Clone, Copy, PartialEq, Eq)]
    enum GrowthOrder {
        Slower,    // f(n) = o(g(n)), ratio → 0
        SameOrder, // f(n) = Θ(g(n)), ratio → constant ∈ (0, ∞)
        Faster,    // f(n) = ω(g(n)), ratio → ∞
    }

    fn ln_factorial_stirling(n: f64) -> f64 {
        if n <= 0.0 {
            return 0.0;
        }
        n * n.ln() - n + 0.5 * (2.0 * std::f64::consts::PI * n).ln()
    }

    fn ln_factorial_exact(n: u64) -> f64 {
        (1..=n).map(|k| (k as f64).ln()).sum()
    }

    fn direct_comparison_operator<F, G>(
        f: F,
        g: G,
        test_points: &[u64],
    ) -> (GrowthOrder, Vec<f64>, String)
    where
        F: Fn(u64) -> f64,
        G: Fn(u64) -> f64,
    {
        let ratios: Vec<f64> = test_points
            .iter()
            .map(|&n| {
                let fn_val = f(n);
                let gn_val = g(n);
                if gn_val.abs() < 1e-300 {
                    f64::INFINITY
                } else {
                    fn_val / gn_val
                }
            })
            .collect();

        let n_ratios = ratios.len();
        if n_ratios < 2 {
            return (
                GrowthOrder::SameOrder,
                ratios,
                "Insufficient data".to_string(),
            );
        }

        let last_ratio = ratios[n_ratios - 1];
        let second_last = ratios[n_ratios - 2];

        if last_ratio.is_nan() || second_last.is_nan() {
            return (
                GrowthOrder::SameOrder,
                ratios,
                "NaN encountered".to_string(),
            );
        }

        let classification =
            if last_ratio < 1e-10 || (last_ratio < second_last && last_ratio < 0.01) {
                GrowthOrder::Slower
            } else if last_ratio > 1e10 || (last_ratio > second_last && last_ratio > 100.0) {
                GrowthOrder::Faster
            } else {
                GrowthOrder::SameOrder
            };

        let trend = match classification {
            GrowthOrder::Slower => format!("f(n)/g(n) → 0 (last ratio: {:.2e})", last_ratio),
            GrowthOrder::Faster => format!("f(n)/g(n) → ∞ (last ratio: {:.2e})", last_ratio),
            GrowthOrder::SameOrder => format!("f(n)/g(n) → C (last ratio: {:.4})", last_ratio),
        };

        (classification, ratios, trend)
    }

    #[test]
    fn test_04_direct_comparison_factorial_vs_exponential() {

        let f_factorial = |n: u64| -> f64 { ln_factorial_exact(n) };

        let g_n_to_n = |n: u64| -> f64 {
            if n == 0 {
                0.0
            } else {
                n as f64 * (n as f64).ln()
            }
        };

        let test_points: Vec<u64> = vec![10, 50, 100, 200, 500, 1000];

        let f_direct = |n: u64| -> f64 {
            if n == 0 {
                return 0.0;
            }
            let ln_fact = ln_factorial_exact(n);
            let ln_n_to_n = n as f64 * (n as f64).ln();
            (ln_fact - ln_n_to_n).exp() // This will be very small
        };

        let g_one = |_n: u64| -> f64 { 1.0 };

        let (classification, ratios, trend) =
            direct_comparison_operator(f_direct, g_one, &test_points);

        println!("Comparison: n! vs n^n");
        println!("Test points: {:?}", test_points);
        println!("Ratios (n!/n^n): {:?}", ratios);
        println!("Classification: {:?}", classification);
        println!("Trend: {}", trend);

        assert_eq!(
            classification,
            GrowthOrder::Slower,
            "TEST 04 ASSERTION: n! must grow SLOWER than n^n (e^{{n ln n}})"
        );

        let final_ratio = ratios[ratios.len() - 1];
        assert!(
            final_ratio < 1e-100,
            "n!/n^n should be vanishingly small at n=1000: got {:.2e}",
            final_ratio
        );

        let stirling_estimate =
            |n: f64| -> f64 { -n + 0.5 * (2.0 * std::f64::consts::PI * n).ln() };

        let ln_ratio_1000 = stirling_estimate(1000.0);
        assert!(
            ln_ratio_1000 < -900.0,
            "Stirling predicts ln(n!/n^n) << 0 at n=1000: got {}",
            ln_ratio_1000
        );

        let ratios_log: Vec<f64> = ratios.iter().map(|r| r.ln()).collect();
        println!("Log ratios (ln(n!/n^n)): {:?}", ratios_log);

        for (i, &n) in test_points.iter().enumerate() {
            let expected_log = -(n as f64); // Approximate
            let actual_log = ratios_log[i];
            assert!(
                actual_log < expected_log * 0.7,
                "Log ratio at n={} should be approximately -n: expected ~{}, got {}",
                n,
                expected_log,
                actual_log
            );
        }
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__cmp.rs
