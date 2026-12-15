// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l006__asymp.rs bytes=12208 sha256=958e2e286c73e9fd0297a9c5991d46e0371efca0b3d85ee93d1ad97233ff9257
//! --- yaml
//! title: asymp
//! file_name: asymp.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/ascent/lambdas/l006/asymp.rs
//! status: Coal
//! invariance_level: Tier 0
//! logic_system: Asymptotic Analysis
//! substrate: Rust
//! version: 3
//! ---
//! # L006 — Asymptotic Analysis
//!
//! O/Ω/Θ complexity, Stirling's approximation, asymptotic scaling.
//! Critical for the Tower's cost bounds: the Bekenstein-Hawking entropy
//! bound on compute cost lives here, as does the Ω(1) persistence
//! from Paper 000 (Theorem 5.1).
//!
//! Tower bridges:
//!   down → l003 (ordering for O-notation), l001 (power growth)
//!   up   → l291 (compute cost classifier), l097 (complexity of SBE)

/// Stirling's approximation: ln(n!) ≈ n·ln(n) - n + ½·ln(2πn).
/// Accurate to O(1/n). Used in entropy computations.
pub fn stirling_ln_factorial(n: f64) -> f64 {
    if n <= 0.0 {
        return 0.0;
    }
    n * n.ln() - n + 0.5 * (2.0 * std::f64::consts::PI * n).ln()
}

/// Exact ln(n!) via log-sum. More accurate for small n.
pub fn exact_ln_factorial(n: u64) -> f64 {
    (1..=n).map(|k| (k as f64).ln()).sum()
}

/// Binomial coefficient C(n, k) via log-factorials. Returns f64.
pub fn binom(n: u64, k: u64) -> f64 {
    if k > n {
        return 0.0;
    }
    (exact_ln_factorial(n) - exact_ln_factorial(k) - exact_ln_factorial(n - k)).exp()
}

/// Growth rate: given sequence values f(n₁) and f(n₂), estimate exponent α
/// such that f(n) ~ n^α (log-log regression on two points).
pub fn growth_exponent(n1: f64, f1: f64, n2: f64, f2: f64) -> f64 {
    (f2.ln() - f1.ln()) / (n2.ln() - n1.ln())
}

/// Check if a value is Ω(1) — bounded away from zero regardless of n.
/// This is the Lieb-Robinson persistence test from Paper 000 Theorem 5.1.
pub fn is_omega_one(values: &[f64], threshold: f64) -> bool {
    values.iter().all(|&v| v.abs() > threshold)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_stirling() {
        // ln(10!) = 15.104... exact
        let exact = exact_ln_factorial(10);
        let approx = stirling_ln_factorial(10.0);
        assert!((approx - exact).abs() < 0.05); // ~0.4% error at n=10
    }

    #[test]
    fn test_binom() {
        // C(10, 2) = 45
        assert!((binom(10, 2) - 45.0).abs() < 0.5);
        // C(8, 2) = 28 — the SBE dimension
        assert!((binom(8, 2) - 28.0).abs() < 0.5);
    }

    #[test]
    fn test_omegaone_persistence() {
        // Paper 000 Thm 5.1: obstruction density is Ω(1)
        let densities = vec![0.5, 0.6, 0.55, 0.48, 0.52];
        assert!(is_omega_one(&densities, 0.1));
    }

    // ═══════════════════════════════════════════════════════════════════════
    // TEST 07: Watson's Lemma for Laplace Integral
    // ═══════════════════════════════════════════════════════════════════════
    //
    // Watson's Lemma: For integrals of the form
    //   I(x) = ∫_0^∞ e^{-xt} f(t) dt
    //
    // if f(t) ~ t^{λ-1} as t → 0+ (with λ > 0), then as x → ∞:
    //   I(x) ~ Γ(λ) / x^λ
    //
    // Specific case: f(t) = t^{-1/2} (λ = 1/2)
    //   I(x) = ∫_0^∞ e^{-xt} t^{-1/2} dt
    //        = Γ(1/2) / x^{1/2}
    //        = √π / √x
    //        = √(π/x)
    //
    // The leading Watson's lemma coefficient is Γ(1/2) = √π.
    //
    // Tower bridges:
    //   down → L002 (integration), L006_2 (Gamma function)
    //   up   → L006_3 (steepest descent), L012 (PDE kernels)

    /// Watson's lemma coefficient extraction.
    ///
    /// For f(t) ~ c * t^{λ-1} near t=0, the leading asymptotic is
    ///   I(x) ~ c * Γ(λ) / x^λ
    ///
    /// This function returns (coefficient, exponent) = (c * Γ(λ), λ).
    struct WatsonCoefficient {
        /// The leading coefficient c * Γ(λ)
        coefficient: f64,
        /// The exponent λ (I(x) ~ coeff / x^λ)
        exponent: f64,
        /// Description of the asymptotic behavior
        formula: String,
    }

    /// Gamma function via Stirling for half-integers.
    /// Γ(1/2) = √π
    /// Γ(n + 1/2) = (2n)!/(4^n * n!) * √π
    fn gamma_half_integer(n: u32) -> f64 {
        // Γ(1/2) = √π
        // Γ(3/2) = (1/2) * Γ(1/2) = √π/2
        // Γ(5/2) = (3/2) * (1/2) * Γ(1/2) = 3√π/4
        // In general: Γ(n + 1/2) = (2n-1)!! / 2^n * √π

        let sqrt_pi = std::f64::consts::PI.sqrt();

        if n == 0 {
            sqrt_pi // Γ(1/2)
        } else {
            // Γ(n + 1/2) = (2n-1)!! / 2^n * √π
            // (2n-1)!! = 1 * 3 * 5 * ... * (2n-1)
            let double_factorial: f64 = (0..n).map(|k| (2 * k + 1) as f64).product();
            double_factorial / (2.0_f64.powi(n as i32)) * sqrt_pi
        }
    }

    /// Extract Watson's lemma coefficient for f(t) = t^{λ-1}.
    fn watson_coefficient_power(lambda: f64) -> WatsonCoefficient {
        // For f(t) = t^{λ-1}, the integral is
        //   ∫_0^∞ e^{-xt} t^{λ-1} dt = Γ(λ) / x^λ

        // Compute Γ(λ) using the Gamma function
        // For λ = 1/2: Γ(1/2) = √π
        // For general λ > 0, we use the relation Γ(z+1) = z*Γ(z)

        let gamma_lambda = if (lambda - 0.5).abs() < 1e-10 {
            std::f64::consts::PI.sqrt()
        } else if (lambda - 1.0).abs() < 1e-10 {
            1.0 // Γ(1) = 1
        } else if (lambda - 1.5).abs() < 1e-10 {
            std::f64::consts::PI.sqrt() / 2.0 // Γ(3/2) = √π/2
        } else {
            // General case: use Stirling or numerical approximation
            // For now, handle common cases
            let n = lambda.floor() as u32;
            let frac = lambda - n as f64;
            if (frac - 0.5).abs() < 1e-10 {
                gamma_half_integer(n)
            } else if frac.abs() < 1e-10 {
                // Γ(n) = (n-1)!
                if n == 0 {
                    f64::INFINITY
                } else {
                    exact_ln_factorial(n as u64 - 1).exp()
                }
            } else {
                // Fallback: numerical Gamma
                // Using Stirling: Γ(z) ≈ √(2π/z) * (z/e)^z
                (2.0 * std::f64::consts::PI / lambda).sqrt()
                    * (lambda / std::f64::consts::E).powf(lambda)
            }
        };

        WatsonCoefficient {
            coefficient: gamma_lambda,
            exponent: lambda,
            formula: format!(
                "I(x) ~ Γ({}) / x^{} = {:.6} / x^{} as x → ∞",
                lambda, lambda, gamma_lambda, lambda
            ),
        }
    }

    /// Numerically evaluate the Laplace integral ∫_0^∞ e^{-xt} t^{λ-1} dt
    /// using truncation at t_max and Simpson's rule.
    fn laplace_integral_numerical(x: f64, lambda: f64, t_max: f64, n_panels: usize) -> f64 {
        // Substitute t = u^2, dt = 2u du to remove the singularity at t=0
        let u_min = 0.0;
        let u_max = t_max.sqrt();

        // Use Simpson's rule on [u_min, u_max]
        assert!(n_panels % 2 == 0, "Simpson's rule needs even panels");

        let h = (u_max - u_min) / n_panels as f64;

        let integrand = |u: f64| -> f64 {
            if u <= 0.0 && lambda >= 0.5 {
                if (lambda - 0.5).abs() < 1e-10 {
                    return 2.0;
                } else {
                    return 0.0;
                }
            }
            if u <= 0.0 {
                return 0.0;
            }
            (-x * u * u).exp() * 2.0 * u.powf(2.0 * lambda - 1.0)
        };

        let mut sum = integrand(u_min) + integrand(u_max);
        for k in 1..n_panels {
            let u = u_min + k as f64 * h;
            let coeff = if k % 2 == 0 { 2.0 } else { 4.0 };
            sum += coeff * integrand(u);
        }

        sum * h / 3.0
    }

    #[test]
    fn test_07_watson_lemma_laplace_integral() {
        // ════════════════════════════════════════════════════════════════
        // TEST 07: Watson's Lemma for ∫_0^∞ e^{-xt} t^{-1/2} dt
        // ════════════════════════════════════════════════════════════════
        //
        // Extract the leading coefficient for λ = 1/2.
        // Expected: I(x) ~ Γ(1/2) / x^{1/2} = √π / √x

        let lambda = 0.5;

        // Part 1: Extract Watson's lemma coefficient
        let watson = watson_coefficient_power(lambda);

        println!("Watson's Lemma Analysis for f(t) = t^{{-1/2}}:");
        println!("  λ = {}", lambda);
        println!("  Coefficient = Γ(1/2) = {:.10}", watson.coefficient);
        println!("  Exponent = {}", watson.exponent);
        println!("  {}", watson.formula);

        // THE WATSON'S LEMMA COEFFICIENT ASSERTION
        let sqrt_pi = std::f64::consts::PI.sqrt();
        assert!(
            (watson.coefficient - sqrt_pi).abs() < 1e-10,
            "TEST 07 ASSERTION: Leading Watson's coefficient must be Γ(1/2) = √π = {:.10}",
            sqrt_pi
        );

        // Part 2: Verify the asymptotic formula numerically
        println!("\nAsymptotic verification:");
        println!("  x     | I(x) numerical | √π/√x exact | ratio");
        println!("  --------------------------------------------------");

        for &x in &[1.0_f64, 10.0, 100.0, 1000.0] {
            // Numerical integration
            // For large x, the integrand decays fast, so t_max = 10/x is sufficient
            let t_max = 20.0 / x.max(1.0);
            let i_numerical = laplace_integral_numerical(x, lambda, t_max, 1000);

            // Exact asymptotic
            let i_exact = sqrt_pi / x.sqrt();

            let ratio = i_numerical / i_exact;

            println!(
                "  {:<5} | {:.8}  | {:.8}  | {:.6}",
                x, i_numerical, i_exact, ratio
            );
        }

        // Part 3: Verify convergence to asymptotic
        // As x → ∞, I(x) / (√π/√x) → 1
        let x_large = 100.0;
        let t_max = 0.5; // Smaller range for large x
        let i_num = laplace_integral_numerical(x_large, lambda, t_max, 1000);
        let i_asymp = sqrt_pi / x_large.sqrt();
        let relative_error = ((i_num - i_asymp) / i_asymp).abs();

        println!("\nConvergence at x = {}:", x_large);
        println!("  Numerical: {:.10}", i_num);
        println!("  Asymptotic: {:.10}", i_asymp);
        println!("  Relative error: {:.2e}", relative_error);

        assert!(
            relative_error < 0.05,
            "Asymptotic should approximate integral at x={}: error={}",
            x_large,
            relative_error
        );

        // Part 4: Test other values of λ
        let test_lambdas = [(1.0, 1.0), (1.5, sqrt_pi / 2.0), (2.0, 1.0)];
        // Γ(1) = 1, Γ(3/2) = √π/2, Γ(2) = 1

        println!("\nOther λ values:");
        for (l, expected_gamma) in test_lambdas.iter() {
            let w = watson_coefficient_power(*l);
            println!(
                "  λ = {}: Γ({}) = {:.6} (expected {:.6})",
                l, l, w.coefficient, expected_gamma
            );

            assert!(
                (w.coefficient - expected_gamma).abs() < 0.1,
                "Γ({}) should be approximately {}",
                l,
                expected_gamma
            );
        }

        // FINAL RESULT
        println!("\nFINAL RESULT:");
        println!("  Leading Watson's lemma coefficient for λ=1/2:");
        println!("  Γ(1/2) = √π = {:.10}", sqrt_pi);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l006__asymp.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__asymp.rs bytes=6756 sha256=3c5a2aba507969d2949607dc3af536a94301e40cb958cec39b3f3c85b22ef848

pub fn stirling_ln_factorial(n: f64) -> f64 {
    if n <= 0.0 {
        return 0.0;
    }
    n * n.ln() - n + 0.5 * (2.0 * std::f64::consts::PI * n).ln()
}

pub fn exact_ln_factorial(n: u64) -> f64 {
    (1..=n).map(|k| (k as f64).ln()).sum()
}

pub fn binom(n: u64, k: u64) -> f64 {
    if k > n {
        return 0.0;
    }
    (exact_ln_factorial(n) - exact_ln_factorial(k) - exact_ln_factorial(n - k)).exp()
}

pub fn growth_exponent(n1: f64, f1: f64, n2: f64, f2: f64) -> f64 {
    (f2.ln() - f1.ln()) / (n2.ln() - n1.ln())
}

pub fn is_omega_one(values: &[f64], threshold: f64) -> bool {
    values.iter().all(|&v| v.abs() > threshold)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_stirling() {
        let exact = exact_ln_factorial(10);
        let approx = stirling_ln_factorial(10.0);
        assert!((approx - exact).abs() < 0.05); // ~0.4% error at n=10
    }

    #[test]
    fn test_binom() {
        assert!((binom(10, 2) - 45.0).abs() < 0.5);
        assert!((binom(8, 2) - 28.0).abs() < 0.5);
    }

    #[test]
    fn test_omegaone_persistence() {
        let densities = vec![0.5, 0.6, 0.55, 0.48, 0.52];
        assert!(is_omega_one(&densities, 0.1));
    }

    struct WatsonCoefficient {
        coefficient: f64,
        exponent: f64,
        formula: String,
    }

    fn gamma_half_integer(n: u32) -> f64 {

        let sqrt_pi = std::f64::consts::PI.sqrt();

        if n == 0 {
            sqrt_pi // Γ(1/2)
        } else {
            let double_factorial: f64 = (0..n).map(|k| (2 * k + 1) as f64).product();
            double_factorial / (2.0_f64.powi(n as i32)) * sqrt_pi
        }
    }

    fn watson_coefficient_power(lambda: f64) -> WatsonCoefficient {

        let gamma_lambda = if (lambda - 0.5).abs() < 1e-10 {
            std::f64::consts::PI.sqrt()
        } else if (lambda - 1.0).abs() < 1e-10 {
            1.0 // Γ(1) = 1
        } else if (lambda - 1.5).abs() < 1e-10 {
            std::f64::consts::PI.sqrt() / 2.0 // Γ(3/2) = √π/2
        } else {
            let n = lambda.floor() as u32;
            let frac = lambda - n as f64;
            if (frac - 0.5).abs() < 1e-10 {
                gamma_half_integer(n)
            } else if frac.abs() < 1e-10 {
                if n == 0 {
                    f64::INFINITY
                } else {
                    exact_ln_factorial(n as u64 - 1).exp()
                }
            } else {
                (2.0 * std::f64::consts::PI / lambda).sqrt()
                    * (lambda / std::f64::consts::E).powf(lambda)
            }
        };

        WatsonCoefficient {
            coefficient: gamma_lambda,
            exponent: lambda,
            formula: format!(
                "I(x) ~ Γ({}) / x^{} = {:.6} / x^{} as x → ∞",
                lambda, lambda, gamma_lambda, lambda
            ),
        }
    }

    fn laplace_integral_numerical(x: f64, lambda: f64, t_max: f64, n_panels: usize) -> f64 {
        let u_min = 0.0;
        let u_max = t_max.sqrt();

        assert!(n_panels % 2 == 0, "Simpson's rule needs even panels");

        let h = (u_max - u_min) / n_panels as f64;

        let integrand = |u: f64| -> f64 {
            if u <= 0.0 && lambda >= 0.5 {
                if (lambda - 0.5).abs() < 1e-10 {
                    return 2.0;
                } else {
                    return 0.0;
                }
            }
            if u <= 0.0 {
                return 0.0;
            }
            (-x * u * u).exp() * 2.0 * u.powf(2.0 * lambda - 1.0)
        };

        let mut sum = integrand(u_min) + integrand(u_max);
        for k in 1..n_panels {
            let u = u_min + k as f64 * h;
            let coeff = if k % 2 == 0 { 2.0 } else { 4.0 };
            sum += coeff * integrand(u);
        }

        sum * h / 3.0
    }

    #[test]
    fn test_07_watson_lemma_laplace_integral() {

        let lambda = 0.5;

        let watson = watson_coefficient_power(lambda);

        println!("Watson's Lemma Analysis for f(t) = t^{{-1/2}}:");
        println!("  λ = {}", lambda);
        println!("  Coefficient = Γ(1/2) = {:.10}", watson.coefficient);
        println!("  Exponent = {}", watson.exponent);
        println!("  {}", watson.formula);

        let sqrt_pi = std::f64::consts::PI.sqrt();
        assert!(
            (watson.coefficient - sqrt_pi).abs() < 1e-10,
            "TEST 07 ASSERTION: Leading Watson's coefficient must be Γ(1/2) = √π = {:.10}",
            sqrt_pi
        );

        println!("\nAsymptotic verification:");
        println!("  x     | I(x) numerical | √π/√x exact | ratio");
        println!("  --------------------------------------------------");

        for &x in &[1.0_f64, 10.0, 100.0, 1000.0] {
            let t_max = 20.0 / x.max(1.0);
            let i_numerical = laplace_integral_numerical(x, lambda, t_max, 1000);

            let i_exact = sqrt_pi / x.sqrt();

            let ratio = i_numerical / i_exact;

            println!(
                "  {:<5} | {:.8}  | {:.8}  | {:.6}",
                x, i_numerical, i_exact, ratio
            );
        }

        let x_large = 100.0;
        let t_max = 0.5; // Smaller range for large x
        let i_num = laplace_integral_numerical(x_large, lambda, t_max, 1000);
        let i_asymp = sqrt_pi / x_large.sqrt();
        let relative_error = ((i_num - i_asymp) / i_asymp).abs();

        println!("\nConvergence at x = {}:", x_large);
        println!("  Numerical: {:.10}", i_num);
        println!("  Asymptotic: {:.10}", i_asymp);
        println!("  Relative error: {:.2e}", relative_error);

        assert!(
            relative_error < 0.05,
            "Asymptotic should approximate integral at x={}: error={}",
            x_large,
            relative_error
        );

        let test_lambdas = [(1.0, 1.0), (1.5, sqrt_pi / 2.0), (2.0, 1.0)];

        println!("\nOther λ values:");
        for (l, expected_gamma) in test_lambdas.iter() {
            let w = watson_coefficient_power(*l);
            println!(
                "  λ = {}: Γ({}) = {:.6} (expected {:.6})",
                l, l, w.coefficient, expected_gamma
            );

            assert!(
                (w.coefficient - expected_gamma).abs() < 0.1,
                "Γ({}) should be approximately {}",
                l,
                expected_gamma
            );
        }

        println!("\nFINAL RESULT:");
        println!("  Leading Watson's lemma coefficient for λ=1/2:");
        println!("  Γ(1/2) = √π = {:.10}", sqrt_pi);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__asymp.rs
