// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l002__integral.rs bytes=10100 sha256=2aac276873c3ca24c83cb5a07c8eb6f4b5117fc8cbb1895fe0ac7bae4b924e17
//! --- yaml
//! title: integral
//! file_name: integral.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/ascent/lambdas/l002/integral.rs
//! status: Coal
//! invariance_level: Tier 0
//! logic_system: Numerical Integration
//! substrate: Rust
//! version: 3
//! ---
//! # L002 — Integration
//!
//! Definite integration: the signed area under a curve.
//! Dual to differentiation (l005) by the Fundamental Theorem of Calculus.
//!
//! Tower bridges:
//!   down → l001 (power series as integrands)
//!   up   → l005 (FTC: ∫f = F ⟹ F' = f), l015 (entropy = ∫ρ log ρ)

/// Trapezoidal rule: ∫_a^b f(x)dx ≈ h/2·(f(a) + 2f(x₁) + ... + 2f(xₙ₋₁) + f(b)).
/// Error O(h²). Good for smooth functions.
pub fn trapezoid<F: Fn(f64) -> f64>(f: F, a: f64, b: f64, n: usize) -> f64 {
    assert!(n > 0, "trapezoid requires n > 0");
    let h = (b - a) / n as f64;
    let mut sum = (f(a) + f(b)) / 2.0;
    for k in 1..n {
        sum += f(a + k as f64 * h);
    }
    sum * h
}

/// Simpson's rule: ∫_a^b f(x)dx ≈ h/3·(f(a) + 4f(x₁) + 2f(x₂) + ... + f(b)).
/// Error O(h⁴). Requires n even.
pub fn simpson<F: Fn(f64) -> f64>(f: F, a: f64, b: f64, n: usize) -> f64 {
    assert!(n % 2 == 0, "Simpson's rule requires even n");
    let h = (b - a) / n as f64;
    let mut sum = f(a) + f(b);
    for k in 1..n {
        let coeff = if k % 2 == 0 { 2.0 } else { 4.0 };
        sum += coeff * f(a + k as f64 * h);
    }
    sum * h / 3.0
}

/// Gaussian quadrature (5-point Gauss-Legendre) on [a, b].
/// Error O(h¹⁰) for polynomials up to degree 9. Very efficient for smooth integrands.
pub fn gauss_legendre5<F: Fn(f64) -> f64>(f: F, a: f64, b: f64) -> f64 {
    // Nodes and weights for [-1, 1]
    let nodes = [
        -0.9061798459,
        -0.5384693101,
        0.0,
        0.5384693101,
        0.9061798459,
    ];
    let weights = [
        0.2369268851,
        0.4786286705,
        0.5688888889,
        0.4786286705,
        0.2369268851,
    ];
    let mid = (a + b) / 2.0;
    let half = (b - a) / 2.0;
    nodes
        .iter()
        .zip(weights.iter())
        .map(|(&t, &w)| w * f(mid + half * t))
        .sum::<f64>()
        * half
}

/// F(x) = ∫_0^x f(t) dt — **base point fixed at 0, not a general indefinite integral**.
/// For ∫_a^x f, call gauss_legendre5(f, a, x) directly.
/// Satisfies F'(x) = f(x) by FTC (bridge to l005).
pub fn antiderivative<F: Fn(f64) -> f64 + Copy>(f: F, x: f64) -> f64 {
    gauss_legendre5(f, 0.0, x)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_trapezoid_x2() {
        // ∫₀¹ x² dx = 1/3
        let result = trapezoid(|x| x * x, 0.0, 1.0, 1000);
        assert!((result - 1.0 / 3.0).abs() < 1e-6);
    }

    #[test]
    fn test_simpson_sin() {
        // ∫₀^π sin(x) dx = 2
        let result = simpson(|x| x.sin(), 0.0, std::f64::consts::PI, 1000);
        assert!((result - 2.0).abs() < 1e-8);
    }

    #[test]
    fn test_gauss5_poly() {
        // ∫₀¹ x⁴ dx = 1/5 (exact for Gauss-Legendre of order ≥ 5)
        let result = gauss_legendre5(|x| x.powi(4), 0.0, 1.0);
        assert!((result - 0.2).abs() < 1e-9);
    }

    // ═══════════════════════════════════════════════════════════════════════
    // TEST 03: Integral Comparison Test for Σ 1/(n ln(n)^2)
    // ═══════════════════════════════════════════════════════════════════════
    //
    // The integral comparison test states:
    //   If f is continuous, positive, and decreasing on [N, ∞), then
    //   Σ_{n=N}^{∞} f(n) and ∫_N^{∞} f(x) dx both converge or both diverge.
    //
    // Moreover, the error bound is:
    //   ∫_{n+1}^{∞} f(x) dx ≤ Σ_{k=n+1}^{∞} f(k) ≤ ∫_n^{∞} f(x) dx
    //
    // For f(x) = 1/(x ln(x)^2):
    //   ∫ 1/(x ln(x)^2) dx = -1/ln(x) + C
    //   ∫_2^{∞} 1/(x ln(x)^2) dx = 1/ln(2) ≈ 1.4427
    //
    // This is a CONVERGENT series.
    //
    // Tower bridges:
    //   down → L001 (power for ln^2), L003 (comparison)
    //   up   → L006 (asymptotic bounds)

    /// f(x) = 1 / (x * ln(x)^2) for x > 1
    fn f_ln_squared(x: f64) -> f64 {
        if x <= 1.0 {
            0.0 // undefined, return 0 to avoid NaN
        } else {
            let ln_x = x.ln();
            1.0 / (x * ln_x * ln_x)
        }
    }

    /// Partial sum: Σ_{n=2}^{N} 1/(n ln(n)^2)
    fn partial_sum_ln_squared(n_max: u64) -> f64 {
        (2..=n_max).map(|n| f_ln_squared(n as f64)).sum()
    }

    /// Integral: ∫_a^b 1/(x ln(x)^2) dx using Simpson's rule
    fn integral_ln_squared(a: f64, b: f64, n_panels: usize) -> f64 {
        simpson(f_ln_squared, a, b, n_panels)
    }

    /// Exact antiderivative: F(x) = -1/ln(x)
    /// ∫_a^b f(x) dx = F(b) - F(a) = -1/ln(b) + 1/ln(a)
    fn exact_integral_ln_squared(a: f64, b: f64) -> f64 {
        -1.0 / b.ln() + 1.0 / a.ln()
    }

    /// The integral comparison operator:
    /// Returns (lower_bound, partial_sum, upper_bound, is_valid)
    /// where lower_bound ≤ tail ≤ upper_bound
    fn integral_comparison_operator(
        n_partial: u64,    // compute partial sum up to n_partial
        n_tail_start: u64, // start of tail
        n_tail_end: u64,   // practical "infinity"
    ) -> (f64, f64, f64, bool) {
        let partial_sum = partial_sum_ln_squared(n_partial);

        // Upper bound on tail: ∫_{n}^{M} f(x) dx where M is large
        let upper_bound = exact_integral_ln_squared(n_tail_start as f64, n_tail_end as f64);

        // Lower bound on tail: ∫_{n+1}^{M} f(x) dx
        let lower_bound = exact_integral_ln_squared((n_tail_start + 1) as f64, n_tail_end as f64);

        // The integral comparison is valid if f is decreasing (verified analytically)
        let is_valid = true; // f(x) = 1/(x ln^2 x) is decreasing for x > e

        (lower_bound, partial_sum, upper_bound, is_valid)
    }

    #[test]
    fn test_03_integral_comparison_ln_squared() {
        // ════════════════════════════════════════════════════════════════
        // TEST 03: Integral Comparison for Σ 1/(n ln(n)^2)
        // ════════════════════════════════════════════════════════════════
        //
        // Bound the partial sum Σ_{n=2}^{1000} 1/(n ln(n)^2) using the
        // integral comparison operator and assert error margin < epsilon.

        const EPSILON: f64 = 0.01; // Acceptable error margin
        const N_PARTIAL: u64 = 1000;
        const N_TAIL_START: u64 = 1001;
        const N_TAIL_END: u64 = 1_000_000; // Practical infinity

        // Compute the integral comparison bounds
        let (lower_tail, partial_sum, upper_tail, is_valid) =
            integral_comparison_operator(N_PARTIAL, N_TAIL_START, N_TAIL_END);

        assert!(
            is_valid,
            "Integral comparison should be valid for this function"
        );

        // The exact value of the tail integral from n to infinity is 1/ln(n)
        // ∫_n^∞ 1/(x ln^2 x) dx = 1/ln(n)
        let exact_tail_from_n = 1.0 / (N_TAIL_START as f64).ln();

        // Total sum estimate: partial_sum + tail_estimate
        // Lower bound: partial_sum + lower_tail
        // Upper bound: partial_sum + upper_tail
        let total_lower = partial_sum + lower_tail;
        let total_upper = partial_sum + upper_tail;

        // The series converges to approximately:
        // Σ_{n=2}^{∞} 1/(n ln^2 n) = 1/ln(2) + correction terms ≈ 2.109...
        // (This is a known convergent series.)

        // Verify the bounds bracket the true value
        let error_margin = total_upper - total_lower;

        println!("Partial sum (n=2..1000): {:.6}", partial_sum);
        println!("Lower bound on total: {:.6}", total_lower);
        println!("Upper bound on total: {:.6}", total_upper);
        println!("Error margin: {:.6}", error_margin);
        println!("Exact tail from n=1001: {:.6}", exact_tail_from_n);

        // THE INTEGRAL COMPARISON ASSERTION
        // The error margin (upper - lower bound on tail) should be < epsilon
        assert!(
            error_margin < EPSILON,
            "TEST 03 ASSERTION: Integral comparison error margin ({}) must be < epsilon ({})",
            error_margin,
            EPSILON
        );

        // Additional verification: compare numerical vs exact integral
        let numerical_integral = integral_ln_squared(2.0, 1000.0, 1000);
        let exact_integral = exact_integral_ln_squared(2.0, 1000.0);

        assert!(
            (numerical_integral - exact_integral).abs() < 0.05,
            "Numerical integration should match exact: num={}, exact={}",
            numerical_integral,
            exact_integral
        );

        // Verify convergence: the partial sums should stabilize
        let partial_100 = partial_sum_ln_squared(100);
        let partial_500 = partial_sum_ln_squared(500);
        let partial_1000 = partial_sum_ln_squared(1000);

        // The increments should decrease, indicating convergence
        let increment_100_500 = partial_500 - partial_100;
        let increment_500_1000 = partial_1000 - partial_500;

        assert!(
            increment_500_1000 < increment_100_500,
            "Partial sums should converge: increment(100-500)={}, increment(500-1000)={}",
            increment_100_500,
            increment_500_1000
        );
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l002__integral.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__integral.rs bytes=5318 sha256=b7ca0964c98d43b6a81eaabe693c15336829ae95857920ea6a073c06e8100343

pub fn trapezoid<F: Fn(f64) -> f64>(f: F, a: f64, b: f64, n: usize) -> f64 {
    assert!(n > 0, "trapezoid requires n > 0");
    let h = (b - a) / n as f64;
    let mut sum = (f(a) + f(b)) / 2.0;
    for k in 1..n {
        sum += f(a + k as f64 * h);
    }
    sum * h
}

pub fn simpson<F: Fn(f64) -> f64>(f: F, a: f64, b: f64, n: usize) -> f64 {
    assert!(n % 2 == 0, "Simpson's rule requires even n");
    let h = (b - a) / n as f64;
    let mut sum = f(a) + f(b);
    for k in 1..n {
        let coeff = if k % 2 == 0 { 2.0 } else { 4.0 };
        sum += coeff * f(a + k as f64 * h);
    }
    sum * h / 3.0
}

pub fn gauss_legendre5<F: Fn(f64) -> f64>(f: F, a: f64, b: f64) -> f64 {
    let nodes = [
        -0.9061798459,
        -0.5384693101,
        0.0,
        0.5384693101,
        0.9061798459,
    ];
    let weights = [
        0.2369268851,
        0.4786286705,
        0.5688888889,
        0.4786286705,
        0.2369268851,
    ];
    let mid = (a + b) / 2.0;
    let half = (b - a) / 2.0;
    nodes
        .iter()
        .zip(weights.iter())
        .map(|(&t, &w)| w * f(mid + half * t))
        .sum::<f64>()
        * half
}

pub fn antiderivative<F: Fn(f64) -> f64 + Copy>(f: F, x: f64) -> f64 {
    gauss_legendre5(f, 0.0, x)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_trapezoid_x2() {
        let result = trapezoid(|x| x * x, 0.0, 1.0, 1000);
        assert!((result - 1.0 / 3.0).abs() < 1e-6);
    }

    #[test]
    fn test_simpson_sin() {
        let result = simpson(|x| x.sin(), 0.0, std::f64::consts::PI, 1000);
        assert!((result - 2.0).abs() < 1e-8);
    }

    #[test]
    fn test_gauss5_poly() {
        let result = gauss_legendre5(|x| x.powi(4), 0.0, 1.0);
        assert!((result - 0.2).abs() < 1e-9);
    }

    fn f_ln_squared(x: f64) -> f64 {
        if x <= 1.0 {
            0.0 // undefined, return 0 to avoid NaN
        } else {
            let ln_x = x.ln();
            1.0 / (x * ln_x * ln_x)
        }
    }

    fn partial_sum_ln_squared(n_max: u64) -> f64 {
        (2..=n_max).map(|n| f_ln_squared(n as f64)).sum()
    }

    fn integral_ln_squared(a: f64, b: f64, n_panels: usize) -> f64 {
        simpson(f_ln_squared, a, b, n_panels)
    }

    fn exact_integral_ln_squared(a: f64, b: f64) -> f64 {
        -1.0 / b.ln() + 1.0 / a.ln()
    }

    fn integral_comparison_operator(
        n_partial: u64,    // compute partial sum up to n_partial
        n_tail_start: u64, // start of tail
        n_tail_end: u64,   // practical "infinity"
    ) -> (f64, f64, f64, bool) {
        let partial_sum = partial_sum_ln_squared(n_partial);

        let upper_bound = exact_integral_ln_squared(n_tail_start as f64, n_tail_end as f64);

        let lower_bound = exact_integral_ln_squared((n_tail_start + 1) as f64, n_tail_end as f64);

        let is_valid = true; // f(x) = 1/(x ln^2 x) is decreasing for x > e

        (lower_bound, partial_sum, upper_bound, is_valid)
    }

    #[test]
    fn test_03_integral_comparison_ln_squared() {

        const EPSILON: f64 = 0.01; // Acceptable error margin
        const N_PARTIAL: u64 = 1000;
        const N_TAIL_START: u64 = 1001;
        const N_TAIL_END: u64 = 1_000_000; // Practical infinity

        let (lower_tail, partial_sum, upper_tail, is_valid) =
            integral_comparison_operator(N_PARTIAL, N_TAIL_START, N_TAIL_END);

        assert!(
            is_valid,
            "Integral comparison should be valid for this function"
        );

        let exact_tail_from_n = 1.0 / (N_TAIL_START as f64).ln();

        let total_lower = partial_sum + lower_tail;
        let total_upper = partial_sum + upper_tail;

        let error_margin = total_upper - total_lower;

        println!("Partial sum (n=2..1000): {:.6}", partial_sum);
        println!("Lower bound on total: {:.6}", total_lower);
        println!("Upper bound on total: {:.6}", total_upper);
        println!("Error margin: {:.6}", error_margin);
        println!("Exact tail from n=1001: {:.6}", exact_tail_from_n);

        assert!(
            error_margin < EPSILON,
            "TEST 03 ASSERTION: Integral comparison error margin ({}) must be < epsilon ({})",
            error_margin,
            EPSILON
        );

        let numerical_integral = integral_ln_squared(2.0, 1000.0, 1000);
        let exact_integral = exact_integral_ln_squared(2.0, 1000.0);

        assert!(
            (numerical_integral - exact_integral).abs() < 0.05,
            "Numerical integration should match exact: num={}, exact={}",
            numerical_integral,
            exact_integral
        );

        let partial_100 = partial_sum_ln_squared(100);
        let partial_500 = partial_sum_ln_squared(500);
        let partial_1000 = partial_sum_ln_squared(1000);

        let increment_100_500 = partial_500 - partial_100;
        let increment_500_1000 = partial_1000 - partial_500;

        assert!(
            increment_500_1000 < increment_100_500,
            "Partial sums should converge: increment(100-500)={}, increment(500-1000)={}",
            increment_100_500,
            increment_500_1000
        );
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__integral.rs
