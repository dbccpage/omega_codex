// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l005__diff.rs bytes=8897 sha256=3a062dbcdb8865fd0524b3fd522c1105fe6c87213e3f9c2da16f857263ef381e
//! --- yaml
//! title: diff
//! file_name: diff.rs
//! status: Coal
//! invariance_level: Tier 0
//! logic_system: Scalar Differentiation
//! substrate: Rust
//! version: 4
//! ---
//! # L005 — Scalar Differentiation
//!
//! Numerical differentiation primitives for f: ℝ → ℝ.
//! Dual (FTC) to l002 (integration).
//!
//! **What does NOT belong here:**
//! - Gradient, Jacobian, directional derivative: lives at `l005_1/vec_calc.rs`
//!   (multivariate = ℝⁿ → ℝᵐ, different functor)
//!
//! Tower bridges:
//!   down → l001 (power rule), l002 (FTC: antiderivative)
//!   up   → l005_1 (vector calculus builds on scalar deriv)
//!   up   → l022 (geodesic curvature), l172 (holonomy)

/// Finite difference: forward, backward, central.
pub fn deriv_forward<F: Fn(f64) -> f64>(f: F, x: f64, h: f64) -> f64 {
    (f(x + h) - f(x)) / h
}

pub fn deriv_backward<F: Fn(f64) -> f64>(f: F, x: f64, h: f64) -> f64 {
    (f(x) - f(x - h)) / h
}

/// Central difference: O(h²) error. Preferred for interior points.
pub fn deriv_central<F: Fn(f64) -> f64>(f: F, x: f64, h: f64) -> f64 {
    (f(x + h) - f(x - h)) / (2.0 * h)
}

/// Second derivative via central difference: O(h²).
pub fn deriv2<F: Fn(f64) -> f64>(f: F, x: f64, h: f64) -> f64 {
    (f(x + h) - 2.0 * f(x) + f(x - h)) / (h * h)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_deriv_central_sin() {
        // d/dx sin(x) at x=0 = cos(0) = 1
        let d = deriv_central(f64::sin, 0.0, 1e-5);
        assert!((d - 1.0).abs() < 1e-9);
    }

    #[test]
    fn test_deriv2_quadratic() {
        // d²/dx² x² = 2
        let d2 = deriv2(|x| x * x, 1.0, 1e-4);
        assert!((d2 - 2.0).abs() < 1e-6);
    }

    // ═══════════════════════════════════════════════════════════════════════
    // TEST 06: Scalar Differentiation - Second Derivative of arctan(x^2)
    // ═══════════════════════════════════════════════════════════════════════
    //
    // Compute the second derivative of f(x) = arctan(x^2) both symbolically
    // and numerically, then compare stability at x = 0.5.
    //
    // Symbolic derivation:
    //   f(x) = arctan(x^2)
    //   f'(x) = 2x / (1 + x^4)
    //   f''(x) = d/dx [2x / (1 + x^4)]
    //          = [2(1 + x^4) - 2x * 4x^3] / (1 + x^4)^2
    //          = [2 + 2x^4 - 8x^4] / (1 + x^4)^2
    //          = [2 - 6x^4] / (1 + x^4)^2
    //          = 2(1 - 3x^4) / (1 + x^4)^2
    //
    // Tower bridges:
    //   down → L001 (power for x^4), L003 (comparison for stability)
    //   up   → L005_1 (gradient, Jacobian), L022 (geodesic curvature)

    /// The function f(x) = arctan(x^2)
    fn arctan_x_squared(x: f64) -> f64 {
        (x * x).atan()
    }

    /// Exact first derivative: f'(x) = 2x / (1 + x^4)
    fn arctan_x_squared_deriv1_exact(x: f64) -> f64 {
        let x4 = x * x * x * x;
        2.0 * x / (1.0 + x4)
    }

    /// Exact second derivative: f''(x) = 2(1 - 3x^4) / (1 + x^4)^2
    fn arctan_x_squared_deriv2_exact(x: f64) -> f64 {
        let x4 = x * x * x * x;
        let denom = 1.0 + x4;
        2.0 * (1.0 - 3.0 * x4) / (denom * denom)
    }

    /// Numerical stability analysis for finite difference methods.
    /// Returns (error, optimal_h) for the central difference method.
    fn numerical_stability_analysis(x: f64) -> (f64, f64) {
        // For central difference: error = O(h^2) + O(epsilon/h)
        // where epsilon is machine precision.
        // Optimal h minimizes total error: h_opt ~ (epsilon)^{1/3}

        let epsilon = f64::EPSILON;
        let h_opt = epsilon.powf(1.0 / 3.0);

        // Compute numerical derivative at optimal h
        let numerical = deriv2(arctan_x_squared, x, h_opt);
        let exact = arctan_x_squared_deriv2_exact(x);
        let error = (numerical - exact).abs();

        (error, h_opt)
    }

    #[test]
    fn test_06_second_derivative_arctan_x_squared() {
        // ════════════════════════════════════════════════════════════════
        // TEST 06: Second Derivative of arctan(x^2) at x = 0.5
        // ════════════════════════════════════════════════════════════════
        //
        // Test the exact symbolic second derivative and compare with
        // numerical central-difference stability.

        let x = 0.5;

        // Part 1: Compute exact symbolic derivatives
        let f_exact = arctan_x_squared(x);
        let f1_exact = arctan_x_squared_deriv1_exact(x);
        let f2_exact = arctan_x_squared_deriv2_exact(x);

        println!("f(x) = arctan(x^2) at x = {}:", x);
        println!("  f({}) = {:.10}", x, f_exact);
        println!("  f'({}) = {:.10}", x, f1_exact);
        println!("  f''({}) = {:.10}", x, f2_exact);

        // Verify f(0.5) = arctan(0.25) ≈ 0.2449786631
        let expected_f = (0.25_f64).atan();
        assert!(
            (f_exact - expected_f).abs() < 1e-12,
            "f(0.5) should equal arctan(0.25)"
        );

        // Verify f'(0.5) = 2*0.5 / (1 + 0.0625) = 1 / 1.0625 ≈ 0.9411764706
        let expected_f1 = 1.0 / (1.0 + 0.0625);
        assert!(
            (f1_exact - expected_f1).abs() < 1e-12,
            "f'(0.5) should equal 1/1.0625"
        );

        // Verify f''(0.5) = 2(1 - 3*0.0625) / (1.0625)^2
        //                 = 2(1 - 0.1875) / 1.12890625
        //                 = 2 * 0.8125 / 1.12890625
        //                 = 1.625 / 1.12890625
        //                 ≈ 1.4395973154
        let x4: f64 = 0.0625;
        let expected_f2 = 2.0 * (1.0 - 3.0 * x4) / ((1.0 + x4).powi(2));
        assert!(
            (f2_exact - expected_f2).abs() < 1e-12,
            "f''(0.5) exact formula check"
        );

        // Part 2: Compare with numerical central difference
        let h_values = [1e-2, 1e-3, 1e-4, 1e-5, 1e-6, 1e-7, 1e-8];

        println!("\nNumerical second derivative comparison:");
        println!("  h         | f''_num      | error");
        println!("  -----------------------------------------------");

        let mut best_error = f64::INFINITY;
        let mut best_h = 0.0;

        for &h in &h_values {
            let f2_num = deriv2(arctan_x_squared, x, h);
            let error = (f2_num - f2_exact).abs();

            println!("  {:.0e} | {:.10} | {:.2e}", h, f2_num, error);

            if error < best_error {
                best_error = error;
                best_h = h;
            }
        }

        println!("  Best h = {:.0e}, best error = {:.2e}", best_h, best_error);

        // Part 3: Theoretical optimal h analysis
        let (optimal_error, h_opt) = numerical_stability_analysis(x);

        println!("\nOptimal step size analysis:");
        println!("  Theoretical h_opt = {:.2e}", h_opt);
        println!("  Error at h_opt = {:.2e}", optimal_error);

        // Part 4: THE MAIN ASSERTIONS

        // Assert exact symbolic second derivative is computed correctly
        assert!(
            (f2_exact - 1.4394463668).abs() < 1e-8,
            "TEST 06 ASSERTION: f''(0.5) symbolic must equal 2(1-3x^4)/(1+x^4)^2 ≈ 1.4394"
        );

        // Assert numerical method achieves reasonable accuracy
        let f2_num_at_1e5 = deriv2(arctan_x_squared, x, 1e-5);
        let numerical_error = (f2_num_at_1e5 - f2_exact).abs();
        assert!(
            numerical_error < 1e-5,
            "TEST 06 ASSERTION: Central difference at h=1e-5 must have error < 1e-5"
        );

        // Assert numerical stability: error should be minimized at intermediate h
        // (not too small due to round-off, not too large due to truncation)
        assert!(
            best_h >= 1e-7 && best_h <= 1e-3,
            "Optimal h should be in [1e-7, 1e-3] range, got {}",
            best_h
        );

        // Part 5: Stability at the test point
        // The function arctan(x^2) is smooth, so numerical differentiation should be stable
        println!("\nFINAL RESULTS:");
        println!("  Exact f''({}) = {:.10}", x, f2_exact);
        println!("  Numerical (h=1e-5) = {:.10}", f2_num_at_1e5);
        println!(
            "  Numerical stability: PASS (error = {:.2e})",
            numerical_error
        );
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l005__diff.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__diff.rs bytes=4527 sha256=cd6c61567231712dc1d5193b47d4cd6e371f9ca843615ff7429e959933feaf04

pub fn deriv_forward<F: Fn(f64) -> f64>(f: F, x: f64, h: f64) -> f64 {
    (f(x + h) - f(x)) / h
}

pub fn deriv_backward<F: Fn(f64) -> f64>(f: F, x: f64, h: f64) -> f64 {
    (f(x) - f(x - h)) / h
}

pub fn deriv_central<F: Fn(f64) -> f64>(f: F, x: f64, h: f64) -> f64 {
    (f(x + h) - f(x - h)) / (2.0 * h)
}

pub fn deriv2<F: Fn(f64) -> f64>(f: F, x: f64, h: f64) -> f64 {
    (f(x + h) - 2.0 * f(x) + f(x - h)) / (h * h)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_deriv_central_sin() {
        let d = deriv_central(f64::sin, 0.0, 1e-5);
        assert!((d - 1.0).abs() < 1e-9);
    }

    #[test]
    fn test_deriv2_quadratic() {
        let d2 = deriv2(|x| x * x, 1.0, 1e-4);
        assert!((d2 - 2.0).abs() < 1e-6);
    }

    fn arctan_x_squared(x: f64) -> f64 {
        (x * x).atan()
    }

    fn arctan_x_squared_deriv1_exact(x: f64) -> f64 {
        let x4 = x * x * x * x;
        2.0 * x / (1.0 + x4)
    }

    fn arctan_x_squared_deriv2_exact(x: f64) -> f64 {
        let x4 = x * x * x * x;
        let denom = 1.0 + x4;
        2.0 * (1.0 - 3.0 * x4) / (denom * denom)
    }

    fn numerical_stability_analysis(x: f64) -> (f64, f64) {

        let epsilon = f64::EPSILON;
        let h_opt = epsilon.powf(1.0 / 3.0);

        let numerical = deriv2(arctan_x_squared, x, h_opt);
        let exact = arctan_x_squared_deriv2_exact(x);
        let error = (numerical - exact).abs();

        (error, h_opt)
    }

    #[test]
    fn test_06_second_derivative_arctan_x_squared() {

        let x = 0.5;

        let f_exact = arctan_x_squared(x);
        let f1_exact = arctan_x_squared_deriv1_exact(x);
        let f2_exact = arctan_x_squared_deriv2_exact(x);

        println!("f(x) = arctan(x^2) at x = {}:", x);
        println!("  f({}) = {:.10}", x, f_exact);
        println!("  f'({}) = {:.10}", x, f1_exact);
        println!("  f''({}) = {:.10}", x, f2_exact);

        let expected_f = (0.25_f64).atan();
        assert!(
            (f_exact - expected_f).abs() < 1e-12,
            "f(0.5) should equal arctan(0.25)"
        );

        let expected_f1 = 1.0 / (1.0 + 0.0625);
        assert!(
            (f1_exact - expected_f1).abs() < 1e-12,
            "f'(0.5) should equal 1/1.0625"
        );

        let x4: f64 = 0.0625;
        let expected_f2 = 2.0 * (1.0 - 3.0 * x4) / ((1.0 + x4).powi(2));
        assert!(
            (f2_exact - expected_f2).abs() < 1e-12,
            "f''(0.5) exact formula check"
        );

        let h_values = [1e-2, 1e-3, 1e-4, 1e-5, 1e-6, 1e-7, 1e-8];

        println!("\nNumerical second derivative comparison:");
        println!("  h         | f''_num      | error");
        println!("  -----------------------------------------------");

        let mut best_error = f64::INFINITY;
        let mut best_h = 0.0;

        for &h in &h_values {
            let f2_num = deriv2(arctan_x_squared, x, h);
            let error = (f2_num - f2_exact).abs();

            println!("  {:.0e} | {:.10} | {:.2e}", h, f2_num, error);

            if error < best_error {
                best_error = error;
                best_h = h;
            }
        }

        println!("  Best h = {:.0e}, best error = {:.2e}", best_h, best_error);

        let (optimal_error, h_opt) = numerical_stability_analysis(x);

        println!("\nOptimal step size analysis:");
        println!("  Theoretical h_opt = {:.2e}", h_opt);
        println!("  Error at h_opt = {:.2e}", optimal_error);

        assert!(
            (f2_exact - 1.4394463668).abs() < 1e-8,
            "TEST 06 ASSERTION: f''(0.5) symbolic must equal 2(1-3x^4)/(1+x^4)^2 ≈ 1.4394"
        );

        let f2_num_at_1e5 = deriv2(arctan_x_squared, x, 1e-5);
        let numerical_error = (f2_num_at_1e5 - f2_exact).abs();
        assert!(
            numerical_error < 1e-5,
            "TEST 06 ASSERTION: Central difference at h=1e-5 must have error < 1e-5"
        );

        assert!(
            best_h >= 1e-7 && best_h <= 1e-3,
            "Optimal h should be in [1e-7, 1e-3] range, got {}",
            best_h
        );

        println!("\nFINAL RESULTS:");
        println!("  Exact f''({}) = {:.10}", x, f2_exact);
        println!("  Numerical (h=1e-5) = {:.10}", f2_num_at_1e5);
        println!(
            "  Numerical stability: PASS (error = {:.2e})",
            numerical_error
        );
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__diff.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l009_1__diff.rs bytes=3795 sha256=f0247332bc27fad927244d24cfa0b704a2c595d6563f7359088a31041c18650b
//! --- yaml
//! title: diff
//! file_name: diff.rs
//! status: Coal
//! invariance_level: Tier 0
//! logic_system: Complex Differentiation
//! substrate: Rust
//! version: 1
//! ---
//! # L009_1 — Complex Differentiation
//!
//! Extracted from L009 (complex arithmetic) — complex differentiation
//! is a distinct operator (ℂⁿ → ℂᵐ vector calculus over ℂ).
//!
//! Tower bridges:
//!   down → l009 (C64)
//!   up   → l023_1 (Lefschetz thimble Jacobian)

use crate::ascent::lambdas::l009::complex::C64;

/// Compute the complex gradient ∂f/∂z_i using finite differences.
pub fn complex_gradient<F: Fn(&[C64]) -> C64>(f: F, z: &[C64], h: f64) -> Vec<C64> {
    let n = z.len();
    let mut grad = vec![C64::ZERO; n];
    let mut zp = z.to_vec();
    let mut zm = z.to_vec();
    let two_h = C64::new(2.0 * h, 0.0);
    for i in 0..n {
        zp[i] = z[i] + C64::new(h, 0.0);
        zm[i] = z[i] - C64::new(h, 0.0);
        grad[i] = (f(&zp) - f(&zm)) / two_h;
        zp[i] = z[i];
        zm[i] = z[i];
    }
    grad
}

/// Compute the complex Jacobian of a vector-valued complex function.
pub fn complex_jacobian<F: Fn(&[C64]) -> Vec<C64>>(f: F, z: &[C64], h: f64) -> Vec<Vec<C64>> {
    let fz = f(z);
    let m = fz.len();
    let n = z.len();
    let mut j = vec![vec![C64::ZERO; n]; m];
    let mut zp = z.to_vec();
    let mut zm = z.to_vec();
    let two_h = C64::new(2.0 * h, 0.0);
    for col in 0..n {
        zp[col] = z[col] + C64::new(h, 0.0);
        zm[col] = z[col] - C64::new(h, 0.0);
        let fp = f(&zp);
        let fm = f(&zm);
        for row in 0..m {
            j[row][col] = (fp[row] - fm[row]) / two_h;
        }
        zp[col] = z[col];
        zm[col] = z[col];
    }
    j
}

#[cfg(test)]
mod tests {
    use super::*;

    const H: f64 = 1e-7;
    const EPS: f64 = 1e-5;

    #[test]
    fn test_gradient_linear() {
        // f(z) = 2z₀ + 3z₁, gradient = [2, 3]
        let f = |z: &[C64]| -> C64 { C64::new(2.0, 0.0) * z[0] + C64::new(3.0, 0.0) * z[1] };
        let z = vec![C64::new(1.0, 0.0), C64::new(1.0, 0.0)];
        let grad = complex_gradient(f, &z, H);
        assert!((grad[0].re - 2.0).abs() < EPS);
        assert!((grad[0].im).abs() < EPS);
        assert!((grad[1].re - 3.0).abs() < EPS);
        assert!((grad[1].im).abs() < EPS);
    }

    #[test]
    fn test_gradient_quadratic() {
        // f(z) = z₀², gradient at z₀=3 should be 2*3 = 6
        let f = |z: &[C64]| -> C64 { z[0] * z[0] };
        let z = vec![C64::new(3.0, 0.0)];
        let grad = complex_gradient(f, &z, H);
        assert!((grad[0].re - 6.0).abs() < EPS);
        assert!((grad[0].im).abs() < EPS);
    }

    #[test]
    fn test_jacobian_identity() {
        // f(z) = z (identity map), Jacobian = I
        let f = |z: &[C64]| -> Vec<C64> { z.to_vec() };
        let z = vec![C64::new(1.0, 2.0), C64::new(3.0, 4.0)];
        let j = complex_jacobian(f, &z, H);
        // Diagonal = 1, off-diagonal = 0
        assert!((j[0][0].re - 1.0).abs() < EPS);
        assert!((j[0][1].re).abs() < EPS);
        assert!((j[1][0].re).abs() < EPS);
        assert!((j[1][1].re - 1.0).abs() < EPS);
    }

    #[test]
    fn test_jacobian_scaling() {
        // f(z) = [2*z₀, 3*z₁], Jacobian = diag(2, 3)
        let f =
            |z: &[C64]| -> Vec<C64> { vec![C64::new(2.0, 0.0) * z[0], C64::new(3.0, 0.0) * z[1]] };
        let z = vec![C64::new(1.0, 0.0), C64::new(1.0, 0.0)];
        let j = complex_jacobian(f, &z, H);
        assert!((j[0][0].re - 2.0).abs() < EPS);
        assert!((j[1][1].re - 3.0).abs() < EPS);
        assert!((j[0][1].re).abs() < EPS);
        assert!((j[1][0].re).abs() < EPS);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l009_1__diff.rs
