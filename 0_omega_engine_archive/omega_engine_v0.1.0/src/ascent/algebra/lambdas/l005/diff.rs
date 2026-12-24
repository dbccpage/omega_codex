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
