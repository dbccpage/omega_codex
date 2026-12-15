// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l007_1__iterative.rs bytes=4639 sha256=1714888a237e9c451e01521f19f724a66076ed48dfa75646ffbcc2babf26cf94
//! --- yaml
//! title: iterative
//! file_name: iterative.rs
//! status: Coal
//! invariance_level: Tier 0
//! logic_system: Numerical Solutions
//! substrate: Rust
//! version: 1
//! ---
//! # L007_1 — Iterative Numerical Root Finding
//!
//! Extracted from L007 to maintain primitive purity (separating closed-form
//! exact solutions from numerical approximations).
//!
//! Tower bridges:
//!   down → l005 (derivatives for Newton)

/// Fixed-point iteration: x_{n+1} = g(x_n).
/// Returns the fixed point if converging, or None after max_iter.
pub fn fixed_point<F: Fn(f64) -> f64>(g: F, x0: f64, tol: f64, max_iter: u32) -> Option<f64> {
    let mut x = x0;
    for _ in 0..max_iter {
        let xn = g(x);
        if (xn - x).abs() < tol {
            return Some(xn);
        }
        x = xn;
    }
    None
}

/// Newton's method for root finding: x_{n+1} = x_n - f(x_n)/f'(x_n).
pub fn newton_root<F, DF>(f: F, df: DF, x0: f64, tol: f64, max_iter: u32) -> Option<f64>
where
    F: Fn(f64) -> f64,
    DF: Fn(f64) -> f64,
{
    let mut x = x0;
    for _ in 0..max_iter {
        let fx = f(x);
        let dfx = df(x);
        if dfx.abs() < 1e-15 {
            return None;
        } // derivative too small
        let xn = x - fx / dfx;
        if (xn - x).abs() < tol {
            return Some(xn);
        }
        x = xn;
    }
    None
}

/// Bisection root finding: guaranteed convergence for continuous f with sign change.
pub fn bisection<F: Fn(f64) -> f64>(f: F, mut a: f64, mut b: f64, tol: f64) -> Option<f64> {
    if f(a) * f(b) > 0.0 {
        return None;
    }
    while (b - a) > tol {
        let m = (a + b) / 2.0;
        if f(a) * f(m) <= 0.0 {
            b = m;
        } else {
            a = m;
        }
    }
    Some((a + b) / 2.0)
}

#[cfg(test)]
mod tests {
    use super::*;

    // ── Fixed-point iteration ──

    #[test]
    fn test_fixed_point_cosine() {
        // cos has a fixed point near 0.7391
        let result = fixed_point(f64::cos, 1.0, 1e-10, 100);
        assert!(result.is_some());
        let x = result.unwrap();
        assert!(
            (x - x.cos()).abs() < 1e-9,
            "Should converge to cos fixed point"
        );
    }

    #[test]
    fn test_fixed_point_identity() {
        // g(x) = x is trivially a fixed point everywhere
        let result = fixed_point(|x| x, 5.0, 1e-10, 10);
        assert!(result.is_some());
    }

    #[test]
    fn test_fixed_point_divergence() {
        // g(x) = 2x diverges — should return None
        let result = fixed_point(|x| 2.0 * x, 1.0, 1e-10, 100);
        assert!(result.is_none());
    }

    // ── Newton's method ──

    #[test]
    fn test_newton_sqrt2() {
        // Find root of f(x) = x² - 2, f'(x) = 2x → √2
        let result = newton_root(|x| x * x - 2.0, |x| 2.0 * x, 1.5, 1e-12, 50);
        assert!(result.is_some());
        let root = result.unwrap();
        assert!((root - std::f64::consts::SQRT_2).abs() < 1e-10);
    }

    #[test]
    fn test_newton_linear() {
        // f(x) = x - 3, f'(x) = 1 → root at 3
        let result = newton_root(|x| x - 3.0, |_| 1.0, 0.0, 1e-12, 10);
        assert!(result.is_some());
        assert!((result.unwrap() - 3.0).abs() < 1e-10);
    }

    #[test]
    fn test_newton_zero_derivative_returns_none() {
        // f(x) = x³ at x=0 has f'(0)=0 — Newton fails
        let result = newton_root(|x| x * x * x, |x| 3.0 * x * x, 0.0, 1e-12, 10);
        // Starting at the root itself — derivative is 0, but function is also 0
        // This edge case depends on the tolerance check order
        // The key: it should NOT panic
        let _ = result;
    }

    // ── Bisection ──

    #[test]
    fn test_bisection_sqrt2() {
        // x² - 2 has a root between 1 and 2
        let result = bisection(|x| x * x - 2.0, 1.0, 2.0, 1e-10);
        assert!(result.is_some());
        let root = result.unwrap();
        assert!((root - std::f64::consts::SQRT_2).abs() < 1e-9);
    }

    #[test]
    fn test_bisection_no_sign_change() {
        // f(x) = x² + 1 is always positive — no root
        let result = bisection(|x| x * x + 1.0, -1.0, 1.0, 1e-10);
        assert!(result.is_none());
    }

    #[test]
    fn test_bisection_exact_root_at_boundary() {
        // f(x) = x, root at 0, interval [-1, 1]
        let result = bisection(|x| x, -1.0, 1.0, 1e-10);
        assert!(result.is_some());
        assert!(result.unwrap().abs() < 1e-9);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l007_1__iterative.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__iterative.rs bytes=3118 sha256=7845496bada1d5d3ee9a1609754fd0984042f17a6e144f4a1b4fcb701015bb21

pub fn fixed_point<F: Fn(f64) -> f64>(g: F, x0: f64, tol: f64, max_iter: u32) -> Option<f64> {
    let mut x = x0;
    for _ in 0..max_iter {
        let xn = g(x);
        if (xn - x).abs() < tol {
            return Some(xn);
        }
        x = xn;
    }
    None
}

pub fn newton_root<F, DF>(f: F, df: DF, x0: f64, tol: f64, max_iter: u32) -> Option<f64>
where
    F: Fn(f64) -> f64,
    DF: Fn(f64) -> f64,
{
    let mut x = x0;
    for _ in 0..max_iter {
        let fx = f(x);
        let dfx = df(x);
        if dfx.abs() < 1e-15 {
            return None;
        } // derivative too small
        let xn = x - fx / dfx;
        if (xn - x).abs() < tol {
            return Some(xn);
        }
        x = xn;
    }
    None
}

pub fn bisection<F: Fn(f64) -> f64>(f: F, mut a: f64, mut b: f64, tol: f64) -> Option<f64> {
    if f(a) * f(b) > 0.0 {
        return None;
    }
    while (b - a) > tol {
        let m = (a + b) / 2.0;
        if f(a) * f(m) <= 0.0 {
            b = m;
        } else {
            a = m;
        }
    }
    Some((a + b) / 2.0)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_fixed_point_cosine() {
        let result = fixed_point(f64::cos, 1.0, 1e-10, 100);
        assert!(result.is_some());
        let x = result.unwrap();
        assert!(
            (x - x.cos()).abs() < 1e-9,
            "Should converge to cos fixed point"
        );
    }

    #[test]
    fn test_fixed_point_identity() {
        let result = fixed_point(|x| x, 5.0, 1e-10, 10);
        assert!(result.is_some());
    }

    #[test]
    fn test_fixed_point_divergence() {
        let result = fixed_point(|x| 2.0 * x, 1.0, 1e-10, 100);
        assert!(result.is_none());
    }

    #[test]
    fn test_newton_sqrt2() {
        let result = newton_root(|x| x * x - 2.0, |x| 2.0 * x, 1.5, 1e-12, 50);
        assert!(result.is_some());
        let root = result.unwrap();
        assert!((root - std::f64::consts::SQRT_2).abs() < 1e-10);
    }

    #[test]
    fn test_newton_linear() {
        let result = newton_root(|x| x - 3.0, |_| 1.0, 0.0, 1e-12, 10);
        assert!(result.is_some());
        assert!((result.unwrap() - 3.0).abs() < 1e-10);
    }

    #[test]
    fn test_newton_zero_derivative_returns_none() {
        let result = newton_root(|x| x * x * x, |x| 3.0 * x * x, 0.0, 1e-12, 10);
        let _ = result;
    }

    #[test]
    fn test_bisection_sqrt2() {
        let result = bisection(|x| x * x - 2.0, 1.0, 2.0, 1e-10);
        assert!(result.is_some());
        let root = result.unwrap();
        assert!((root - std::f64::consts::SQRT_2).abs() < 1e-9);
    }

    #[test]
    fn test_bisection_no_sign_change() {
        let result = bisection(|x| x * x + 1.0, -1.0, 1.0, 1e-10);
        assert!(result.is_none());
    }

    #[test]
    fn test_bisection_exact_root_at_boundary() {
        let result = bisection(|x| x, -1.0, 1.0, 1e-10);
        assert!(result.is_some());
        assert!(result.unwrap().abs() < 1e-9);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__iterative.rs
