// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l001_1__poly_deriv.rs bytes=4092 sha256=ad5125e85a4a9d04e2704be711999c559e15551e27a6b5959ab5338f1fc73662
//! --- yaml
//! title: poly_deriv
//! file_name: poly_deriv.rs
//! status: Coal
//! invariance_level: Tier 1
//! logic_system: Polynomial Differentiation
//! substrate: Rust
//! version: 1
//! ---
//! # L001_1 — Polynomial Differentiation (Interim Lambda)
//!
//! **Interim Lambda extracted from L001_0 (series.rs) — audit repair.**
//!
//! `poly_derivative` is a differentiation operator applied to polynomials,
//! not a series-evaluation operator. It lives between:
//!
//! - L001_0 (polynomial evaluation — determines WHAT the polynomial is)
//! - L005  (numerical differentiation — the general derivative primitive)
//!
//! The symbolic polynomial derivative is strictly more specific than L005's
//! numerical finite-difference derivative: it requires no step-size h and
//! produces exact coefficients. It therefore warrants its own node.
//!
//! Tower bridges:
//!   down → l001_0 (coefficients come from polynomial representation)
//!   up   → l005 (polynomial diff is the closed-form case of diff)
//!   up   → l016 (exp/ln series differentiation = repeated application)

/// Polynomial derivative: d/dx [Σ aᵢxⁱ] = Σ i·aᵢ·x^{i-1}.
///
/// Input: `coeffs[i]` is the coefficient of xⁱ (constant term first).
/// Output: coefficient vector of the derivative polynomial.
///
/// This is the exact symbolic operation; no step-size h required.
/// Connects to L005 (deriv) as the closed-form special case.
pub fn poly_derivative(coeffs: &[f64]) -> Vec<f64> {
    coeffs
        .iter()
        .enumerate()
        .skip(1)
        .map(|(i, &c)| i as f64 * c)
        .collect()
}

/// Polynomial antiderivative: ∫ [Σ aᵢxⁱ] dx = Σ aᵢ/(i+1) · x^{i+1} + C.
///
/// Sets the constant of integration to 0 (C = 0).
/// Connects upward to L002 (integration) as the symbolic special case.
pub fn poly_antiderivative(coeffs: &[f64]) -> Vec<f64> {
    let mut result = vec![0.0]; // constant term = 0
    for (i, &c) in coeffs.iter().enumerate() {
        result.push(c / (i + 1) as f64);
    }
    result
}

/// Evaluate the n-th derivative of a polynomial at x.
///
/// Differentiates the coefficient vector n times, then evaluates.
/// Uses Horner's method for evaluation.
pub fn poly_deriv_n_at(coeffs: &[f64], x: f64, n: usize) -> f64 {
    let mut c: Vec<f64> = coeffs.to_vec();
    for _ in 0..n {
        c = poly_derivative(&c);
        if c.is_empty() {
            return 0.0;
        }
    }
    // Horner evaluation
    c.iter().rev().fold(0.0, |acc, &ci| acc * x + ci)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_poly_derivative_quadratic() {
        // d/dx (x² + 3x + 1) = 2x + 3 → coeffs [3, 2]
        let deriv = poly_derivative(&[1.0, 3.0, 1.0]);
        assert_eq!(deriv, vec![3.0, 2.0]);
    }

    #[test]
    fn test_poly_derivative_constant() {
        // d/dx (5) = 0 → empty
        let deriv = poly_derivative(&[5.0]);
        assert!(deriv.is_empty());
    }

    #[test]
    fn test_poly_antiderivative() {
        // ∫ (2x + 1) dx = x² + x → coeffs [0, 1, 1]
        let anti = poly_antiderivative(&[1.0, 2.0]);
        assert!((anti[0] - 0.0).abs() < 1e-10);
        assert!((anti[1] - 1.0).abs() < 1e-10);
        assert!((anti[2] - 1.0).abs() < 1e-10);
    }

    #[test]
    fn test_poly_deriv_then_anti_roundtrip() {
        // d/dx then ∫ dx should recover original (up to constant)
        let orig = vec![1.0, 3.0, 1.0]; // 1 + 3x + x²
        let anti = poly_antiderivative(&poly_derivative(&orig));
        // anti = [0, 1, 0.5, ...] should match orig shifted
        // Note: constant of integration is lost (anti[0]=0 not orig[0]=1)
        assert!((anti[1] - orig[1]).abs() < 1e-10);
        assert!((anti[2] - orig[2]).abs() < 1e-10);
    }

    #[test]
    fn test_deriv_n_at() {
        // d²/dx² (x³) at x=2 = 6x|_{x=2} = 12
        let deriv2 = poly_deriv_n_at(&[0.0, 0.0, 0.0, 1.0], 2.0, 2);
        assert!((deriv2 - 12.0).abs() < 1e-10);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l001_1__poly_deriv.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__poly_deriv.rs bytes=1798 sha256=beb69545140cb011b71b1196cbb2d25ed0a0d57f008d44b7bb6fef6028a1a69e

pub fn poly_derivative(coeffs: &[f64]) -> Vec<f64> {
    coeffs
        .iter()
        .enumerate()
        .skip(1)
        .map(|(i, &c)| i as f64 * c)
        .collect()
}

pub fn poly_antiderivative(coeffs: &[f64]) -> Vec<f64> {
    let mut result = vec![0.0]; // constant term = 0
    for (i, &c) in coeffs.iter().enumerate() {
        result.push(c / (i + 1) as f64);
    }
    result
}

pub fn poly_deriv_n_at(coeffs: &[f64], x: f64, n: usize) -> f64 {
    let mut c: Vec<f64> = coeffs.to_vec();
    for _ in 0..n {
        c = poly_derivative(&c);
        if c.is_empty() {
            return 0.0;
        }
    }
    c.iter().rev().fold(0.0, |acc, &ci| acc * x + ci)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_poly_derivative_quadratic() {
        let deriv = poly_derivative(&[1.0, 3.0, 1.0]);
        assert_eq!(deriv, vec![3.0, 2.0]);
    }

    #[test]
    fn test_poly_derivative_constant() {
        let deriv = poly_derivative(&[5.0]);
        assert!(deriv.is_empty());
    }

    #[test]
    fn test_poly_antiderivative() {
        let anti = poly_antiderivative(&[1.0, 2.0]);
        assert!((anti[0] - 0.0).abs() < 1e-10);
        assert!((anti[1] - 1.0).abs() < 1e-10);
        assert!((anti[2] - 1.0).abs() < 1e-10);
    }

    #[test]
    fn test_poly_deriv_then_anti_roundtrip() {
        let orig = vec![1.0, 3.0, 1.0]; // 1 + 3x + x²
        let anti = poly_antiderivative(&poly_derivative(&orig));
        assert!((anti[1] - orig[1]).abs() < 1e-10);
        assert!((anti[2] - orig[2]).abs() < 1e-10);
    }

    #[test]
    fn test_deriv_n_at() {
        let deriv2 = poly_deriv_n_at(&[0.0, 0.0, 0.0, 1.0], 2.0, 2);
        assert!((deriv2 - 12.0).abs() < 1e-10);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__poly_deriv.rs
