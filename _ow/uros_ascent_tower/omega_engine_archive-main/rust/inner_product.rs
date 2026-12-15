// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l002_1__inner_product.rs bytes=3201 sha256=47be32f5f45c90d22c12c4c277cbd9a113a419332836dac21de559a26fb1c9d0
//! --- yaml
//! title: inner_product
//! file_name: inner_product.rs
//! status: Coal
//! invariance_level: Tier 0
//! logic_system: Hilbert Space Inner Product
//! substrate: Rust
//! version: 1
//! ---
//! # L002_1 — Hilbert Space Inner Product
//!
//! ⟨φ|ψ⟩ = ∫ φ*(x) ψ(x) dx
//!
//! The inner product on L²(ℝ) — the evaluation structure of quantum mechanics.
//! Everything in QM reduces to this: expectation values, transition amplitudes,
//! normalization, orthogonality.
//!
//! ⟨ψ|Ô|ψ⟩ = inner_product(ψ, Ô(ψ))
//!
//! Tower bridges:
//!   down → l002 (integration), l009 (complex conjugation)
//!   up   → expectation values, transition amplitudes, quantum measurement

/// Inner product ⟨φ|ψ⟩ = ∫ φ*(x) · ψ(x) dx on L²(ℝ).
///
/// Uses numerical quadrature (trapezoid) on [a, b].
/// For real-valued functions: ⟨φ|ψ⟩ = ∫ φ(x)·ψ(x) dx.
pub fn inner_product_real<F, G>(phi: F, psi: G, a: f64, b: f64, n: usize) -> f64
where
    F: Fn(f64) -> f64,
    G: Fn(f64) -> f64,
{
    let h = (b - a) / n as f64;
    let mut sum = 0.5 * (phi(a) * psi(a) + phi(b) * psi(b));
    for i in 1..n {
        let x = a + i as f64 * h;
        sum += phi(x) * psi(x);
    }
    sum * h
}

/// Expectation value ⟨ψ|Ô|ψ⟩ = ∫ ψ*(x) · (Ôψ)(x) dx.
///
/// `op_psi` is the result of applying operator Ô to ψ.
/// For real ψ: ⟨ψ|Ô|ψ⟩ = ∫ ψ(x) · (Ôψ)(x) dx.
pub fn expectation_real<F, G>(psi: F, op_psi: G, a: f64, b: f64, n: usize) -> f64
where
    F: Fn(f64) -> f64,
    G: Fn(f64) -> f64,
{
    inner_product_real(psi, op_psi, a, b, n)
}

/// Norm squared: ‖ψ‖² = ⟨ψ|ψ⟩ = ∫ |ψ(x)|² dx.
pub fn norm_squared<F: Fn(f64) -> f64>(psi: F, a: f64, b: f64, n: usize) -> f64 {
    inner_product_real(&psi, &psi, a, b, n)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_gaussian_normalization() {
        // ψ(x) = (2/π)^{1/4} · e^{-x²}, ⟨ψ|ψ⟩ should ≈ 1
        let a_norm = (2.0_f64 / std::f64::consts::PI).powf(0.25);
        let psi = move |x: f64| a_norm * (-x * x).exp();
        let norm2 = norm_squared(psi, -10.0, 10.0, 10000);
        assert!((norm2 - 1.0).abs() < 1e-6, "norm² = {}", norm2);
    }

    #[test]
    fn test_expectation_x_symmetric() {
        // ⟨x⟩ for symmetric ψ should be 0
        let a_norm = (2.0_f64 / std::f64::consts::PI).powf(0.25);
        let psi = move |x: f64| a_norm * (-x * x).exp();
        let x_psi = move |x: f64| x * psi(x); // x̂ψ
        let expect_x = inner_product_real(psi, x_psi, -10.0, 10.0, 10000);
        assert!(expect_x.abs() < 1e-10, "⟨x⟩ = {}", expect_x);
    }

    #[test]
    fn test_expectation_x2() {
        // ⟨x²⟩ for ψ = (2/π)^{1/4} e^{-x²}: should be 1/4
        let a_norm = (2.0_f64 / std::f64::consts::PI).powf(0.25);
        let psi = move |x: f64| a_norm * (-x * x).exp();
        let x2_psi = move |x: f64| x * x * psi(x); // x̂²ψ
        let expect_x2 = inner_product_real(psi, x2_psi, -10.0, 10.0, 10000);
        assert!((expect_x2 - 0.25).abs() < 1e-4, "⟨x²⟩ = {}", expect_x2);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l002_1__inner_product.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__inner_product.rs bytes=1828 sha256=b70c2d78d9401580ac81b6b7a5a2c8a5ffc0a387a522dccce7ba7e95814150b2

pub fn inner_product_real<F, G>(phi: F, psi: G, a: f64, b: f64, n: usize) -> f64
where
    F: Fn(f64) -> f64,
    G: Fn(f64) -> f64,
{
    let h = (b - a) / n as f64;
    let mut sum = 0.5 * (phi(a) * psi(a) + phi(b) * psi(b));
    for i in 1..n {
        let x = a + i as f64 * h;
        sum += phi(x) * psi(x);
    }
    sum * h
}

pub fn expectation_real<F, G>(psi: F, op_psi: G, a: f64, b: f64, n: usize) -> f64
where
    F: Fn(f64) -> f64,
    G: Fn(f64) -> f64,
{
    inner_product_real(psi, op_psi, a, b, n)
}

pub fn norm_squared<F: Fn(f64) -> f64>(psi: F, a: f64, b: f64, n: usize) -> f64 {
    inner_product_real(&psi, &psi, a, b, n)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_gaussian_normalization() {
        let a_norm = (2.0_f64 / std::f64::consts::PI).powf(0.25);
        let psi = move |x: f64| a_norm * (-x * x).exp();
        let norm2 = norm_squared(psi, -10.0, 10.0, 10000);
        assert!((norm2 - 1.0).abs() < 1e-6, "norm² = {}", norm2);
    }

    #[test]
    fn test_expectation_x_symmetric() {
        let a_norm = (2.0_f64 / std::f64::consts::PI).powf(0.25);
        let psi = move |x: f64| a_norm * (-x * x).exp();
        let x_psi = move |x: f64| x * psi(x); // x̂ψ
        let expect_x = inner_product_real(psi, x_psi, -10.0, 10.0, 10000);
        assert!(expect_x.abs() < 1e-10, "⟨x⟩ = {}", expect_x);
    }

    #[test]
    fn test_expectation_x2() {
        let a_norm = (2.0_f64 / std::f64::consts::PI).powf(0.25);
        let psi = move |x: f64| a_norm * (-x * x).exp();
        let x2_psi = move |x: f64| x * x * psi(x); // x̂²ψ
        let expect_x2 = inner_product_real(psi, x2_psi, -10.0, 10.0, 10000);
        assert!((expect_x2 - 0.25).abs() < 1e-4, "⟨x²⟩ = {}", expect_x2);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__inner_product.rs
