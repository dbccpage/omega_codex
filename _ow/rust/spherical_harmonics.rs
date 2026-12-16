// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l016_2__spherical_harmonics.rs bytes=12431 sha256=f8ac15463f02f34527674b7fa8fc42b6e6a9c8242f415cbea765fb9528f972a6
//! --- yaml
//! title: spherical_harmonics
//! status: Coal
//! invariance_level: Tier 1
//! logic_system: Orthogonal Polynomials / Angular Momentum
//! substrate: Rust
//! ---
//! # L016_2 — Spherical Harmonics Yₗᵐ(θ, φ)
//!
//! Extends the Legendre polynomial primitive (L016_2::legendre) to:
//!   1. Associated Legendre polynomials Pₗᵐ(x)
//!   2. Real spherical harmonics Yₗᵐ(θ, φ)
//!
//! These are the angular basis functions for atomic orbital expansion.
//! Every hydrogen-like orbital ψₙₗₘ = Rₙₗ(r) · Yₗᵐ(θ, φ).
//!
//! Tower bridges:
//!   down → L016_2::legendre (Pₙ recurrence)
//!   up   → L058_1::quantum_chemistry_chain (atomic orbital basis)

use super::legendre::legendre;

// ═══════════════════════════════════════════════════════════════════
// Associated Legendre Polynomials Pₗᵐ(x)
// ═══════════════════════════════════════════════════════════════════

/// Associated Legendre polynomial Pₗᵐ(x) for m ≥ 0.
///
/// Uses the identity:
///   Pₗᵐ(x) = (-1)^m (1-x²)^{m/2} · dᵐ/dxᵐ Pₗ(x)
///
/// Computed via upward recurrence in l at fixed m:
///   Pₘₘ(x) = (-1)^m (2m-1)!! (1-x²)^{m/2}
///   P_{m+1,m}(x) = x(2m+1) Pₘₘ(x)
///   (l-m)Pₗᵐ = x(2l-1)P_{l-1,m} - (l+m-1)P_{l-2,m}
pub fn associated_legendre(l: u32, m: i32, x: f64) -> f64 {
    let m_abs = m.unsigned_abs();

    if m_abs > l {
        return 0.0;
    }

    // For negative m, use:  Pₗ⁻ᵐ = (-1)^m (l-m)!/(l+m)! Pₗᵐ
    if m < 0 {
        let sign = if m_abs % 2 == 0 { 1.0 } else { -1.0 };
        let ratio = factorial_ratio(l, m_abs);
        return sign * ratio * associated_legendre(l, m_abs as i32, x);
    }

    let m_u = m_abs;

    // Sector value: Pₘₘ(x) = (-1)^m (2m-1)!! (1-x²)^{m/2}
    let mut pmm = 1.0_f64;
    if m_u > 0 {
        let sin_theta = (1.0 - x * x).max(0.0).sqrt();
        let mut fact = 1.0;
        for i in 1..=m_u {
            fact *= (2 * i - 1) as f64;
        }
        pmm = if m_u % 2 == 0 { fact } else { -fact } * sin_theta.powi(m_u as i32);
    }

    if l == m_u {
        return pmm;
    }

    // P_{m+1,m}(x) = x(2m+1) Pₘₘ(x)
    let mut pmm1 = x * (2 * m_u + 1) as f64 * pmm;

    if l == m_u + 1 {
        return pmm1;
    }

    // Upward recurrence in l
    let mut result = 0.0;
    for ll in (m_u + 2)..=l {
        result = (x * (2 * ll - 1) as f64 * pmm1 - (ll + m_u - 1) as f64 * pmm) / (ll - m_u) as f64;
        pmm = pmm1;
        pmm1 = result;
    }
    result
}

/// (l-|m|)! / (l+|m|)! used in negative-m conversion.
fn factorial_ratio(l: u32, m: u32) -> f64 {
    // (l-m)! / (l+m)! = 1/((l-m+1)(l-m+2)...(l+m))
    let mut ratio = 1.0;
    for k in (l - m + 1)..=(l + m) {
        ratio /= k as f64;
    }
    ratio
}

// ═══════════════════════════════════════════════════════════════════
// Real Spherical Harmonics Yₗᵐ(θ, φ)
// ═══════════════════════════════════════════════════════════════════

/// Normalization factor Nₗᵐ = √((2l+1)/(4π) · (l-|m|)!/(l+|m|)!).
fn normalization(l: u32, m_abs: u32) -> f64 {
    let prefactor = (2 * l + 1) as f64 / (4.0 * std::f64::consts::PI);
    let ratio = factorial_ratio(l, m_abs);
    (prefactor * ratio).sqrt()
}

/// Real spherical harmonic Yₗᵐ(θ, φ).
///
/// Convention (quantum chemistry / Condon-Shortley):
///   m > 0:  Yₗᵐ = √2 · Nₗᵐ · Pₗᵐ(cosθ) · cos(mφ)
///   m = 0:  Yₗ⁰ = Nₗ⁰ · Pₗ(cosθ)
///   m < 0:  Yₗᵐ = √2 · Nₗ|ᵐ| · Pₗ|ᵐ|(cosθ) · sin(|m|φ)
///
/// This gives the s, p, d, f orbitals:
///   l=0: s orbital (1 component)
///   l=1: pₓ, p_y, p_z (3 components)
///   l=2: d orbitals (5 components)
///   l=3: f orbitals (7 components)
pub fn real_spherical_harmonic(l: u32, m: i32, theta: f64, phi: f64) -> f64 {
    let m_abs = m.unsigned_abs();
    if m_abs > l {
        return 0.0;
    }

    let cos_theta = theta.cos();
    let norm = normalization(l, m_abs);

    if m == 0 {
        norm * legendre(l, cos_theta)
    } else if m > 0 {
        let plm = associated_legendre(l, m, cos_theta);
        std::f64::consts::SQRT_2 * norm * plm * (m_abs as f64 * phi).cos()
    } else {
        let plm = associated_legendre(l, m_abs as i32, cos_theta);
        std::f64::consts::SQRT_2 * norm * plm * (m_abs as f64 * phi).sin()
    }
}

/// Number of spherical harmonics for angular momentum l: 2l+1.
pub fn num_harmonics(l: u32) -> u32 {
    2 * l + 1
}

/// Orbital label for quantum numbers (l, m).
pub fn orbital_label(l: u32, m: i32) -> &'static str {
    match (l, m) {
        (0, 0) => "s",
        (1, -1) => "p_y",
        (1, 0) => "p_z",
        (1, 1) => "p_x",
        (2, -2) => "d_xy",
        (2, -1) => "d_yz",
        (2, 0) => "d_z2",
        (2, 1) => "d_xz",
        (2, 2) => "d_x2-y2",
        (3, -3) => "f_y(3x2-y2)",
        (3, -2) => "f_xyz",
        (3, -1) => "f_yz2",
        (3, 0) => "f_z3",
        (3, 1) => "f_xz2",
        (3, 2) => "f_z(x2-y2)",
        (3, 3) => "f_x(x2-3y2)",
        _ => "?",
    }
}

// ═══════════════════════════════════════════════════════════════════
// Orthogonality Integration (numerical verification)
// ═══════════════════════════════════════════════════════════════════

/// Numerically integrate ∫∫ Yₗ₁ᵐ¹ · Yₗ₂ᵐ² sinθ dθ dφ over the unit sphere.
///
/// Returns a value ≈ δ_{l1,l2} δ_{m1,m2} for real spherical harmonics.
pub fn orthogonality_integral(
    l1: u32,
    m1: i32,
    l2: u32,
    m2: i32,
    n_theta: usize,
    n_phi: usize,
) -> f64 {
    let d_theta = std::f64::consts::PI / n_theta as f64;
    let d_phi = 2.0 * std::f64::consts::PI / n_phi as f64;
    let mut integral = 0.0;

    for i in 0..n_theta {
        let theta = (i as f64 + 0.5) * d_theta;
        let sin_theta = theta.sin();
        for j in 0..n_phi {
            let phi = (j as f64 + 0.5) * d_phi;
            let y1 = real_spherical_harmonic(l1, m1, theta, phi);
            let y2 = real_spherical_harmonic(l2, m2, theta, phi);
            integral += y1 * y2 * sin_theta * d_theta * d_phi;
        }
    }
    integral
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::f64::consts::PI;

    const TOL: f64 = 1e-10;

    #[test]
    fn test_associated_legendre_m0_equals_legendre() {
        // Pₗ⁰(x) = Pₗ(x)
        for l in 0..=5 {
            for &x in &[-0.9, -0.5, 0.0, 0.3, 0.8, 1.0] {
                let alp = associated_legendre(l, 0, x);
                let lp = legendre(l, x);
                assert!(
                    (alp - lp).abs() < TOL,
                    "P_{}^0({}) = {} != legendre = {}",
                    l,
                    x,
                    alp,
                    lp
                );
            }
        }
    }

    #[test]
    fn test_associated_legendre_known_values() {
        // P_1^1(x) = -(1-x²)^{1/2}
        let x = 0.5;
        let expected: f64 = -(1.0 - x * x).sqrt();
        let got = associated_legendre(1, 1, x);
        assert!(
            (got - expected).abs() < TOL,
            "P_1^1(0.5): expected {} got {}",
            expected,
            got
        );

        // P_2^1(x) = -3x(1-x²)^{1/2}
        let expected2 = -3.0 * x * (1.0 - x * x).sqrt();
        let got2 = associated_legendre(2, 1, x);
        assert!(
            (got2 - expected2).abs() < TOL,
            "P_2^1(0.5): expected {} got {}",
            expected2,
            got2
        );

        // P_2^2(x) = 3(1-x²)
        let expected3 = 3.0 * (1.0 - x * x);
        let got3 = associated_legendre(2, 2, x);
        assert!(
            (got3 - expected3).abs() < TOL,
            "P_2^2(0.5): expected {} got {}",
            expected3,
            got3
        );
    }

    #[test]
    fn test_m_exceeds_l_returns_zero() {
        assert_eq!(associated_legendre(2, 3, 0.5), 0.0);
        assert_eq!(associated_legendre(0, 1, 0.5), 0.0);
        assert_eq!(real_spherical_harmonic(1, 3, 1.0, 0.5), 0.0);
    }

    #[test]
    fn test_y00_is_constant() {
        // Y_0^0 = 1/(2√π) ≈ 0.28209...
        let expected = 1.0 / (2.0 * PI.sqrt());
        for &theta in &[0.1, 0.5, 1.0, 2.0, PI] {
            for &phi in &[0.0, 1.0, PI, 5.0] {
                let y = real_spherical_harmonic(0, 0, theta, phi);
                assert!(
                    (y - expected).abs() < TOL,
                    "Y_0^0({},{}) = {}, expected {}",
                    theta,
                    phi,
                    y,
                    expected
                );
            }
        }
    }

    #[test]
    fn test_y10_proportional_to_cos_theta() {
        // Y_1^0 = √(3/(4π)) cosθ
        let norm = (3.0 / (4.0 * PI)).sqrt();
        for &theta in &[0.1f64, 0.5f64, 1.0f64, 2.0f64] {
            let expected: f64 = norm * theta.cos();
            let got = real_spherical_harmonic(1, 0, theta, 0.0);
            assert!(
                (got - expected).abs() < TOL,
                "Y_1^0({},0) = {}, expected {}",
                theta,
                got,
                expected
            );
        }
    }

    #[test]
    fn test_orthogonality_same() {
        // ∫ |Y_l^m|² dΩ = 1
        let tol = 1e-3; // numerical integration tolerance
        for &(l, m) in &[(0, 0), (1, 0), (1, 1), (2, -1), (2, 0), (2, 2)] {
            let integral = orthogonality_integral(l, m, l, m, 200, 200);
            assert!(
                (integral - 1.0).abs() < tol,
                "∫|Y_{}^{}|² = {}, expected 1.0",
                l,
                m,
                integral
            );
        }
    }

    #[test]
    fn test_orthogonality_different() {
        // ∫ Y_l1^m1 · Y_l2^m2 dΩ = 0 for (l1,m1) ≠ (l2,m2)
        let tol = 1e-3;
        let pairs = [
            ((0, 0), (1, 0)),
            ((1, 0), (1, 1)),
            ((1, -1), (1, 1)),
            ((2, 0), (2, 1)),
            ((1, 0), (2, 0)),
        ];
        for &((l1, m1), (l2, m2)) in &pairs {
            let integral = orthogonality_integral(l1, m1, l2, m2, 200, 200);
            assert!(
                integral.abs() < tol,
                "∫ Y_{}^{} · Y_{}^{} = {}, expected 0.0",
                l1,
                m1,
                l2,
                m2,
                integral
            );
        }
    }

    #[test]
    fn test_num_harmonics() {
        assert_eq!(num_harmonics(0), 1); // s
        assert_eq!(num_harmonics(1), 3); // p
        assert_eq!(num_harmonics(2), 5); // d
        assert_eq!(num_harmonics(3), 7); // f
    }

    #[test]
    fn test_orbital_labels() {
        assert_eq!(orbital_label(0, 0), "s");
        assert_eq!(orbital_label(1, 0), "p_z");
        assert_eq!(orbital_label(1, 1), "p_x");
        assert_eq!(orbital_label(2, 0), "d_z2");
    }

    #[test]
    fn test_negative_m_relation() {
        // Pₗ⁻ᵐ = (-1)^m (l-m)!/(l+m)! Pₗᵐ
        let x = 0.6;
        let p2_neg1 = associated_legendre(2, -1, x);
        let p2_pos1 = associated_legendre(2, 1, x);
        let ratio = factorial_ratio(2, 1);
        let expected = -1.0 * ratio * p2_pos1; // (-1)^1
        assert!(
            (p2_neg1 - expected).abs() < TOL,
            "P_2^-1({}) = {}, expected {}",
            x,
            p2_neg1,
            expected
        );
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l016_2__spherical_harmonics.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__spherical_harmonics.rs bytes=8389 sha256=095fff97be49ff9d58f048e749e9e2ab1a15053a8d350ef1b790df9d3c596d40

use super::legendre::legendre;

pub fn associated_legendre(l: u32, m: i32, x: f64) -> f64 {
    let m_abs = m.unsigned_abs();

    if m_abs > l {
        return 0.0;
    }

    if m < 0 {
        let sign = if m_abs % 2 == 0 { 1.0 } else { -1.0 };
        let ratio = factorial_ratio(l, m_abs);
        return sign * ratio * associated_legendre(l, m_abs as i32, x);
    }

    let m_u = m_abs;

    let mut pmm = 1.0_f64;
    if m_u > 0 {
        let sin_theta = (1.0 - x * x).max(0.0).sqrt();
        let mut fact = 1.0;
        for i in 1..=m_u {
            fact *= (2 * i - 1) as f64;
        }
        pmm = if m_u % 2 == 0 { fact } else { -fact } * sin_theta.powi(m_u as i32);
    }

    if l == m_u {
        return pmm;
    }

    let mut pmm1 = x * (2 * m_u + 1) as f64 * pmm;

    if l == m_u + 1 {
        return pmm1;
    }

    let mut result = 0.0;
    for ll in (m_u + 2)..=l {
        result = (x * (2 * ll - 1) as f64 * pmm1 - (ll + m_u - 1) as f64 * pmm) / (ll - m_u) as f64;
        pmm = pmm1;
        pmm1 = result;
    }
    result
}

fn factorial_ratio(l: u32, m: u32) -> f64 {
    let mut ratio = 1.0;
    for k in (l - m + 1)..=(l + m) {
        ratio /= k as f64;
    }
    ratio
}

fn normalization(l: u32, m_abs: u32) -> f64 {
    let prefactor = (2 * l + 1) as f64 / (4.0 * std::f64::consts::PI);
    let ratio = factorial_ratio(l, m_abs);
    (prefactor * ratio).sqrt()
}

pub fn real_spherical_harmonic(l: u32, m: i32, theta: f64, phi: f64) -> f64 {
    let m_abs = m.unsigned_abs();
    if m_abs > l {
        return 0.0;
    }

    let cos_theta = theta.cos();
    let norm = normalization(l, m_abs);

    if m == 0 {
        norm * legendre(l, cos_theta)
    } else if m > 0 {
        let plm = associated_legendre(l, m, cos_theta);
        std::f64::consts::SQRT_2 * norm * plm * (m_abs as f64 * phi).cos()
    } else {
        let plm = associated_legendre(l, m_abs as i32, cos_theta);
        std::f64::consts::SQRT_2 * norm * plm * (m_abs as f64 * phi).sin()
    }
}

pub fn num_harmonics(l: u32) -> u32 {
    2 * l + 1
}

pub fn orbital_label(l: u32, m: i32) -> &'static str {
    match (l, m) {
        (0, 0) => "s",
        (1, -1) => "p_y",
        (1, 0) => "p_z",
        (1, 1) => "p_x",
        (2, -2) => "d_xy",
        (2, -1) => "d_yz",
        (2, 0) => "d_z2",
        (2, 1) => "d_xz",
        (2, 2) => "d_x2-y2",
        (3, -3) => "f_y(3x2-y2)",
        (3, -2) => "f_xyz",
        (3, -1) => "f_yz2",
        (3, 0) => "f_z3",
        (3, 1) => "f_xz2",
        (3, 2) => "f_z(x2-y2)",
        (3, 3) => "f_x(x2-3y2)",
        _ => "?",
    }
}

pub fn orthogonality_integral(
    l1: u32,
    m1: i32,
    l2: u32,
    m2: i32,
    n_theta: usize,
    n_phi: usize,
) -> f64 {
    let d_theta = std::f64::consts::PI / n_theta as f64;
    let d_phi = 2.0 * std::f64::consts::PI / n_phi as f64;
    let mut integral = 0.0;

    for i in 0..n_theta {
        let theta = (i as f64 + 0.5) * d_theta;
        let sin_theta = theta.sin();
        for j in 0..n_phi {
            let phi = (j as f64 + 0.5) * d_phi;
            let y1 = real_spherical_harmonic(l1, m1, theta, phi);
            let y2 = real_spherical_harmonic(l2, m2, theta, phi);
            integral += y1 * y2 * sin_theta * d_theta * d_phi;
        }
    }
    integral
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::f64::consts::PI;

    const TOL: f64 = 1e-10;

    #[test]
    fn test_associated_legendre_m0_equals_legendre() {
        for l in 0..=5 {
            for &x in &[-0.9, -0.5, 0.0, 0.3, 0.8, 1.0] {
                let alp = associated_legendre(l, 0, x);
                let lp = legendre(l, x);
                assert!(
                    (alp - lp).abs() < TOL,
                    "P_{}^0({}) = {} != legendre = {}",
                    l,
                    x,
                    alp,
                    lp
                );
            }
        }
    }

    #[test]
    fn test_associated_legendre_known_values() {
        let x = 0.5;
        let expected: f64 = -(1.0 - x * x).sqrt();
        let got = associated_legendre(1, 1, x);
        assert!(
            (got - expected).abs() < TOL,
            "P_1^1(0.5): expected {} got {}",
            expected,
            got
        );

        let expected2 = -3.0 * x * (1.0 - x * x).sqrt();
        let got2 = associated_legendre(2, 1, x);
        assert!(
            (got2 - expected2).abs() < TOL,
            "P_2^1(0.5): expected {} got {}",
            expected2,
            got2
        );

        let expected3 = 3.0 * (1.0 - x * x);
        let got3 = associated_legendre(2, 2, x);
        assert!(
            (got3 - expected3).abs() < TOL,
            "P_2^2(0.5): expected {} got {}",
            expected3,
            got3
        );
    }

    #[test]
    fn test_m_exceeds_l_returns_zero() {
        assert_eq!(associated_legendre(2, 3, 0.5), 0.0);
        assert_eq!(associated_legendre(0, 1, 0.5), 0.0);
        assert_eq!(real_spherical_harmonic(1, 3, 1.0, 0.5), 0.0);
    }

    #[test]
    fn test_y00_is_constant() {
        let expected = 1.0 / (2.0 * PI.sqrt());
        for &theta in &[0.1, 0.5, 1.0, 2.0, PI] {
            for &phi in &[0.0, 1.0, PI, 5.0] {
                let y = real_spherical_harmonic(0, 0, theta, phi);
                assert!(
                    (y - expected).abs() < TOL,
                    "Y_0^0({},{}) = {}, expected {}",
                    theta,
                    phi,
                    y,
                    expected
                );
            }
        }
    }

    #[test]
    fn test_y10_proportional_to_cos_theta() {
        let norm = (3.0 / (4.0 * PI)).sqrt();
        for &theta in &[0.1f64, 0.5f64, 1.0f64, 2.0f64] {
            let expected: f64 = norm * theta.cos();
            let got = real_spherical_harmonic(1, 0, theta, 0.0);
            assert!(
                (got - expected).abs() < TOL,
                "Y_1^0({},0) = {}, expected {}",
                theta,
                got,
                expected
            );
        }
    }

    #[test]
    fn test_orthogonality_same() {
        let tol = 1e-3; // numerical integration tolerance
        for &(l, m) in &[(0, 0), (1, 0), (1, 1), (2, -1), (2, 0), (2, 2)] {
            let integral = orthogonality_integral(l, m, l, m, 200, 200);
            assert!(
                (integral - 1.0).abs() < tol,
                "∫|Y_{}^{}|² = {}, expected 1.0",
                l,
                m,
                integral
            );
        }
    }

    #[test]
    fn test_orthogonality_different() {
        let tol = 1e-3;
        let pairs = [
            ((0, 0), (1, 0)),
            ((1, 0), (1, 1)),
            ((1, -1), (1, 1)),
            ((2, 0), (2, 1)),
            ((1, 0), (2, 0)),
        ];
        for &((l1, m1), (l2, m2)) in &pairs {
            let integral = orthogonality_integral(l1, m1, l2, m2, 200, 200);
            assert!(
                integral.abs() < tol,
                "∫ Y_{}^{} · Y_{}^{} = {}, expected 0.0",
                l1,
                m1,
                l2,
                m2,
                integral
            );
        }
    }

    #[test]
    fn test_num_harmonics() {
        assert_eq!(num_harmonics(0), 1); // s
        assert_eq!(num_harmonics(1), 3); // p
        assert_eq!(num_harmonics(2), 5); // d
        assert_eq!(num_harmonics(3), 7); // f
    }

    #[test]
    fn test_orbital_labels() {
        assert_eq!(orbital_label(0, 0), "s");
        assert_eq!(orbital_label(1, 0), "p_z");
        assert_eq!(orbital_label(1, 1), "p_x");
        assert_eq!(orbital_label(2, 0), "d_z2");
    }

    #[test]
    fn test_negative_m_relation() {
        let x = 0.6;
        let p2_neg1 = associated_legendre(2, -1, x);
        let p2_pos1 = associated_legendre(2, 1, x);
        let ratio = factorial_ratio(2, 1);
        let expected = -1.0 * ratio * p2_pos1; // (-1)^1
        assert!(
            (p2_neg1 - expected).abs() < TOL,
            "P_2^-1({}) = {}, expected {}",
            x,
            p2_neg1,
            expected
        );
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__spherical_harmonics.rs
