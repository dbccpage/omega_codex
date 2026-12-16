// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l016__special.rs bytes=2866 sha256=332922a6e12b46c03d2fa42f6577ec081c7beedd7a63e8f8a511d48b09cfcead
//! --- yaml
//! title: special
//! status: Coal
//! invariance_level: Tier 1
//! logic_system: Special Functions
//! substrate: Rust
//! ---
//! # L016 — Special Functions
//!
//! Functions that arise naturally from differential equations and physics:
//! Gamma, Beta, Bessel (crude), error function, Legendre polynomials.
//! These are the "atoms" of analytic special function theory.
//!
//! Tower bridges:
//!   down → l001 (power series), l002 (integral representations)
//!   up   → l015 (entropy via Gamma), l097 (quantum statistics)

use std::f64::consts::PI;

/// Gamma function via Lanczos approximation. Γ(n) = (n-1)! for integers.
pub fn gamma(z: f64) -> f64 {
    if z < 0.5 {
        PI / ((PI * z).sin() * gamma(1.0 - z))
    } else {
        let g = 7.0;
        let c = [
            0.99999999999980993,
            676.5203681218851,
            -1259.1392167224028,
            771.32342877765313,
            -176.61502916214059,
            12.507343278686905,
            -0.13857109526572012,
            9.9843695780195716e-6,
            1.5056327351493116e-7,
        ];
        let mut x = c[0];
        let z = z - 1.0;
        for (i, &ci) in c[1..].iter().enumerate() {
            x += ci / (z + i as f64 + 1.0);
        }
        let t = z + g + 0.5;
        (2.0 * PI).sqrt() * t.powf(z + 0.5) * (-t).exp() * x
    }
}

/// Beta function: B(a,b) = Γ(a)Γ(b)/Γ(a+b).
pub fn beta(a: f64, b: f64) -> f64 {
    gamma(a) * gamma(b) / gamma(a + b)
}

// error function: EXTRACTED to l016_1/erf.rs (Tower audit repair).
pub use crate::ascent::algebra::lambdas::l016_1::erf::{erf, erfc};

// orthogonal polynomials: EXTRACTED to l016_2/legendre.rs (Tower audit repair).
pub use crate::ascent::algebra::lambdas::l016_2::legendre::legendre;

/// Digamma function ψ(x) = Γ'(x)/Γ(x) via asymptotic series (x > 6).
pub fn digamma(mut x: f64) -> f64 {
    let mut result = 0.0;
    while x < 6.0 {
        result -= 1.0 / x;
        x += 1.0;
    }
    result + x.ln() - 1.0 / (2.0 * x) - 1.0 / (12.0 * x * x) + 1.0 / (120.0 * x.powi(4))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_gamma_integers() {
        assert!((gamma(1.0) - 1.0).abs() < 1e-8); // 0! = 1
        assert!((gamma(5.0) - 24.0).abs() < 1e-6); // 4! = 24
        assert!((gamma(0.5) - PI.sqrt()).abs() < 1e-8); // Γ(1/2) = √π
    }

    #[test]
    fn test_erf_bounds() {
        assert!(erf(0.0).abs() < 1e-10);
        assert!((erf(10.0) - 1.0).abs() < 1e-6);
    }

    #[test]
    fn test_legendre_orthogonality_check() {
        // P₀(0)=1, P₁(0)=0, P₂(0)=-0.5
        assert!((legendre(0, 0.0) - 1.0).abs() < 1e-10);
        assert!(legendre(1, 0.0).abs() < 1e-10);
        assert!((legendre(2, 0.0) + 0.5).abs() < 1e-10);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l016__special.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__special.rs bytes=1906 sha256=e1b2087bf0936139d96c8615367c54801772cd6480490c8b77c53c3ac4b6dfd8

use std::f64::consts::PI;

pub fn gamma(z: f64) -> f64 {
    if z < 0.5 {
        PI / ((PI * z).sin() * gamma(1.0 - z))
    } else {
        let g = 7.0;
        let c = [
            0.99999999999980993,
            676.5203681218851,
            -1259.1392167224028,
            771.32342877765313,
            -176.61502916214059,
            12.507343278686905,
            -0.13857109526572012,
            9.9843695780195716e-6,
            1.5056327351493116e-7,
        ];
        let mut x = c[0];
        let z = z - 1.0;
        for (i, &ci) in c[1..].iter().enumerate() {
            x += ci / (z + i as f64 + 1.0);
        }
        let t = z + g + 0.5;
        (2.0 * PI).sqrt() * t.powf(z + 0.5) * (-t).exp() * x
    }
}

pub fn beta(a: f64, b: f64) -> f64 {
    gamma(a) * gamma(b) / gamma(a + b)
}

pub use crate::ascent::algebra::lambdas::l016_1::erf::{erf, erfc};

pub use crate::ascent::algebra::lambdas::l016_2::legendre::legendre;

pub fn digamma(mut x: f64) -> f64 {
    let mut result = 0.0;
    while x < 6.0 {
        result -= 1.0 / x;
        x += 1.0;
    }
    result + x.ln() - 1.0 / (2.0 * x) - 1.0 / (12.0 * x * x) + 1.0 / (120.0 * x.powi(4))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_gamma_integers() {
        assert!((gamma(1.0) - 1.0).abs() < 1e-8); // 0! = 1
        assert!((gamma(5.0) - 24.0).abs() < 1e-6); // 4! = 24
        assert!((gamma(0.5) - PI.sqrt()).abs() < 1e-8); // Γ(1/2) = √π
    }

    #[test]
    fn test_erf_bounds() {
        assert!(erf(0.0).abs() < 1e-10);
        assert!((erf(10.0) - 1.0).abs() < 1e-6);
    }

    #[test]
    fn test_legendre_orthogonality_check() {
        assert!((legendre(0, 0.0) - 1.0).abs() < 1e-10);
        assert!(legendre(1, 0.0).abs() < 1e-10);
        assert!((legendre(2, 0.0) + 0.5).abs() < 1e-10);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__special.rs
