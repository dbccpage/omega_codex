//! --- yaml
//! title: complex
//! file_name: complex.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/ascent/lambdas/l009/complex.rs
//! status: Coal
//! invariance_level: Tier 0
//! logic_system: Complex Numbers
//! substrate: Rust
//! version: 3
//! ---
//! # L009 — Complex Numbers ℂ
//!
//! The complex field ℂ = ℝ[i]/(i²+1). Foundation for:
//! - All quantum mechanics (Hilbert spaces over ℂ)
//! - Holonomy (U(1) = {e^{iθ}} ⊂ ℂ*)
//! - Fourier (complex exponentials e^{iωt})
//!
//! NOTE: `C64` body currently lives at `l097/sbe/complex.rs`.
//! This module re-exports it, but the CORRECT Tower direction is:
//!   l009 owns C64 → l097 re-exports from l009
//!
//! AUDIT H¹ TEAR (deferred): This is a dependency inversion.
//! l009 (Tier 0) depending on l097 (Tier 2+) violates the downward-only
//! dependency rule. Repair requires migrating the C64 struct body here
//! and updating l097/sbe/complex.rs to `pub use crate::ascent::lambdas::l009::complex::C64`.
//! Blocked on: touching L097/SBE has high blast radius (many dependents).
//! Scheduled for: next major SBE refactor sprint.
//!
//! Tower bridges:
//!   down → l001 (power series for exp), l008 (Fourier = ℂ exponentials)
//!   up   → l013 (ℂ-linear algebra), l097/sbe (C64 everywhere)

// H¹-TEAR: dependency inversion — l097 should re-export from here, not vice versa.
// See audit note above. Migration deferred.
pub use crate::ascent::lambdas::l097::sbe::complex::C64;

/// Euler's formula: e^{iθ} = cos θ + i sin θ.
/// The canonical U(1) group element. Feeds into l172/holonomy.rs.
pub fn euler(theta: f64) -> C64 {
    C64 {
        re: theta.cos(),
        im: theta.sin(),
    }
}

/// Complex conjugate: z* = a - bi.
pub fn conj(z: C64) -> C64 {
    C64 {
        re: z.re,
        im: -z.im,
    }
}

/// Complex modulus: |z| = √(a² + b²).
pub fn modulus(z: C64) -> f64 {
    (z.re * z.re + z.im * z.im).sqrt()
}

/// Argument (phase): arg(z) = atan2(b, a) ∈ (-π, π].
pub fn arg(z: C64) -> f64 {
    z.im.atan2(z.re)
}

/// Polar form: z = r·e^{iθ}.
pub fn polar(r: f64, theta: f64) -> C64 {
    C64 {
        re: r * theta.cos(),
        im: r * theta.sin(),
    }
}

/// Complex exponential: exp(z) = e^a · (cos b + i sin b).
pub fn exp_c(z: C64) -> C64 {
    let scale = z.re.exp();
    C64 {
        re: scale * z.im.cos(),
        im: scale * z.im.sin(),
    }
}

/// Complex logarithm (principal branch): ln(z) = ln|z| + i·arg(z).
pub fn ln_c(z: C64) -> C64 {
    C64 {
        re: modulus(z).ln(),
        im: arg(z),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_euler_unit_circle() {
        let z = euler(std::f64::consts::PI / 2.0);
        assert!((z.re - 0.0).abs() < 1e-10); // cos(π/2) = 0
        assert!((z.im - 1.0).abs() < 1e-10); // sin(π/2) = 1
    }

    #[test]
    fn test_euler_identity() {
        // e^{iπ} + 1 = 0
        let z = euler(std::f64::consts::PI);
        assert!((z.re + 1.0).abs() < 1e-10); // e^{iπ} = -1
        assert!(z.im.abs() < 1e-10);
    }

    #[test]
    fn test_modulus() {
        let z = C64 { re: 3.0, im: 4.0 };
        assert!((modulus(z) - 5.0).abs() < 1e-10);
    }

    #[test]
    fn test_polar_roundtrip() {
        let z = polar(2.0, 1.0);
        assert!((modulus(z) - 2.0).abs() < 1e-10);
        assert!((arg(z) - 1.0).abs() < 1e-10);
    }
}
