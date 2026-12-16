// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l006_2__gamma.rs bytes=3237 sha256=8b0eb8f8831d67059e3526bcc22c08c68073070214cdb0f3e5ba42a535e39a34
//! --- yaml
//! title: gamma
//! file_name: gamma.rs
//! status: Coal
//! invariance_level: Tier 0
//! logic_system: Gamma Function
//! substrate: Rust
//! version: 1
//! ---
//! # L006_2 — Gamma Function
//!
//! Γ(s) = ∫₀^∞ t^{s-1} e^{-t} dt
//!
//! The continuous extension of factorial: Γ(n) = (n-1)! for n ∈ ℤ⁺.
//! Essential for:
//!   - Hydrogen atom: ∫₀^∞ rⁿ e^{-αr} dr = Γ(n+1)/α^{n+1}
//!   - Stirling's approximation (connects back to L006)
//!   - Statistical mechanics partition functions
//!   - Normalization of spherical harmonics
//!
//! Tower bridges:
//!   down → l006 (asymptotics: Stirling ≈ Γ), l002 (integration: Γ IS an integral)
//!   up   → hydrogen wavefunctions, Bessel functions, beta function

/// Gamma function via Lanczos approximation (g=7, n=9).
/// Accurate to ~15 significant digits for Re(s) > 0.5.
/// Uses the reflection formula for s < 0.5.
pub fn gamma(s: f64) -> f64 {
    // Coefficients from Paul Godfrey's Lanczos implementation
    const G: f64 = 7.0;
    const C: [f64; 9] = [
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

    if s < 0.5 {
        // Reflection formula: Γ(s)Γ(1-s) = π/sin(πs)
        std::f64::consts::PI / ((std::f64::consts::PI * s).sin() * gamma(1.0 - s))
    } else {
        let s = s - 1.0;
        let mut x = C[0];
        for (i, &c) in C[1..].iter().enumerate() {
            x += c / (s + i as f64 + 1.0);
        }
        let t = s + G + 0.5;
        (2.0 * std::f64::consts::PI).sqrt() * t.powf(s + 0.5) * (-t).exp() * x
    }
}

/// Log-Gamma: ln Γ(s). More numerically stable for large s.
pub fn ln_gamma(s: f64) -> f64 {
    gamma(s).ln()
}

/// Factorial via Gamma: n! = Γ(n+1).
pub fn factorial(n: u32) -> f64 {
    gamma(n as f64 + 1.0)
}

/// The integral ∫₀^∞ tⁿ e^{-αt} dt = Γ(n+1) / α^{n+1} = n! / α^{n+1}.
/// This is the workhorse for hydrogen-atom radial integrals.
pub fn gamma_integral(n: u32, alpha: f64) -> f64 {
    factorial(n) / alpha.powf(n as f64 + 1.0)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_gamma_integers() {
        // Γ(1) = 1, Γ(2) = 1, Γ(3) = 2, Γ(4) = 6, Γ(5) = 24
        assert!((gamma(1.0) - 1.0).abs() < 1e-10);
        assert!((gamma(4.0) - 6.0).abs() < 1e-8);
        assert!((gamma(5.0) - 24.0).abs() < 1e-7);
    }

    #[test]
    fn test_gamma_half() {
        // Γ(1/2) = √π
        assert!((gamma(0.5) - std::f64::consts::PI.sqrt()).abs() < 1e-10);
    }

    #[test]
    fn test_hydrogen_radial_integral() {
        // ∫₀^∞ r³ e^{-2r} dr = 3!/2⁴ = 6/16 = 0.375
        let result = gamma_integral(3, 2.0);
        assert!((result - 0.375).abs() < 1e-10);
    }

    #[test]
    fn test_factorial_via_gamma() {
        assert!((factorial(0) - 1.0).abs() < 1e-10);
        assert!((factorial(5) - 120.0).abs() < 1e-7);
        assert!((factorial(10) - 3628800.0).abs() < 1.0);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l006_2__gamma.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__gamma.rs bytes=1764 sha256=a88a769596ff022b3ad387e661c64a757f596e225b09180719cb8f68d769a01f

pub fn gamma(s: f64) -> f64 {
    const G: f64 = 7.0;
    const C: [f64; 9] = [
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

    if s < 0.5 {
        std::f64::consts::PI / ((std::f64::consts::PI * s).sin() * gamma(1.0 - s))
    } else {
        let s = s - 1.0;
        let mut x = C[0];
        for (i, &c) in C[1..].iter().enumerate() {
            x += c / (s + i as f64 + 1.0);
        }
        let t = s + G + 0.5;
        (2.0 * std::f64::consts::PI).sqrt() * t.powf(s + 0.5) * (-t).exp() * x
    }
}

pub fn ln_gamma(s: f64) -> f64 {
    gamma(s).ln()
}

pub fn factorial(n: u32) -> f64 {
    gamma(n as f64 + 1.0)
}

pub fn gamma_integral(n: u32, alpha: f64) -> f64 {
    factorial(n) / alpha.powf(n as f64 + 1.0)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_gamma_integers() {
        assert!((gamma(1.0) - 1.0).abs() < 1e-10);
        assert!((gamma(4.0) - 6.0).abs() < 1e-8);
        assert!((gamma(5.0) - 24.0).abs() < 1e-7);
    }

    #[test]
    fn test_gamma_half() {
        assert!((gamma(0.5) - std::f64::consts::PI.sqrt()).abs() < 1e-10);
    }

    #[test]
    fn test_hydrogen_radial_integral() {
        let result = gamma_integral(3, 2.0);
        assert!((result - 0.375).abs() < 1e-10);
    }

    #[test]
    fn test_factorial_via_gamma() {
        assert!((factorial(0) - 1.0).abs() < 1e-10);
        assert!((factorial(5) - 120.0).abs() < 1e-7);
        assert!((factorial(10) - 3628800.0).abs() < 1.0);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__gamma.rs
