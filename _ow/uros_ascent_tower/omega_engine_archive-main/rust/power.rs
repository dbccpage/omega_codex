// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l001__power.rs bytes=2809 sha256=9f04804fec213ce6902543f68621099af0f98e31234731ea038825c24899468e
//! --- yaml
//! title: power
//! file_name: power.rs
//! status: Coal
//! invariance_level: Tier 0
//! logic_system: Multiplication — Repeated Composition
//! substrate: Rust
//! version: 2
//! ---
//! # L001 — Power (Algebraic Primitive)
//!
//! **Tier-0 pure algebraic primitive.** The only thing here is:
//! ```
//! xⁿ = x · x · · · · · x   (n times)
//! ```
//! This IS repeated composition (L000) applied to multiplication.
//!
//! **What does NOT belong here:**
//! - Power series: lives at `l0010/series.rs` (needs addition + iteration)
//! - exp/ln: lives at `l016/special.rs` (needs limits/integration)
//!
//! **Tower bridge policy:**
//! - down → l000/comp.rs (pow_u = iterate(×x, 1, n))
//! - up → l0010 (polynomial evaluation = iterated mul + add)

/// Integer exponentiation: xⁿ for n: u32. Uses fast doubling (O(log n)).
/// The true Tier-0 primitive: pure repeated multiplication.
pub fn pow_u(base: f64, exp: u32) -> f64 {
    if exp == 0 {
        return 1.0;
    }
    let mut result = 1.0;
    let mut b = base;
    let mut e = exp;
    while e > 0 {
        if e & 1 == 1 {
            result *= b;
        }
        b *= b;
        e >>= 1;
    }
    result
}

/// Signed integer exponentiation: xⁿ for n: i32. Handles negative exponents.
pub fn pow_i(base: f64, exp: i32) -> f64 {
    if exp >= 0 {
        pow_u(base, exp as u32)
    } else {
        1.0 / pow_u(base, (-exp) as u32)
    }
}

/// Real-valued exponentiation: x^α for α ∈ ℝ.
/// The general power operator. pow_u and pow_i are special cases.
/// Needed for: normalization constants (2/π)^{1/4}, fractional roots,
/// Gamma function integrands t^{s-1}, quantum ladder operator prefactors.
///
/// Domain: base > 0, or base = 0 ∧ exp > 0, or base < 0 ∧ exp ∈ ℤ.
pub fn pow_f(base: f64, exp: f64) -> f64 {
    base.powf(exp)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_pow_u_basic() {
        assert!((pow_u(2.0, 10) - 1024.0).abs() < 1e-10);
        assert!((pow_u(3.0, 0) - 1.0).abs() < 1e-10);
        assert!((pow_u(2.0, 1) - 2.0).abs() < 1e-10);
    }

    #[test]
    fn test_pow_i_negative() {
        assert!((pow_i(2.0, -3) - 0.125).abs() < 1e-10);
        assert!((pow_i(5.0, 0) - 1.0).abs() < 1e-10);
    }

    #[test]
    fn test_pow_mod_from_l001_2() {
        use crate::ascent::lambdas::l001_2::mod_pow::pow_mod;
        assert_eq!(pow_mod(2, 10, 1000), 24); // 1024 mod 1000
    }

    #[test]
    fn test_iterate_connection() {
        // pow_u(2, 5) = iterate(×2, 1, 5) — connects to ontology/composition.rs
        let by_iterate = (0..5).fold(1.0f64, |acc, _| acc * 2.0);
        assert!((pow_u(2.0, 5) - by_iterate).abs() < 1e-10);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l001__power.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__power.rs bytes=1347 sha256=c40fbb7daa48b211fdc2ad55a131bba6e10fc3f24e6d897d7218896b79463ebb

pub fn pow_u(base: f64, exp: u32) -> f64 {
    if exp == 0 {
        return 1.0;
    }
    let mut result = 1.0;
    let mut b = base;
    let mut e = exp;
    while e > 0 {
        if e & 1 == 1 {
            result *= b;
        }
        b *= b;
        e >>= 1;
    }
    result
}

pub fn pow_i(base: f64, exp: i32) -> f64 {
    if exp >= 0 {
        pow_u(base, exp as u32)
    } else {
        1.0 / pow_u(base, (-exp) as u32)
    }
}

pub fn pow_f(base: f64, exp: f64) -> f64 {
    base.powf(exp)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_pow_u_basic() {
        assert!((pow_u(2.0, 10) - 1024.0).abs() < 1e-10);
        assert!((pow_u(3.0, 0) - 1.0).abs() < 1e-10);
        assert!((pow_u(2.0, 1) - 2.0).abs() < 1e-10);
    }

    #[test]
    fn test_pow_i_negative() {
        assert!((pow_i(2.0, -3) - 0.125).abs() < 1e-10);
        assert!((pow_i(5.0, 0) - 1.0).abs() < 1e-10);
    }

    #[test]
    fn test_pow_mod_from_l001_2() {
        use crate::ascent::lambdas::l001_2::mod_pow::pow_mod;
        assert_eq!(pow_mod(2, 10, 1000), 24); // 1024 mod 1000
    }

    #[test]
    fn test_iterate_connection() {
        let by_iterate = (0..5).fold(1.0f64, |acc, _| acc * 2.0);
        assert!((pow_u(2.0, 5) - by_iterate).abs() < 1e-10);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__power.rs
