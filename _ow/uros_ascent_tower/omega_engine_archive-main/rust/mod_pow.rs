// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l001_2__mod_pow.rs bytes=2108 sha256=5057148a2a4cc44329c98bbdb78bc830258e42e80fe2519c0739d2bf982e4397
//! --- yaml
//! title: mod_pow
//! file_name: mod_pow.rs
//! status: Coal
//! invariance_level: Tier 1
//! logic_system: Modular Exponentiation
//! substrate: Rust
//! version: 1
//! ---
//! # L001_2 — Modular Exponentiation (Interim Lambda)
//!
//! **Interim Lambda extracted from L001 (power.rs) — audit repair.**
//!
//! `pow_mod` is modular exponentiation over ℤ/mℤ (u64), a number-theoretic
//! primitive distinct from L001's real-valued algebraic exponentiation.
//! Same fast-doubling algorithm, different ring.
//!
//! Tower bridges:
//!   down → l001 (same squaring pattern over a different ring)
//!   down → ascent/theory/ontology/composition.rs (iterate pattern)
//!   up   → l025 (Number Theory: Fermat, Miller-Rabin, RSA)

/// Modular exponentiation: base^exp mod modulus, computed via fast doubling (O(log exp)).
///
/// This is the canonical building block for modular arithmetic:
/// Fermat's little theorem, Miller-Rabin primality, RSA, discrete logarithm.
///
/// Operates on u64 (not f64) — a fundamentally different ring from L001's pow_u.
pub fn pow_mod(mut base: u64, mut exp: u64, modulus: u64) -> u64 {
    let mut result = 1u64;
    base %= modulus;
    while exp > 0 {
        if exp & 1 == 1 {
            result = result * base % modulus;
        }
        exp >>= 1;
        base = base * base % modulus;
    }
    result
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_pow_mod() {
        assert_eq!(pow_mod(2, 10, 1000), 24); // 1024 mod 1000
    }

    #[test]
    fn test_pow_mod_fermat() {
        // Fermat's little theorem: a^(p-1) ≡ 1 (mod p) for prime p, gcd(a,p)=1
        assert_eq!(pow_mod(2, 12, 13), 1); // 2^12 mod 13 = 1
        assert_eq!(pow_mod(3, 6, 7), 1); // 3^6  mod 7  = 1
    }

    #[test]
    fn test_pow_mod_identity() {
        // a^0 mod m = 1 for any a, m > 1
        assert_eq!(pow_mod(12345, 0, 97), 1);
    }

    #[test]
    fn test_pow_mod_one() {
        // a^1 mod m = a mod m
        assert_eq!(pow_mod(50, 1, 97), 50);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l001_2__mod_pow.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__mod_pow.rs bytes=846 sha256=5c6678ac6524c32ae3eb04050de4b003ba5c57ac426431a1ca6881505b8e6a93

pub fn pow_mod(mut base: u64, mut exp: u64, modulus: u64) -> u64 {
    let mut result = 1u64;
    base %= modulus;
    while exp > 0 {
        if exp & 1 == 1 {
            result = result * base % modulus;
        }
        exp >>= 1;
        base = base * base % modulus;
    }
    result
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_pow_mod() {
        assert_eq!(pow_mod(2, 10, 1000), 24); // 1024 mod 1000
    }

    #[test]
    fn test_pow_mod_fermat() {
        assert_eq!(pow_mod(2, 12, 13), 1); // 2^12 mod 13 = 1
        assert_eq!(pow_mod(3, 6, 7), 1); // 3^6  mod 7  = 1
    }

    #[test]
    fn test_pow_mod_identity() {
        assert_eq!(pow_mod(12345, 0, 97), 1);
    }

    #[test]
    fn test_pow_mod_one() {
        assert_eq!(pow_mod(50, 1, 97), 50);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__mod_pow.rs
