// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l038__analnum.rs bytes=3389 sha256=13ebc43da713609a3ac2dabf3718d01bd71275e364d7c439d8f77b1ba226b66e
//! --- yaml
//! title: analnum
//! status: Coal
//! invariance_level: Tier 3
//! logic_system: Analytic Number Theory
//! substrate: Rust
//! ---
//! # L038 — Analytic Number Theory
//!
//! Number theory via complex analysis: Riemann zeta function, prime counting,
//! L-functions, Dirichlet series. Where analysis meets arithmetic.
//!
//! Tower bridges:
//!   down → l037 (primes), l009 (complex numbers for ζ(s) with Re(s)>1)
//!   up   → l108 (Riemann hypothesis connects to random matrix theory)

/// Riemann zeta function for real s > 1: ζ(s) = Σ n^{-s}.
/// Euler product: ζ(s) = Π_{p prime} 1/(1-p^{-s}).
pub fn zeta_real(s: f64, terms: u64) -> f64 {
    assert!(s > 1.0, "ζ(s) only converges for Re(s) > 1");
    (1..=terms).map(|n| (n as f64).powf(-s)).sum()
}

/// Prime counting function π(x) via sieve count.
pub fn prime_pi(x: usize) -> usize {
    // Reuse sieve from l037
    if x < 2 {
        return 0;
    }
    let mut is_p = vec![true; x + 1];
    is_p[0] = false;
    is_p[1] = false;
    let mut i = 2;
    while i * i <= x {
        if is_p[i] {
            let mut j = i * i;
            while j <= x {
                is_p[j] = false;
                j += i;
            }
        }
        i += 1;
    }
    is_p.iter().filter(|&&p| p).count()
}

/// Prime Number Theorem approximation: π(x) ≈ x / ln(x).
pub fn pnt_approximation(x: f64) -> f64 {
    x / x.ln()
}

/// Li(x) = ∫₂ˣ dt/ln(t) — better approximation to π(x).
pub fn li(x: f64) -> f64 {
    use crate::ascent::lambdas::l002::integral::gauss_legendre5;
    gauss_legendre5(|t| if t > 1.0 { 1.0 / t.ln() } else { 0.0 }, 2.0, x)
}

/// Dirichlet L-function L(s, χ) = Σ χ(n)/nˢ for a character χ: ℤ → {-1,0,1}.
/// Simplified: χ = Legendre symbol (n/p) for prime p.
pub fn dirichlet_l_real(s: f64, chi: impl Fn(u64) -> i64, terms: u64) -> f64 {
    (1..=terms)
        .map(|n| chi(n) as f64 / (n as f64).powf(s))
        .sum()
}

/// Mertens function M(n) = Σ_{k≤n} μ(k) where μ is Möbius function.
/// μ(n) = 0 if n has squared prime factor, (-1)^k if n = p₁...pₖ distinct.
pub fn mobius(n: u64) -> i64 {
    if n == 1 {
        return 1;
    }
    let mut m = n;
    let mut p = 2u64;
    let mut factors = 0u64;
    while p * p <= m {
        if m % p == 0 {
            factors += 1;
            m /= p;
            if m % p == 0 {
                return 0;
            } // squared factor
        }
        p += 1;
    }
    if m > 1 {
        factors += 1;
    }
    if factors % 2 == 0 {
        1
    } else {
        -1
    }
}

pub fn mertens(n: u64) -> i64 {
    (1..=n).map(mobius).sum()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_zeta_2() {
        // ζ(2) = π²/6 ≈ 1.6449
        let z = zeta_real(2.0, 100_000);
        assert!((z - std::f64::consts::PI * std::f64::consts::PI / 6.0).abs() < 0.001);
    }

    #[test]
    fn test_prime_pi_100() {
        assert_eq!(prime_pi(100), 25); // 25 primes ≤ 100
    }

    #[test]
    fn test_mobius() {
        assert_eq!(mobius(1), 1);
        assert_eq!(mobius(2), -1); // prime
        assert_eq!(mobius(4), 0); // 2² — squared factor
        assert_eq!(mobius(6), 1); // 2·3
        assert_eq!(mobius(30), -1); // 2·3·5
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l038__analnum.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__analnum.rs bytes=2197 sha256=7fc610ec397231327b25922f6cad32d63120ca0a63e69412eb3f237b3f97b0a3

pub fn zeta_real(s: f64, terms: u64) -> f64 {
    assert!(s > 1.0, "ζ(s) only converges for Re(s) > 1");
    (1..=terms).map(|n| (n as f64).powf(-s)).sum()
}

pub fn prime_pi(x: usize) -> usize {
    if x < 2 {
        return 0;
    }
    let mut is_p = vec![true; x + 1];
    is_p[0] = false;
    is_p[1] = false;
    let mut i = 2;
    while i * i <= x {
        if is_p[i] {
            let mut j = i * i;
            while j <= x {
                is_p[j] = false;
                j += i;
            }
        }
        i += 1;
    }
    is_p.iter().filter(|&&p| p).count()
}

pub fn pnt_approximation(x: f64) -> f64 {
    x / x.ln()
}

pub fn li(x: f64) -> f64 {
    use crate::ascent::lambdas::l002::integral::gauss_legendre5;
    gauss_legendre5(|t| if t > 1.0 { 1.0 / t.ln() } else { 0.0 }, 2.0, x)
}

pub fn dirichlet_l_real(s: f64, chi: impl Fn(u64) -> i64, terms: u64) -> f64 {
    (1..=terms)
        .map(|n| chi(n) as f64 / (n as f64).powf(s))
        .sum()
}

pub fn mobius(n: u64) -> i64 {
    if n == 1 {
        return 1;
    }
    let mut m = n;
    let mut p = 2u64;
    let mut factors = 0u64;
    while p * p <= m {
        if m % p == 0 {
            factors += 1;
            m /= p;
            if m % p == 0 {
                return 0;
            } // squared factor
        }
        p += 1;
    }
    if m > 1 {
        factors += 1;
    }
    if factors % 2 == 0 {
        1
    } else {
        -1
    }
}

pub fn mertens(n: u64) -> i64 {
    (1..=n).map(mobius).sum()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_zeta_2() {
        let z = zeta_real(2.0, 100_000);
        assert!((z - std::f64::consts::PI * std::f64::consts::PI / 6.0).abs() < 0.001);
    }

    #[test]
    fn test_prime_pi_100() {
        assert_eq!(prime_pi(100), 25); // 25 primes ≤ 100
    }

    #[test]
    fn test_mobius() {
        assert_eq!(mobius(1), 1);
        assert_eq!(mobius(2), -1); // prime
        assert_eq!(mobius(4), 0); // 2² — squared factor
        assert_eq!(mobius(6), 1); // 2·3
        assert_eq!(mobius(30), -1); // 2·3·5
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__analnum.rs
