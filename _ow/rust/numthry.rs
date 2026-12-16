// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l037__numthry.rs bytes=3576 sha256=986b4d1e3c00d4d9db2718b3f48cc348a7de6f8a9b6eeda49adbe07dc6bfee78
//! --- yaml
//! title: numthry
//! status: Coal
//! invariance_level: Tier 2
//! logic_system: Number Theory
//! substrate: Rust
//! ---
//! # L037 — Number Theory
//!
//! Primes, modular arithmetic, Diophantine equations, L-functions.
//! The most elementary yet deepest layer of pure mathematics.
//!
//! Tower bridges:
//!   down → l001 (power = modular exponentiation), l033 (Galois groups of number fields)
//!   up   → l038 (analytic number theory)

/// Trial division primality test.
pub fn is_prime(n: u64) -> bool {
    if n < 2 {
        return false;
    }
    if n == 2 {
        return true;
    }
    if n % 2 == 0 {
        return false;
    }
    let mut i = 3u64;
    while i * i <= n {
        if n % i == 0 {
            return false;
        }
        i += 2;
    }
    true
}

/// Sieve of Eratosthenes: all primes up to n.
pub fn sieve(n: usize) -> Vec<usize> {
    let mut is_p = vec![true; n + 1];
    is_p[0] = false;
    if n > 0 {
        is_p[1] = false;
    }
    for i in 2..=((n as f64).sqrt() as usize) {
        if is_p[i] {
            let mut j = i * i;
            while j <= n {
                is_p[j] = false;
                j += i;
            }
        }
    }
    (2..=n).filter(|&i| is_p[i]).collect()
}

/// Extended Euclidean algorithm: returns (gcd, x, y) such that ax + by = gcd.
pub fn extended_gcd(a: i64, b: i64) -> (i64, i64, i64) {
    if b == 0 {
        (a, 1, 0)
    } else {
        let (g, x, y) = extended_gcd(b, a % b);
        (g, y, x - (a / b) * y)
    }
}

/// Modular inverse of a mod m (if gcd(a,m)=1).
pub fn mod_inverse(a: i64, m: i64) -> Option<i64> {
    let (g, x, _) = extended_gcd(a, m);
    if g != 1 {
        None
    } else {
        Some(((x % m) + m) % m)
    }
}

/// Fast modular exponentiation: aᵉ mod m.
pub fn mod_pow(mut base: u64, mut exp: u64, modulus: u64) -> u64 {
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

/// Chinese Remainder Theorem: solve x ≡ aᵢ (mod mᵢ) for coprime mᵢ.
pub fn crt(residues: &[i64], moduli: &[i64]) -> Option<i64> {
    let m: i64 = moduli.iter().product();
    let mut x = 0i64;
    for (&a, &mi) in residues.iter().zip(moduli) {
        let bi = m / mi;
        let inv = mod_inverse(bi % mi, mi)?;
        x += a * bi * inv;
    }
    Some(((x % m) + m) % m)
}

/// Euler's totient φ(n) = #{k ≤ n : gcd(k,n)=1}.
pub fn euler_totient(n: u64) -> u64 {
    let mut result = n;
    let mut p = 2u64;
    let mut m = n;
    while p * p <= m {
        if m % p == 0 {
            while m % p == 0 {
                m /= p;
            }
            result -= result / p;
        }
        p += 1;
    }
    if m > 1 {
        result -= result / m;
    }
    result
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_sieve() {
        let primes = sieve(30);
        assert_eq!(primes, vec![2, 3, 5, 7, 11, 13, 17, 19, 23, 29]);
    }

    #[test]
    fn test_mod_pow() {
        assert_eq!(mod_pow(2, 10, 1000), 24); // 1024 mod 1000
    }

    #[test]
    fn test_crt() {
        // x ≡ 2 (mod 3), x ≡ 3 (mod 5), x ≡ 2 (mod 7) → x = 23
        let x = crt(&[2, 3, 2], &[3, 5, 7]).unwrap();
        assert_eq!(x % 3, 2);
        assert_eq!(x % 5, 3);
        assert_eq!(x % 7, 2);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l037__numthry.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__numthry.rs bytes=2635 sha256=3fb8873c132a71cb2d9fc6a8900039b7c1f0e7c9a75e5da67c50075d727bc59e

pub fn is_prime(n: u64) -> bool {
    if n < 2 {
        return false;
    }
    if n == 2 {
        return true;
    }
    if n % 2 == 0 {
        return false;
    }
    let mut i = 3u64;
    while i * i <= n {
        if n % i == 0 {
            return false;
        }
        i += 2;
    }
    true
}

pub fn sieve(n: usize) -> Vec<usize> {
    let mut is_p = vec![true; n + 1];
    is_p[0] = false;
    if n > 0 {
        is_p[1] = false;
    }
    for i in 2..=((n as f64).sqrt() as usize) {
        if is_p[i] {
            let mut j = i * i;
            while j <= n {
                is_p[j] = false;
                j += i;
            }
        }
    }
    (2..=n).filter(|&i| is_p[i]).collect()
}

pub fn extended_gcd(a: i64, b: i64) -> (i64, i64, i64) {
    if b == 0 {
        (a, 1, 0)
    } else {
        let (g, x, y) = extended_gcd(b, a % b);
        (g, y, x - (a / b) * y)
    }
}

pub fn mod_inverse(a: i64, m: i64) -> Option<i64> {
    let (g, x, _) = extended_gcd(a, m);
    if g != 1 {
        None
    } else {
        Some(((x % m) + m) % m)
    }
}

pub fn mod_pow(mut base: u64, mut exp: u64, modulus: u64) -> u64 {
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

pub fn crt(residues: &[i64], moduli: &[i64]) -> Option<i64> {
    let m: i64 = moduli.iter().product();
    let mut x = 0i64;
    for (&a, &mi) in residues.iter().zip(moduli) {
        let bi = m / mi;
        let inv = mod_inverse(bi % mi, mi)?;
        x += a * bi * inv;
    }
    Some(((x % m) + m) % m)
}

pub fn euler_totient(n: u64) -> u64 {
    let mut result = n;
    let mut p = 2u64;
    let mut m = n;
    while p * p <= m {
        if m % p == 0 {
            while m % p == 0 {
                m /= p;
            }
            result -= result / p;
        }
        p += 1;
    }
    if m > 1 {
        result -= result / m;
    }
    result
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_sieve() {
        let primes = sieve(30);
        assert_eq!(primes, vec![2, 3, 5, 7, 11, 13, 17, 19, 23, 29]);
    }

    #[test]
    fn test_mod_pow() {
        assert_eq!(mod_pow(2, 10, 1000), 24); // 1024 mod 1000
    }

    #[test]
    fn test_crt() {
        let x = crt(&[2, 3, 2], &[3, 5, 7]).unwrap();
        assert_eq!(x % 3, 2);
        assert_eq!(x % 5, 3);
        assert_eq!(x % 7, 2);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__numthry.rs
