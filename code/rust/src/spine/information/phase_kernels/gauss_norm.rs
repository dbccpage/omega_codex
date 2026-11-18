//! DER-11501. Gauss-sum norm at every odd prime.
//!
//! Lean module mirrored: `PhaseKernels.GaussNorm` (`gauss_norm`): with
//! `G = sum_{x<p} z^(a x^2 + b x)` and `G- = sum_{x<p} z^(-(a x^2 + b x))`, `G G- = p` for
//! `p` an odd prime and `a != 0 mod p`. Not proved in Lean and only checked here: the sign law
//! `g_p^2 = (-1)^((p-1)/2) p` for `g_p = G(1, 0)`.

use super::ring::{cyclic_mul, md};

/// The odd primes the Rust replay runs.
pub const ODD_PRIMES_TO_31: [usize; 10] = [3, 5, 7, 11, 13, 17, 19, 23, 29, 31];

/// Count vector of `sum_{x<n} z^(sign (a x^2 + b x))`.
pub fn gauss(n: usize, a: i64, b: i64, sign: i64) -> Vec<i64> {
    let ni = n as i64;
    let mut v = vec![0i64; n];
    for x in 0..ni {
        v[md(sign * (a * x * x + b * x), ni)] += 1;
    }
    v
}

/// `G G-` as a count vector in `Z[x]/(x^n - 1)`.
pub fn norm(n: usize, a: i64, b: i64) -> Vec<i64> {
    cyclic_mul(&gauss(n, a, b, 1), &gauss(n, a, b, -1))
}
