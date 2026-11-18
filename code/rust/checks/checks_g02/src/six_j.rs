//! Finite fixtures for Milestone 7.6: the spin ladder and area levels of DER-12701
//! (`WitnessedDifference.AreaSpectrumLadder`) and exact SU(2) 6j symbols (DER-12702).
//!
//! Spins are doubled throughout (`n = 2j`). A 6j symbol is kept exactly as a rational Racah sum
//! `S` times the square root of a rational `D` (the product of four squared triangle
//! coefficients), so its square `S² D` and its sign are exact. No floats.

use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{One, Signed, Zero};

/// Four times the squared raising coefficient at doubled weight `k` of the doubled spin `n`.
pub fn ladder(n: i64, k: i64) -> i64 {
    (n - k) * (n + k + 2)
}

/// Four times `j(j+1)`.
pub fn area2(n: i64) -> i64 {
    n * (n + 2)
}

/// Integer square root (floor), by bisection.
pub fn isqrt(x: i64) -> i64 {
    let (mut lo, mut hi) = (0i64, x.max(1));
    while lo < hi {
        let mid = (lo + hi + 1) / 2;
        if mid.checked_mul(mid).map_or(false, |m| m <= x) {
            lo = mid;
        } else {
            hi = mid - 1;
        }
    }
    lo
}

fn fact(n: i64) -> BigInt {
    assert!(n >= 0, "factorial of a negative number");
    (1..=n).fold(BigInt::one(), |a, k| a * BigInt::from(k))
}

fn rat(n: BigInt) -> BigRational {
    BigRational::from_integer(n)
}

/// Doubled spins `(a, b, c)` form a triad: triangle inequalities and an integer sum.
pub fn triad(a: i64, b: i64, c: i64) -> bool {
    a >= 0 && b >= 0 && c >= 0 && a + b >= c && a + c >= b && b + c >= a && (a + b + c) % 2 == 0
}

/// Squared triangle coefficient `Δ(abc)² = (a+b−c)!(a−b+c)!(−a+b+c)!/(a+b+c+1)!` in spins.
pub fn delta2(a: i64, b: i64, c: i64) -> BigRational {
    let h = |x: i64| x / 2;
    BigRational::new(
        fact(h(a + b - c)) * fact(h(a - b + c)) * fact(h(-a + b + c)),
        fact(h(a + b + c) + 1),
    )
}

/// A 6j symbol `S · √D`, exactly.
#[derive(Clone, Debug, PartialEq)]
pub struct SixJ {
    pub s: BigRational,
    pub d: BigRational,
}

impl SixJ {
    /// The signed square `sign(S) · S² D`.
    pub fn signed_square(&self) -> BigRational {
        let sq = &self.s * &self.s * &self.d;
        if self.s.is_negative() {
            -sq
        } else {
            sq
        }
    }
}

/// `{j1 j2 j3; j4 j5 j6}` in doubled spins by the Racah formula; `None` when not admissible.
pub fn six_j(j: [i64; 6]) -> Option<SixJ> {
    let [j1, j2, j3, j4, j5, j6] = j;
    let triads = [(j1, j2, j3), (j1, j5, j6), (j4, j2, j6), (j4, j5, j3)];
    if !triads.iter().all(|&(a, b, c)| triad(a, b, c)) {
        return None;
    }
    let a: Vec<i64> = triads.iter().map(|&(x, y, z)| (x + y + z) / 2).collect();
    let b = [(j1 + j2 + j4 + j5) / 2, (j2 + j3 + j5 + j6) / 2, (j3 + j1 + j6 + j4) / 2];
    let lo = *a.iter().max().unwrap();
    let hi = *b.iter().min().unwrap();
    let mut s = BigRational::zero();
    for t in lo..=hi {
        let num = fact(t + 1);
        let den = a.iter().map(|&x| fact(t - x)).product::<BigInt>() * b.iter().map(|&x| fact(x - t)).product::<BigInt>();
        let term = BigRational::new(num, den);
        if t % 2 == 0 {
            s += term;
        } else {
            s -= term;
        }
    }
    let d = triads.iter().map(|&(x, y, z)| delta2(x, y, z)).fold(BigRational::one(), |p, q| p * q);
    Some(SixJ { s, d })
}

/// The 24 tetrahedral symmetries: the 6 column permutations, each with or without swapping
/// upper and lower entries in two of the columns (here: in columns 1 and 2, then permuted).
pub fn tetrahedral_images(j: [i64; 6]) -> Vec<[i64; 6]> {
    let cols = [(j[0], j[3]), (j[1], j[4]), (j[2], j[5])];
    let perms = [[0, 1, 2], [0, 2, 1], [1, 0, 2], [1, 2, 0], [2, 0, 1], [2, 1, 0]];
    let flips = [[false, false, false], [true, true, false], [true, false, true], [false, true, true]];
    let mut out = Vec::new();
    for p in perms {
        for f in flips {
            let c: Vec<(i64, i64)> = (0..3)
                .map(|i| {
                    let (u, l) = cols[p[i]];
                    if f[i] {
                        (l, u)
                    } else {
                        (u, l)
                    }
                })
                .collect();
            out.push([c[0].0, c[1].0, c[2].0, c[0].1, c[1].1, c[2].1]);
        }
    }
    out
}

/// Orthogonality in `x` for fixed doubled spins `a b c d` and two values `p`, `q`:
/// returns `Σ_x (2x+1)(2p+1) {a b x; c d p}{a b x; c d q}` when `p = q` (exactly rational), and
/// for `p ≠ q` the rational factor that multiplies the common nonzero root
/// `√(Δ(adp)²Δ(cbp)²Δ(adq)²Δ(cbq)²)`.
pub fn orthogonality(a: i64, b: i64, c: i64, d: i64, p: i64, q: i64) -> BigRational {
    let mut sum = BigRational::zero();
    let mut x = 0;
    while x <= 2 * (a + b + c + d) {
        if let (Some(u), Some(v)) = (six_j([a, b, x, c, d, p]), six_j([a, b, x, c, d, q])) {
            let shared = delta2(a, b, x) * delta2(c, d, x);
            sum += rat(BigInt::from(x + 1)) * &u.s * &v.s * shared;
        }
        x += 1;
    }
    let base = sum * rat(BigInt::from(p + 1));
    if p == q {
        base * delta2(a, d, p) * delta2(c, b, p)
    } else {
        base
    }
}
