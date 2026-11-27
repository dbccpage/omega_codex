//! DER-11506. Site-dependent step costs on `Z/p`: which keep mass (milestone 5.4, a potential).
//!
//! Lean module mirrored: `PhaseKernels.SiteCost` (`quad_sum_zero_iff`, `potential_free`,
//! `row_self`, `row_pair_zero_iff`, `site_mass_keeping_iff`, `uniform_coefficient`,
//! `recovers_shift_invariant`, `linear_site_cost`). Row `y` carries its own cost
//! `c_y(d) = alpha(y) d^2 + beta(y) d + gamma(y)` and site `x` a potential phase `z^(-v(x))`:
//! `K(y, x) = z^(c_y(x - y) - v(x))`, `z` of exact prime order `p`, read in `Z[z]`
//! (characteristic zero, a count vector is zero exactly when it is constant).
//!
//! The Lean result: distinct rows pair to zero exactly when `alpha` is constant mod `p` and the
//! shifted drift `pi(y) = beta(y) - 2 alpha(y) y` is a bijection of `Z/p`; `gamma` and `v` are
//! free. `column_census` is the destination-indexed variant `K(y, x) = z^(alpha(x)(x - y)^2)`,
//! which the Lean module does not cover (OWE-9503); it is checked here on the stated primes.

use super::place_cost_p5::{keeps_mass, Table};
use super::ring::md;

/// `e[y][x] = alpha(y)(x - y)^2 + beta(y)(x - y) + gamma(y) - v(x) mod p`.
pub fn site_table(p: usize, alpha: &[i64], beta: &[i64], gamma: &[i64], v: &[i64]) -> Table {
    let n = p as i64;
    (0..p)
        .map(|y| {
            (0..p)
                .map(|x| {
                    let d = x as i64 - y as i64;
                    md(alpha[y] * d * d + beta[y] * d + gamma[y] - v[x], n)
                })
                .collect()
        })
        .collect()
}

/// `e[y][x] = alpha(x)(x - y)^2 mod p`: the quadratic coefficient indexed by the destination.
pub fn column_table(p: usize, alpha: &[i64]) -> Table {
    let n = p as i64;
    (0..p)
        .map(|y| {
            (0..p)
                .map(|x| {
                    let d = x as i64 - y as i64;
                    md(alpha[x] * d * d, n)
                })
                .collect()
        })
        .collect()
}

/// The shifted drift `pi(y) = beta(y) - 2 alpha(y) y mod p`.
pub fn drift(p: usize, alpha: &[i64], beta: &[i64], y: usize) -> usize {
    md(beta[y] - 2 * alpha[y] * y as i64, p as i64)
}

/// The Lean criterion: `alpha` constant mod `p` on `0..p-1` and `pi` injective mod `p`.
pub fn predicted(p: usize, alpha: &[i64], beta: &[i64]) -> bool {
    let n = p as i64;
    let uniform = (0..p).all(|y| md(alpha[y], n) == md(alpha[0], n));
    let mut seen = vec![false; p];
    let injective = (0..p).all(|y| {
        let d = drift(p, alpha, beta, y);
        !std::mem::replace(&mut seen[d], true)
    });
    uniform && injective
}

/// Row pairing of rows `y` and `y2`: the counts of `e[y][x] - e[y2][x] mod p` over `x`.
pub fn pair_counts(e: &Table, p: usize, y: usize, y2: usize) -> Vec<i64> {
    let mut h = vec![0i64; p];
    for x in 0..p {
        h[(e[y][x] + p - e[y2][x]) % p] += 1;
    }
    h
}

/// Every function `Z/p -> Z/p`, as value lists, in lexicographic order (`p^p` of them).
pub fn functions(p: usize) -> Vec<Vec<i64>> {
    let mut out = vec![vec![0i64; p]];
    for _ in 0..p {
        out = out
            .into_iter()
            .flat_map(|f| {
                (0..p as i64).map(move |a| {
                    let mut g = f.clone();
                    g.rotate_left(1);
                    g[p - 1] = a;
                    g
                })
            })
            .collect();
    }
    out
}

/// Number of `alpha` with `beta = gamma = v = 0` whose kernel keeps mass.
pub fn row_census(p: usize) -> usize {
    let z = vec![0i64; p];
    functions(p).iter().filter(|a| keeps_mass(&site_table(p, a, &z, &z, &z), p)).count()
}

/// Number of destination-indexed `alpha` whose kernel keeps mass.
pub fn column_census(p: usize) -> usize {
    functions(p).iter().filter(|a| keeps_mass(&column_table(p, a), p)).count()
}

/// Number of `beta` with `alpha = a` constant (and `gamma = v = 0`) whose kernel keeps mass.
pub fn drift_census(p: usize, a: i64) -> usize {
    let al = vec![a; p];
    let z = vec![0i64; p];
    functions(p).iter().filter(|b| keeps_mass(&site_table(p, &al, b, &z, &z), p)).count()
}

/// Is the table shift invariant: `e[y][x]` a function of `x - y mod p` alone?
pub fn shift_invariant(e: &Table, p: usize) -> bool {
    (0..p).all(|y| (0..p).all(|x| e[(y + 1) % p][(x + 1) % p] == e[y][x]))
}
