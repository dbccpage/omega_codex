//! DER-11505. Place-dependent costs at `p = 5`: kernels that keep mass outside the
//! fixed-coordinate quadratic family, and the complete `p = 5` census.
//!
//! Lean module mirrored: `PhaseKernels.PlaceCostP5` (`rows_flat`, `mixed_W`, `second_c`,
//! `rep_mixed`, `not_rep`, `conjugated_rows_flat`, `gauss_two_counts_not_flat`,
//! `conjugated_square_count_identity`, `conjugated_mixed_differences`, `conjugated_not_rep`).
//! A table `e[x][y]` gives `K(x, y) = z^(e[x][y])`, `z` of exact order `p` prime.

use super::ring::{eq_prime, is_zero_prime, rotate};

/// `e[x][y]`: `K(x, y) = z^(e[x][y])`.
pub type Table = Vec<Vec<usize>>;

/// The permutation `sigma = (0)(1 2)(3)(4)` of `Z/5`.
pub const SIGMA: [usize; 5] = [0, 2, 1, 3, 4];

/// `W(x, y) = x s(y) mod p`.
pub fn sigma_table(p: usize, s: &[usize]) -> Table {
    (0..p).map(|x| (0..p).map(|y| (x * s[y]) % p).collect()).collect()
}

/// `K K† = p I` in `Z[z]`: every off-diagonal row pairing `sum_y z^(e[x][y] - e[x2][y])` is 0.
pub fn keeps_mass(e: &Table, p: usize) -> bool {
    for x in 0..p {
        for x2 in 0..p {
            if x == x2 {
                continue;
            }
            let mut h = vec![0i64; p];
            for y in 0..p {
                h[(e[x][y] + p - e[x2][y]) % p] += 1;
            }
            if !is_zero_prime(&h) {
                return false;
            }
        }
    }
    true
}

/// Mixed differences `W(x+1, y+1) - W(x+1, y) - W(x, y+1) + W(x, y) mod p`, all `(x, y)`.
pub fn mixed(e: &Table, p: usize) -> Vec<usize> {
    let mut out = vec![];
    for x in 0..p {
        for y in 0..p {
            let (x1, y1) = ((x + 1) % p, (y + 1) % p);
            out.push((e[x1][y1] + 2 * p - e[x1][y] - e[x][y1] + e[x][y]) % p);
        }
    }
    out
}

/// Count vector of `K^2(x, y) = sum_m z^(e[x][m] + e[m][y])`.
pub fn square_counts(e: &Table, p: usize, x: usize, y: usize) -> Vec<i64> {
    let mut v = vec![0i64; p];
    for m in 0..p {
        v[(e[x][m] + e[m][y]) % p] += 1;
    }
    v
}

/// `K K = lam (phase kernel)`: `K^2(0, 0) != 0` and every entry is `z^j K^2(0, 0)`.
pub fn self_composes(e: &Table, p: usize) -> bool {
    let s00 = square_counts(e, p, 0, 0);
    if is_zero_prime(&s00) {
        return false;
    }
    (0..p).all(|x| {
        (0..p).all(|y| {
            let v = square_counts(e, p, x, y);
            (0..p).any(|j| eq_prime(&v, &rotate(&s00, j)))
        })
    })
}

/// All permutations of `0..p`.
pub fn perms(p: usize) -> Vec<Vec<usize>> {
    fn go(a: &mut Vec<usize>, k: usize, out: &mut Vec<Vec<usize>>) {
        if k == a.len() {
            out.push(a.clone());
            return;
        }
        for i in k..a.len() {
            a.swap(k, i);
            go(a, k + 1, out);
            a.swap(k, i);
        }
    }
    let mut out = vec![];
    go(&mut (0..p).collect(), 0, &mut out);
    out
}

/// The site-permuted quadratic `e[x][y] = (sigma(y) - sigma(x))^2 mod 5`.
pub fn conjugated_quadratic_table() -> Table {
    (0..5)
        .map(|x| {
            (0..5)
                .map(|y| {
                    let d = (SIGMA[y] + 5 - SIGMA[x]) % 5;
                    d * d % 5
                })
                .collect()
        })
        .collect()
}

/// Every mass-keeping `p = 5` table dephased so that its first row and column are zero: each
/// further row is `(0, a permutation of 1..4)` and every pair of rows has each difference
/// residue exactly once.
pub fn all_dephased_mass_tables_p5() -> Vec<Table> {
    let rows: Vec<Vec<usize>> = perms(5).into_iter().filter(|r| r[0] == 0).collect();
    fn extend(prefix: &mut Table, rows: &[Vec<usize>], out: &mut Vec<Table>) {
        if prefix.len() == 5 {
            out.push(prefix.clone());
            return;
        }
        for row in rows {
            let compatible = prefix.iter().all(|other| {
                let mut h = [0usize; 5];
                for y in 0..5 {
                    h[(row[y] + 5 - other[y]) % 5] += 1;
                }
                h == [1; 5]
            });
            if compatible {
                prefix.push(row.clone());
                extend(prefix, rows, out);
                prefix.pop();
            }
        }
    }
    let mut out = Vec::new();
    extend(&mut vec![vec![0; 5]], &rows, &mut out);
    out
}
