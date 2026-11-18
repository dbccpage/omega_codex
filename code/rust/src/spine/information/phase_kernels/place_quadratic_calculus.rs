//! DER-11511 (`OWE-9502`). General quadratic place-indexed cost calculus on `Z/p`.
//!
//! Mirrors `lean4/PhaseKernels/PlaceQuadraticCalculus.lean`:
//! Row `y` and column `x` carry the full degree-2 polynomial exponent
//! `e(y, x) = alpha(y) x^2 + beta(y) x y + gamma(y) y^2 + delta(y) x + eps(y) y + zeta(y) - v(x) mod p`.
//! Distinct rows pair to zero in `Z[z]` (`z` of exact odd prime order `p`) iff:
//! 1. `alpha(y) == alpha(0) mod p` for all `y < p`, and
//! 2. the coupling-plus-drift map `pi(y) = beta(y) * y + delta(y) mod p` is a bijection on `Z/p`.
//! In particular, `beta` need NOT be constant (`alpha = 1, beta = [0, 1, 1], delta = [0, 0, 0]` at `p = 3`).
//! Exact integer arithmetic only; zero floating point.

use super::place_cost_p5::{keeps_mass, Table};
use super::ring::md;

/// Constructs the `p x p` exponent table for the general place-indexed degree-2 cost:
/// `e[y][x] = alpha[y] x^2 + beta[y] x y + gamma[y] y^2 + delta[y] x + eps[y] y + zeta[y] - v[x] mod p`.
pub fn place_quad_table(
    p: usize,
    alpha: &[i64],
    beta: &[i64],
    gamma: &[i64],
    delta: &[i64],
    eps: &[i64],
    zeta: &[i64],
    v: &[i64],
) -> Table {
    let n = p as i64;
    (0..p)
        .map(|y| {
            let yi = y as i64;
            (0..p)
                .map(|x| {
                    let xi = x as i64;
                    let val = alpha[y] * xi * xi
                        + beta[y] * xi * yi
                        + gamma[y] * yi * yi
                        + delta[y] * xi
                        + eps[y] * yi
                        + zeta[y]
                        - v[x];
                    md(val, n)
                })
                .collect()
        })
        .collect()
}

/// Coupling-plus-drift map `pi(y) = beta[y] * y + delta[y] mod p`.
pub fn coupling_drift(p: usize, beta: &[i64], delta: &[i64], y: usize) -> usize {
    md(beta[y] * (y as i64) + delta[y], p as i64)
}

/// Exact Lean characterization (`place_quad_mass_keeping_iff`):
/// `alpha` is constant mod `p` and `y -> beta[y] * y + delta[y] mod p` is injective on `0..p-1`.
pub fn predicted_place_quad(p: usize, alpha: &[i64], beta: &[i64], delta: &[i64]) -> bool {
    let n = p as i64;
    let uniform_alpha = (0..p).all(|y| md(alpha[y], n) == md(alpha[0], n));
    let mut seen = vec![false; p];
    let bij = (0..p).all(|y| {
        let img = coupling_drift(p, beta, delta, y);
        !std::mem::replace(&mut seen[img], true)
    });
    uniform_alpha && bij
}

/// Verifies `keeps_mass(&table, p) == predicted_place_quad(p, alpha, beta, delta)` for one tuple.
pub fn check_place_quad_instance(
    p: usize,
    alpha: &[i64],
    beta: &[i64],
    gamma: &[i64],
    delta: &[i64],
    eps: &[i64],
    zeta: &[i64],
    v: &[i64],
) -> bool {
    let tbl = place_quad_table(p, alpha, beta, gamma, delta, eps, zeta, v);
    keeps_mass(&tbl, p) == predicted_place_quad(p, alpha, beta, delta)
}
