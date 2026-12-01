//! DER-11020. The balanced (harmonic) residual of an edge claim against the least L1 residual.
//!
//! Lean module mirrored: `WitnessedDifference.HarmonicResidualL1`
//! (`lean4/WitnessedDifference/HarmonicResidualL1.lean`): `triResidual`, `TriBalanced`,
//! `triCost`, `twoResidual`, `TwoBalanced`, `twoCost`, `tri_balanced_unique`,
//! `tri_lower_bound`, `tri_harmonic_is_l1_minimal`, `two_balanced_unique`, `two_lower_bound`,
//! `two_attained`, `two_harmonic_not_l1_minimal`, `two_no_balanced_minimiser`.
//!
//! Legacy source: the claim is the L1 against least-squares comparison of the legacy file
//! `phi1_d_sel.rs`, read through
//! `dag/derivations/integration/rust_source_review_2026-11-12/pass2/slice_03_tfqm_wdp_g3.md`.
//! No legacy code is copied; that file used a network-simplex solver, this one searches a box.
//!
//! Minimum (task, comparison class, cost measure). Task: repair an integer edge claim by a
//! vertex potential. Comparison class: every integer potential; `least_cost_in_box` searches
//! the potentials with entries in `-bound..=bound` and first entry 0, which is a subclass.
//! Cost measure: the sum of absolute residuals with unit weights.
//!
//! A mechanised mirror on finite instances, not a proof.

/// A directed graph on vertices `0..n` as a list of edges `(tail, head)`.
#[derive(Clone, Debug)]
pub struct Graph {
    pub n: usize,
    pub edges: Vec<(usize, usize)>,
}

/// Lean fixture: the 3-cycle `0 -> 1 -> 2 -> 0`.
pub fn triangle() -> Graph {
    Graph { n: 3, edges: vec![(0, 1), (1, 2), (2, 0)] }
}

/// Lean fixture: two triangles on the shared edge `0 -> 1`.
pub fn two_triangles() -> Graph {
    Graph { n: 4, edges: vec![(0, 1), (1, 2), (2, 0), (1, 3), (3, 0)] }
}

/// Lean `triResidual` and `twoResidual`: claim minus the potential difference on each edge.
pub fn residual(g: &Graph, claim: &[i64], u: &[i64]) -> Result<Vec<i64>, &'static str> {
    if claim.len() != g.edges.len() || u.len() != g.n {
        return Err("claim or potential length mismatch refused");
    }
    Ok(g.edges.iter().zip(claim).map(|(&(a, b), &w)| w - (u[b] - u[a])).collect())
}

/// Lean `TriBalanced` and `TwoBalanced`: at every vertex residual in equals residual out.
pub fn balanced(g: &Graph, r: &[i64]) -> Result<bool, &'static str> {
    if r.len() != g.edges.len() {
        return Err("residual length mismatch refused");
    }
    let mut net = vec![0i64; g.n];
    for (&(a, b), &x) in g.edges.iter().zip(r) {
        net[a] -= x;
        net[b] += x;
    }
    Ok(net.iter().all(|&x| x == 0))
}

/// Lean `triCost` and `twoCost`.
pub fn cost(r: &[i64]) -> u64 {
    r.iter().map(|x| x.unsigned_abs()).sum()
}

/// Every potential with first entry 0 and the others in `-bound..=bound`.
pub fn potentials_in_box(n: usize, bound: i64) -> Vec<Vec<i64>> {
    let mut out = vec![vec![0i64]];
    for _ in 1..n {
        let mut next = Vec::new();
        for u in &out {
            for x in -bound..=bound {
                let mut v = u.clone();
                v.push(x);
                next.push(v);
            }
        }
        out = next;
    }
    out
}

/// Least cost over the box, with one potential that reaches it.
pub fn least_cost_in_box(g: &Graph, claim: &[i64], bound: i64) -> Result<(u64, Vec<i64>), &'static str> {
    let mut best: Option<(u64, Vec<i64>)> = None;
    for u in potentials_in_box(g.n, bound) {
        let c = cost(&residual(g, claim, &u)?);
        if best.as_ref().map_or(true, |(b, _)| c < *b) {
            best = Some((c, u));
        }
    }
    best.ok_or("empty box refused")
}

/// Every balanced residual reachable from the box, without repeats.
pub fn balanced_residuals_in_box(g: &Graph, claim: &[i64], bound: i64) -> Result<Vec<Vec<i64>>, &'static str> {
    let mut out: Vec<Vec<i64>> = Vec::new();
    for u in potentials_in_box(g.n, bound) {
        let r = residual(g, claim, &u)?;
        if balanced(g, &r)? && !out.contains(&r) {
            out.push(r);
        }
    }
    Ok(out)
}
