//! Chapter 14: whether a subspace Y meets the kernel of a projection trivially.
//!
//! Port of `ch14_self_reference.py` (reconstructed from the Python), with changes:
//! - `subspace_injectivity_elimination` compared basis vectors for equality, so it
//!   missed any nontrivial intersection not spanned by a shared basis vector, and it
//!   returned a literal recovery constant 1. This port computes
//!   dim(Y ∩ K) = rank Y + rank K - rank(Y + K) and drops the constant.
//! - Dropped: `presentation_blind_spot` compared f(q(x)) with f(q(y)) when
//!   q(x) = q(y), which holds for any map; see `ch16::function_descends_obstruction`
//!   for the computed descent check.
//! AuthorityEffect: None.

use super::{report, ChapterReport};
use crate::wdp::core_types::{invalid, mismatch, require_rectangular, rint, Matrix, Outcome, Rat, Value};
use crate::wdp::linalg::rank;

/// dim(Y ∩ K) for spanning rows of Y and of K.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SubspaceIntersection {
    pub intersection_dim: usize,
    pub trivial_intersection: bool,
}

pub fn subspace_injectivity_elimination(basis: &[Vec<Rat>], kernel: &[Vec<Rat>]) -> Outcome<SubspaceIntersection> {
    let dy = require_rectangular(basis, "basis_vectors")?;
    let dk = require_rectangular(kernel, "kernel_vectors")?;
    if !basis.is_empty() && !kernel.is_empty() && dy != dk {
        return Err(invalid("Subspaces must lie in the same ambient space"));
    }
    let mut sum: Matrix = basis.to_vec();
    sum.extend(kernel.iter().cloned());
    let dim = rank(basis) + rank(kernel) - rank(&sum);
    Ok(SubspaceIntersection {
        intersection_dim: dim,
        trivial_intersection: dim == 0,
    })
}

/// Y = span(1, 0) and K = span(0, 1) meet trivially; Y = span(1, 1) and
/// K = span((1, 0), (0, 1)) do not.
pub fn evaluate_ch14() -> Outcome<ChapterReport> {
    let y = vec![vec![rint(1), rint(0)]];
    let k = vec![vec![rint(0), rint(1)]];
    let r = subspace_injectivity_elimination(&y, &k)?;
    if !r.trivial_intersection {
        return Err(mismatch("Subspace injectivity check failed on the trivial case"));
    }
    let y2 = vec![vec![rint(1), rint(1)]];
    let k2 = vec![vec![rint(1), rint(0)], vec![rint(0), rint(1)]];
    let r2 = subspace_injectivity_elimination(&y2, &k2)?;
    if r2.trivial_intersection {
        return Err(mismatch("Nontrivial intersection was not detected"));
    }
    Ok(report([
        ("chapter", Value::from(14i64)),
        ("subspace_injectivity_trivial_intersection", Value::from(true)),
        ("nontrivial_intersection_detected", Value::from(true)),
    ]))
}
