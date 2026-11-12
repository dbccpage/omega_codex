//! Sharp observer completion dimension, report-fiber decoders, and a trace
//! information-loss example.
//!
//! Port of `code/python/src/wdp/observer_completion.py` (reconstructed from the Python).
//!
//! Change from the Python: `sharp_observer_completion_dim` collected one intersection
//! vector per nullspace vector of [R^T | -B1^T]. When R or B1 had linearly dependent
//! rows, that list could be longer than dim(R ∩ B1) and the kernel count was then
//! wrong. Here the collected vectors are reduced to a basis first; on independent
//! inputs the result is unchanged.
//!
//! Dropped: `verify_realizable_observation_8state` compared three declared constants
//! (15/4 < 4 < 6); no 8-state model is built, so there was nothing to port.
//! AuthorityEffect: None.

use std::collections::{BTreeMap, BTreeSet};

use num_traits::Zero;

use super::core_types::{invalid, require_rectangular, Matrix, Outcome, Rat};
use super::linalg::{nullspace, rank, rref};

/// Dimensions for simultaneous observer completion.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CompletionDimensionReport {
    pub dim_r_inter_b1: usize,
    pub dim_r_inter_b1_inter_ker_o0: usize,
    pub completion_dim: usize,
}

/// dim(R ∩ B1) - dim(R ∩ B1 ∩ ker O0), with R and B1 given by spanning rows in Q^d and
/// O0 as a k x d matrix (no rows means O0 = 0, so ker O0 is everything).
pub fn sharp_observer_completion_dim(
    r_matrix: &[Vec<Rat>],
    b1_matrix: &[Vec<Rat>],
    o0_matrix: &[Vec<Rat>],
) -> Outcome<CompletionDimensionReport> {
    if r_matrix.is_empty() || b1_matrix.is_empty() {
        return Ok(CompletionDimensionReport {
            dim_r_inter_b1: 0,
            dim_r_inter_b1_inter_ker_o0: 0,
            completion_dim: 0,
        });
    }
    let d = require_rectangular(r_matrix, "r_matrix")?;
    let d_b = require_rectangular(b1_matrix, "b1_matrix")?;
    let d_o = require_rectangular(o0_matrix, "o0_matrix")?;
    if d_b != d || (!o0_matrix.is_empty() && d_o != d) {
        return Err(invalid(format!(
            "Ambient dimensions disagree: R {d}, B1 {d_b}, O0 {d_o}"
        )));
    }
    let rank_r = rank(r_matrix);
    let rank_b = rank(b1_matrix);
    let mut sum_space: Matrix = r_matrix.to_vec();
    sum_space.extend(b1_matrix.iter().cloned());
    let dim_r_inter_b1 = rank_r + rank_b - rank(&sum_space);

    let m_r = r_matrix.len();
    let inter_sys: Matrix = (0..d)
        .map(|col| {
            let mut row: Vec<Rat> = r_matrix.iter().map(|r| r[col].clone()).collect();
            row.extend(b1_matrix.iter().map(|b| -b[col].clone()));
            row
        })
        .collect();
    let mut spanning: Matrix = Vec::new();
    for sol in nullspace(&inter_sys) {
        let v: Vec<Rat> = (0..d)
            .map(|col| (0..m_r).fold(Rat::zero(), |acc, i| acc + &sol[i] * &r_matrix[i][col]))
            .collect();
        if v.iter().any(|x| !x.is_zero()) {
            spanning.push(v);
        }
    }
    // Reduce to a basis of R ∩ B1.
    let inter_basis: Matrix = if spanning.is_empty() {
        Vec::new()
    } else {
        let (red, piv) = rref(&spanning);
        red.into_iter().take(piv.len()).collect()
    };

    let dim_ker = if inter_basis.is_empty() || o0_matrix.is_empty() {
        if o0_matrix.is_empty() {
            inter_basis.len()
        } else {
            0
        }
    } else {
        let m_ker: Matrix = o0_matrix
            .iter()
            .map(|orow| {
                inter_basis
                    .iter()
                    .map(|b| orow.iter().zip(b).fold(Rat::zero(), |acc, (o, x)| acc + o * x))
                    .collect()
            })
            .collect();
        nullspace(&m_ker).len()
    };
    Ok(CompletionDimensionReport {
        dim_r_inter_b1,
        dim_r_inter_b1_inter_ker_o0: dim_ker,
        completion_dim: dim_r_inter_b1.saturating_sub(dim_ker),
    })
}

/// Checks that `decision_map` is constant on each fiber of `report_map`
/// (O(x) = O(y) implies d(x) = d(y)); states missing from `decision_map` count as `None`.
pub fn is_fiber_constant(
    report_map: &BTreeMap<String, String>,
    decision_map: &BTreeMap<String, String>,
) -> bool {
    let mut fibers: BTreeMap<&String, BTreeSet<Option<&String>>> = BTreeMap::new();
    for (state, report) in report_map {
        fibers.entry(report).or_default().insert(decision_map.get(state));
    }
    fibers.values().all(|d| d.len() <= 1)
}

/// Result of [`multiset_vs_final_state_loss_witness`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TraceLossWitness {
    pub multiset_loses_final_state: bool,
    pub final_state_loses_counts: bool,
}

/// On the traces AB, BA, ABB: AB and BA have the same multiset but different final
/// states; AB and ABB have the same final state but different lengths.
pub fn multiset_vs_final_state_loss_witness() -> TraceLossWitness {
    let t1 = ["A", "B"];
    let t2 = ["B", "A"];
    let t3 = ["A", "B", "B"];
    let mut m1 = t1.to_vec();
    m1.sort();
    let mut m2 = t2.to_vec();
    m2.sort();
    TraceLossWitness {
        multiset_loses_final_state: m1 == m2 && t1.last() != t2.last(),
        final_state_loses_counts: t1.last() == t3.last() && t1.len() != t3.len(),
    }
}
