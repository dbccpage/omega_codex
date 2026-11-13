//! Chapter 17: weighted history sums [M^k]_{s,e}, the zerosumfree check on
//! nonnegative rationals, and the block row-sum (strong lumpability) condition.
//!
//! Port of `ch17_weighted_histories.py` (reconstructed from the Python). Python called
//! the row-sum condition "Dynkin lumpability"; it is the strong-lumpability condition
//! that every state of block i sends the same total weight into each block j. The
//! partition is not checked to cover the states.
//! AuthorityEffect: None.

use std::collections::BTreeSet;

use num_traits::{One, Signed, Zero};

use super::{report, ChapterReport};
use crate::wdp::core_types::{invalid, mismatch, rat, require_square, Matrix, Outcome, Rat, Value};
use crate::wdp::linalg::matmul;

/// [M^steps]_{start, end} by repeated exact multiplication.
pub fn history_matrix_power_sum(matrix: &[Vec<Rat>], start: usize, end: usize, steps: i64) -> Outcome<Rat> {
    if steps < 0 {
        return Err(invalid(format!("Steps must be non-negative: {steps}")));
    }
    let n = require_square(matrix, "matrix")?;
    if start >= n || end >= n {
        return Err(invalid(format!(
            "Indices ({start}, {end}) out of bounds for {n}x{n} matrix"
        )));
    }
    let mut result: Matrix = (0..n)
        .map(|i| (0..n).map(|j| if i == j { Rat::one() } else { Rat::zero() }).collect())
        .collect();
    for _ in 0..steps {
        result = matmul(&result, matrix);
    }
    Ok(result[start][end].clone())
}

/// For nonnegative weights: (sum = 0) iff (all zero). False if any weight is negative.
pub fn verify_zerosumfree_semiring(weights: &[Rat]) -> bool {
    if weights.iter().any(|w| w.is_negative()) {
        return false;
    }
    let total = weights.iter().fold(Rat::zero(), |a, w| a + w);
    total.is_zero() == weights.iter().all(|w| w.is_zero())
}

/// (lumpable, block matrix): block matrix entry (i, j) is the common row sum from block
/// i into block j. Returns (false, empty) when some block's rows disagree.
pub fn matrix_lumpability_block_sums(matrix: &[Vec<Rat>], partition: &[BTreeSet<usize>]) -> Outcome<(bool, Matrix)> {
    let n = require_square(matrix, "matrix")?;
    if partition.iter().flatten().any(|&s| s >= n) {
        return Err(invalid("Partition names a state outside the matrix"));
    }
    let mut blocks = Vec::with_capacity(partition.len());
    for bi in partition {
        let mut row = Vec::with_capacity(partition.len());
        for bj in partition {
            let mut rate: Option<Rat> = None;
            for &s in bi {
                let sum = bj.iter().fold(Rat::zero(), |a, &t| a + &matrix[s][t]);
                match &rate {
                    None => rate = Some(sum),
                    Some(r) if *r != sum => return Ok((false, Vec::new())),
                    _ => {}
                }
            }
            row.push(rate.unwrap_or_else(Rat::zero));
        }
        blocks.push(row);
    }
    Ok((true, blocks))
}

/// Two-step weight 7/12, zerosumfree samples, and a lumpable 3-state chain.
pub fn evaluate_ch17() -> Outcome<ChapterReport> {
    let m = vec![vec![rat(1, 2), rat(1, 2)], vec![rat(1, 3), rat(2, 3)]];
    let p = history_matrix_power_sum(&m, 0, 1, 2)?;
    if p != rat(7, 12) {
        return Err(mismatch(format!("Matrix power mismatch: expected 7/12, got {p}")));
    }
    if !(verify_zerosumfree_semiring(&[rat(0, 1), rat(0, 1)])
        && verify_zerosumfree_semiring(&[rat(0, 1), rat(1, 3)]))
    {
        return Err(mismatch("Zerosumfree semiring property failed"));
    }
    let m3 = vec![
        vec![rat(0, 1), rat(1, 2), rat(1, 2)],
        vec![rat(1, 4), rat(1, 2), rat(1, 4)],
        vec![rat(1, 4), rat(1, 4), rat(1, 2)],
    ];
    let part: Vec<BTreeSet<usize>> = vec![[0].into_iter().collect(), [1, 2].into_iter().collect()];
    let (ok, b) = matrix_lumpability_block_sums(&m3, &part)?;
    if !ok || b.len() != 2 {
        return Err(mismatch("Lumpability verification failed"));
    }
    let b_value = Value::List(b.into_iter().map(Value::from).collect());
    Ok(report([
        ("chapter", Value::from(17i64)),
        ("two_step_path_weight", Value::from(p)),
        ("zerosumfree_semiring_verified", Value::from(true)),
        ("lumpability_verified", Value::from(true)),
        ("coarse_grained_block_matrix", b_value),
    ]))
}
