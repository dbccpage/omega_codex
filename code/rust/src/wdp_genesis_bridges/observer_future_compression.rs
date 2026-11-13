//! Subspace dimensions of `H = span(B) ∩ span(K)`, and recovery of a count
//! vector from its entries capped at `h` when the total is at most `2h`.
//!
//! Port of `code/python/src/wdp/genesis_bridges/observer_future_compression.py`
//! (omega_codex 7871113). No legacy code reused. The capped-count recovery is
//! the same idea as `decode_clipped` in anomalon cdbd787a9f
//! `omega_wdp/src/genesis_future_compression.rs` (one capped entry recovered
//! from a known sum, with `h = 2`), reconstructed here for bare count vectors.
//!
//! Correction: the Python `compute_sharp_completion_dimensions` returned
//! `min(len(B), len(K))` as `dim H` and `len(K)` as `dim K`, which counts rows,
//! not dimensions. For example `B = [[1,0]]`, `K = [[0,1]]` gave `dim H = 1`
//! where the intersection is zero. This port computes ranks over Q and
//! `dim H = rank B + rank K - rank [B; K]`.
//!
//! Recovery claim checked by [`evaluate_future_horizon_compression`]: if all
//! counts are non-negative and the total `T <= 2h`, at most one entry exceeds
//! `h` (two would sum to at least `2h + 2`), the others sum to less than `h`,
//! and that entry is the only capped value equal to `h`; adding the deficit
//! `T - sum(capped)` back recovers the vector. The report records the
//! comparison with the input rather than assuming it.

use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{Signed, Zero};

use super::core::{refuse, Outcome, RefusalCode};

/// Rank over Q of a list of rows of common length.
pub fn rational_rank(rows: &[Vec<BigRational>]) -> usize {
    let mut m: Vec<Vec<BigRational>> = rows.to_vec();
    let cols = m.first().map_or(0, Vec::len);
    let mut rank = 0;
    for col in 0..cols {
        let Some(p) = (rank..m.len()).find(|&r| !m[r][col].is_zero()) else {
            continue;
        };
        m.swap(rank, p);
        let pivot_row = m[rank].clone();
        for (r, row) in m.iter_mut().enumerate() {
            if r != rank && !row[col].is_zero() {
                let factor = &row[col] / &pivot_row[col];
                for (entry, p) in row.iter_mut().zip(&pivot_row).skip(col) {
                    *entry -= &factor * p;
                }
            }
        }
        rank += 1;
    }
    rank
}

/// Returns `(dim H, dim K - dim H, dim K)` for `H = span(B) ∩ span(K)` in Q^n.
/// Refuses rows of differing length (`InvalidInput`).
pub fn compute_sharp_completion_dimensions(
    b: &[Vec<BigRational>],
    k: &[Vec<BigRational>],
) -> Outcome<(usize, usize, usize)> {
    let mut lens = b.iter().chain(k).map(Vec::len);
    if let Some(n) = lens.next() {
        if lens.any(|l| l != n) {
            return refuse(
                RefusalCode::InvalidInput,
                "All rows of B and K must have the same length",
            );
        }
    }
    let rank_b = rational_rank(b);
    let rank_k = rational_rank(k);
    let joint: Vec<Vec<BigRational>> = b.iter().chain(k).cloned().collect();
    let dim_h = rank_b + rank_k - rational_rank(&joint);
    Ok((dim_h, rank_k - dim_h, rank_k))
}

/// Report of [`evaluate_future_horizon_compression`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CompressionReport {
    pub counts: Vec<BigInt>,
    pub h: BigInt,
    pub capped_counts: Vec<BigInt>,
    pub total: BigInt,
    /// `reconstructed_counts == counts`.
    pub is_reconstructed: bool,
    pub reconstructed_counts: Vec<BigInt>,
}

/// Caps each count at `h` and recovers the vector from the caps and the total.
/// Refuses negative counts or `h` (`InvalidInput`) and `T > 2h` (`ScopeViolation`).
pub fn evaluate_future_horizon_compression(
    counts: &[BigInt],
    h: &BigInt,
) -> Outcome<CompressionReport> {
    if counts.iter().any(Signed::is_negative) {
        return refuse(RefusalCode::InvalidInput, "Counts must be non-negative");
    }
    if h.is_negative() {
        return refuse(RefusalCode::InvalidInput, "Horizon h must be non-negative");
    }
    let total: BigInt = counts.iter().sum();
    let two_h = h * 2;
    if total > two_h {
        return refuse(
            RefusalCode::ScopeViolation,
            format!("Total count T={total} exceeds horizon retention boundary 2h={two_h}"),
        );
    }
    let capped: Vec<BigInt> = counts.iter().map(|c| c.min(h).clone()).collect();
    let deficit = &total - capped.iter().sum::<BigInt>();
    let mut reconstructed = capped.clone();
    if deficit.is_positive() {
        let at_cap: Vec<usize> = (0..capped.len()).filter(|&i| &capped[i] == h).collect();
        if let [only] = at_cap[..] {
            reconstructed[only] += &deficit;
        }
    }
    Ok(CompressionReport {
        counts: counts.to_vec(),
        h: h.clone(),
        is_reconstructed: reconstructed == counts,
        capped_counts: capped,
        total,
        reconstructed_counts: reconstructed,
    })
}

/// Two vectors of total `2h + 1` with the same capped image.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CollisionWitness {
    pub h: BigInt,
    pub t_boundary: BigInt,
    pub vector_a: [BigInt; 2],
    pub vector_b: [BigInt; 2],
    pub capped_a: [BigInt; 2],
    pub capped_b: [BigInt; 2],
    /// Recomputed: the vectors differ, their caps agree, both totals are `2h + 1`.
    pub collided: bool,
}

/// Builds `(h+1, h)` and `(h, h+1)` and recomputes that they collide under
/// capping at `h`. This exhibits one collision; it does not show that every
/// cap-at-`h` code fails above `2h`. Refuses `h < 1`.
pub fn verify_horizon_collision_at_2h_plus_1(h: &BigInt) -> Outcome<CollisionWitness> {
    if *h < BigInt::from(1) {
        return refuse(RefusalCode::InvalidInput, "h must be >= 1");
    }
    let h1: BigInt = h + 1;
    let a = [h1.clone(), h.clone()];
    let b = [h.clone(), h1];
    let cap = |v: &[BigInt; 2]| [v[0].clone().min(h.clone()), v[1].clone().min(h.clone())];
    let (ca, cb) = (cap(&a), cap(&b));
    let t: BigInt = h * 2 + 1;
    let sum = |v: &[BigInt; 2]| &v[0] + &v[1];
    let collided = a != b && ca == cb && sum(&a) == t && sum(&b) == t;
    Ok(CollisionWitness {
        h: h.clone(),
        t_boundary: t,
        vector_a: a,
        vector_b: b,
        capped_a: ca,
        capped_b: cb,
        collided,
    })
}
