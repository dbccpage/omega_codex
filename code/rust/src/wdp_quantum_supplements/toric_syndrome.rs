//! Logical-qubit count of the `L x L` toric code, computed over GF(2).
//!
//! Port of `code/python/src/wdp/quantum_supplements/toric_syndrome.py`, which returned
//! the literal `2` for every `L >= 1` with a comment giving the count
//! `2L^2 - (L^2 - 1) - (L^2 - 1)`. Here the count is computed: the code is built on
//! the periodic square lattice (qubits on the `2L^2` edges, an X-type star per vertex,
//! a Z-type plaquette per face), and `k = n - rank_F2(H_X) - rank_F2(H_Z)`. Each star
//! and plaquette are also checked to overlap on an even number of edges, i.e. to
//! commute. For `L = 1` every star touches each of its edges twice, so the star rows
//! vanish mod 2.
//!
//! Reconstructed, not copied: anomalon
//! `omega_engine/crates_rs/omega_quantum_physics/src/toric_code.rs` at revision
//! `cdbd787a9f` builds the same CSS code through its homology crate. Added: `L` is
//! capped at [`MAX_TORIC_L`] (`BudgetExhausted` above it); the Python accepted any
//! `L >= 1` because it computed nothing.

use super::core::{refuse, Outcome, RefusalCode};

/// Largest `L` accepted.
pub const MAX_TORIC_L: usize = 32;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ToricCodeCount {
    pub l: usize,
    pub n_qubits: usize,
    pub rank_x: usize,
    pub rank_z: usize,
    pub stabilizers_commute: bool,
    /// `n_qubits - rank_x - rank_z`; the code space has dimension `2^logical_qubits`.
    pub logical_qubits: usize,
}

type Row = Vec<u64>;

fn flip(row: &mut Row, bit: usize) {
    row[bit / 64] ^= 1u64 << (bit % 64);
}

fn gf2_rank(mut rows: Vec<Row>, n_bits: usize) -> usize {
    let mut rank = 0;
    for col in 0..n_bits {
        let (w, m) = (col / 64, 1u64 << (col % 64));
        let Some(p) = (rank..rows.len()).find(|&r| rows[r][w] & m != 0) else {
            continue;
        };
        rows.swap(rank, p);
        let pivot = rows[rank].clone();
        for (r, row) in rows.iter_mut().enumerate() {
            if r != rank && row[w] & m != 0 {
                for (x, y) in row.iter_mut().zip(&pivot) {
                    *x ^= y;
                }
            }
        }
        rank += 1;
    }
    rank
}

pub fn compute_toric_syndrome_dimension(l: usize) -> Outcome<ToricCodeCount> {
    if l < 1 {
        return refuse(RefusalCode::InvalidInput, "L must be >= 1");
    }
    if l > MAX_TORIC_L {
        return refuse(
            RefusalCode::BudgetExhausted,
            format!("L = {l} exceeds {MAX_TORIC_L}"),
        );
    }
    let n = 2 * l * l;
    let words = n.div_ceil(64);
    let h = |i: usize, j: usize| (i % l) * l + (j % l);
    let v = |i: usize, j: usize| l * l + (i % l) * l + (j % l);
    let mut stars = Vec::with_capacity(l * l);
    let mut plaquettes = Vec::with_capacity(l * l);
    for i in 0..l {
        for j in 0..l {
            let mut s = vec![0u64; words];
            for e in [h(i, j), h(i, j + l - 1), v(i, j), v(i + l - 1, j)] {
                flip(&mut s, e);
            }
            stars.push(s);
            let mut p = vec![0u64; words];
            for e in [h(i, j), h(i + 1, j), v(i, j), v(i, j + 1)] {
                flip(&mut p, e);
            }
            plaquettes.push(p);
        }
    }
    let stabilizers_commute = stars.iter().all(|s| {
        plaquettes.iter().all(|p| {
            s.iter().zip(p).map(|(a, b)| (a & b).count_ones()).sum::<u32>() % 2 == 0
        })
    });
    let rank_x = gf2_rank(stars, n);
    let rank_z = gf2_rank(plaquettes, n);
    Ok(ToricCodeCount {
        l,
        n_qubits: n,
        rank_x,
        rank_z,
        stabilizers_commute,
        logical_qubits: n - rank_x - rank_z,
    })
}
