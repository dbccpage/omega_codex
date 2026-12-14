//! Renormalization over epistemic presentations.
//!
//! A coarse-graining is a CPTP channel R : D(H_fine) -> D(H_coarse). A set of
//! *protected queries* (diagonal observables Q_i on the fine space) is
//! preserved when coarse observables q_i exist with
//!
//! `   Tr(rho Q_i) = Tr(R(rho) q_i)   for all admissible rho.`
//!
//! By trace duality this holds for ALL states iff the Heisenberg defect
//!
//! `   M_i = R*(q_i) - Q_i`
//!
//! is the zero matrix, where R*(q) = sum_k K_k^dagger q K_k. When no exact
//! q_i exists we quantify the residual:
//!
//! * `uniform_residual(M)` = max(|lambda_max(M)|, |lambda_min(M)|) — the
//!   worst-case violation over ALL density operators (Rayleigh-Ritz: the
//!   supremum of a linear functional over the state space is an extreme
//!   eigenvalue).
//! * `solve_preservation_diagonal` decides exactly (for classical /
//!   partial-trace coarse-grainers) whether a coarse observable exists, and
//!   otherwise returns a *relevance witness*: two basis states with identical
//!   coarse images but different protected values. The distinction between
//!   them is relevant and must be restored (the lift obligation).
//!
//! The connection to the recovered Aleph-IR "surviving rule" — keep exactly
//! the distinctions a permitted continuation can expose to a protected
//! observation — is recorded in EPISTEMIC_REASONING.md.

use crate::channel::Channel;
use crate::density::Density;
use crate::linalg::{hermitian_eigenvalues, Mat};

/// The Heisenberg defect M = R*(q_coarse) - Q_protected (input-space
/// Hermitian matrix).
pub fn observable_defect(channel: &Channel, q_coarse: &Mat, q_protected: &Mat) -> Mat {
    channel.adjoint_apply(q_coarse).sub(q_protected)
}

/// Worst-case |Tr(rho M)| over all density operators rho (Rayleigh-Ritz):
/// max(|lambda_max|, |lambda_min|).
pub fn uniform_residual(defect: &Mat) -> f64 {
    let eigs = hermitian_eigenvalues(defect);
    let max = eigs.last().copied().unwrap_or(0.0);
    let min = eigs.first().copied().unwrap_or(0.0);
    max.abs().max(min.abs())
}

/// Worst-case |Tr(rho M)| over a declared finite set of admissible states.
pub fn residual_on_states(defect: &Mat, states: &[Density]) -> f64 {
    states
        .iter()
        .map(|s| (defect.matmul(s.mat()).trace().re).abs())
        .fold(0.0, f64::max)
}

/// Outcome of the exact preservation decision.
pub enum Preservation {
    /// Exact coarse observable exists (its diagonal over coarse basis
    /// states). The defect M = R*(q_hat) - Q is then exactly zero.
    Solved { q_hat: Vec<f64> },
    /// No exact coarse observable exists: basis states x and x' have
    /// identical coarse images (equal backward rows) but different protected
    /// values. The distinction is relevant and must be retained; the lift
    /// obligation is recorded.
    Impossible { witness: (usize, usize) },
}

/// Decide whether a diagonal protected observable survives a channel.
///
/// The condition is `sum_y w[x][y] * q_hat[y] = q[x]` for every basis state
/// x, with backward weights `w[x][y] = sum_k |K_k[y, x]|^2`. For dyadic
/// data this is decided with exact arithmetic; the witness search is exact.
pub fn solve_preservation_diagonal(channel: &Channel, q_diag: &[f64]) -> Preservation {
    let in_dim = channel.in_dim;
    let out_dim = channel.out_dim;
    assert_eq!(q_diag.len(), in_dim);
    // backward weights w[x][y] = sum_k |K_k[y, x]|^2
    let mut w = vec![vec![0.0f64; out_dim]; in_dim];
    for k in &channel.kraus {
        for x in 0..in_dim {
            for y in 0..out_dim {
                w[x][y] += k.get(y, x).norm_sq();
            }
        }
    }
    let find_witness = |w: &Vec<Vec<f64>>, q: &[f64]| -> Option<(usize, usize)> {
        for x in 0..in_dim {
            for x2 in (x + 1)..in_dim {
                let rows_equal = (0..out_dim).all(|y| (w[x][y] - w[x2][y]).abs() < 1e-12);
                if rows_equal && q[x] != q[x2] {
                    return Some((x, x2));
                }
            }
        }
        None
    };
    if let Some(witness) = find_witness(&w, q_diag) {
        return Preservation::Impossible { witness };
    }
    // Gaussian elimination on w q_hat = q (small dims).
    let n = out_dim;
    let m = in_dim;
    let mut a = w.clone();
    let mut b = q_diag.to_vec();
    let mut pivots: Vec<(usize, usize)> = Vec::new(); // (col, row)
    let mut used_rows = vec![false; m];
    for col in 0..n {
        let mut pivot = None;
        for r in 0..m {
            if !used_rows[r] && a[r][col].abs() > 1e-12 {
                pivot = Some(r);
                break;
            }
        }
        if let Some(p) = pivot {
            used_rows[p] = true;
            pivots.push((col, p));
            let d = a[p][col];
            for y in 0..n {
                a[p][y] /= d;
            }
            b[p] /= d;
            for r in 0..m {
                if r == p {
                    continue;
                }
                let f = a[r][col];
                if f.abs() < 1e-15 {
                    continue;
                }
                for y in 0..n {
                    a[r][y] -= f * a[p][y];
                }
                b[r] -= f * b[p];
            }
        }
    }
    let mut q_hat = vec![0.0f64; n];
    for &(col, p) in &pivots {
        q_hat[col] = b[p];
    }
    for r in 0..m {
        let lhs: f64 = (0..n).map(|y| w[r][y] * q_hat[y]).sum();
        if (lhs - q_diag[r]).abs() > 1e-9 {
            if let Some(witness) = find_witness(&w, q_diag) {
                return Preservation::Impossible { witness };
            }
            return Preservation::Impossible { witness: (0, 0) };
        }
    }
    Preservation::Solved { q_hat }
}

/// Iterate a coarse-graining k times and report step trace distances
/// (diagnostics): the approach to a fixed point of repeated abstraction.
pub fn iterate_fixed_point(channel: &Channel, rho: &Mat, steps: usize) -> (Mat, Vec<f64>) {
    let mut cur = rho.clone();
    let mut dists = Vec::new();
    for _ in 0..steps {
        let next = channel.apply(&cur);
        let d = crate::linalg::trace_norm(&next.sub(&cur)) * 0.5;
        dists.push(d);
        cur = next;
    }
    (cur, dists)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::channel::Admission;

    fn xor_obs(a_bit: usize, b_bit: usize) -> Vec<f64> {
        // XOR over the 8 basis states of 3 qubits ordered (x1, x2, x3) with
        // bit 2 = x1, bit 1 = x2, bit 0 = x3.
        (0..8usize)
            .map(|i| (((i >> a_bit) & 1) ^ ((i >> b_bit) & 1)) as f64)
            .collect()
    }

    #[test]
    fn marginalizing_x2_preserves_xor13_exactly() {
        // coarse = keep (x1, x3); XOR(x1, x3) factors through the marginal.
        let ch = Channel::partial_trace_channel(&[2, 2, 2], &[0, 2]).unwrap();
        let q = xor_obs(2, 0); // x1 (bit2) xor x3 (bit0)
        match solve_preservation_diagonal(&ch, &q) {
            Preservation::Solved { q_hat } => {
                let defect = observable_defect(&ch, &Mat::diag(&q_hat), &Mat::diag(&q));
                assert!(
                    defect.data.iter().all(|v| v.re == 0.0 && v.im == 0.0),
                    "defect must be bitwise zero"
                );
                // the coarse observable IS XOR over the (x1, x3) coarse space
                let expected: Vec<f64> = (0..4)
                    .map(|c| {
                        let parts = crate::linalg::decompose_index(c, &[2, 2]);
                        (parts[0] ^ parts[1]) as f64
                    })
                    .collect();
                assert_eq!(q_hat, expected);
            }
            Preservation::Impossible { .. } => panic!("XOR13 must be preservable"),
        }
    }

    #[test]
    fn marginalizing_x2_breaks_xor12_with_witness() {
        let ch = Channel::partial_trace_channel(&[2, 2, 2], &[0, 2]).unwrap();
        let q = xor_obs(2, 1); // x1 xor x2
        match solve_preservation_diagonal(&ch, &q) {
            Preservation::Impossible { witness } => {
                let (a, b) = witness;
                let pa = crate::linalg::decompose_index(a, &[2, 2, 2]);
                let pb = crate::linalg::decompose_index(b, &[2, 2, 2]);
                assert_eq!((pa[0], pa[2]), (pb[0], pb[2]), "same coarse image");
                assert_ne!(q[a], q[b], "protected value differs");
            }
            Preservation::Solved { .. } => panic!("XOR12 cannot survive marginalizing x2"),
        }
    }

    #[test]
    fn uniform_residual_bounded_by_extreme_eigenvalue() {
        // dephasing channel on 1 qubit; protected |+><+|; proposed coarse
        // |0><0|: defect = |0><0| - |+><+| has eigenvalues -1/sqrt2, +1/sqrt2,
        // so the worst-case violation over ALL states is 1/sqrt2.
        let p0 = Mat::diag(&[1.0, 0.0]);
        let p1 = Mat::diag(&[0.0, 1.0]);
        let ch = Channel::dephasing_basis(&[p0, p1], Admission::ExactTracePreserving).unwrap();
        let qplus = Mat::from_real(2, 2, &[0.5, 0.5, 0.5, 0.5]);
        let defect = observable_defect(&ch, &Mat::diag(&[1.0, 0.0]), &qplus);
        let r = uniform_residual(&defect);
        assert!((r - 0.5f64.sqrt()).abs() < 1e-9, "residual {}", r);
    }

    #[test]
    fn dephasing_fixed_point_is_idempotent_exact() {
        let p0 = Mat::diag(&[1.0, 0.0]);
        let p1 = Mat::diag(&[0.0, 1.0]);
        let ch = Channel::dephasing_basis(&[p0, p1], Admission::ExactTracePreserving).unwrap();
        let rho = Mat::from_real(2, 2, &[0.5, 0.5, 0.5, 0.5]);
        let (fixed, dists) = iterate_fixed_point(&ch, &rho, 3);
        let _ = fixed;
        assert!((dists[0] - 0.5).abs() < 1e-12);
        assert_eq!(dists[1], 0.0);
        assert_eq!(dists[2], 0.0);
        assert_eq!(fixed.get(0, 0).re, 0.5);
        assert_eq!(fixed.get(0, 1).re, 0.0);
    }
}
