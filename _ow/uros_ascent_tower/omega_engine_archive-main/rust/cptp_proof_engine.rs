//! --- yaml
//! title: cptp_proof_engine
//! file_name: cptp_proof_engine.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/engines/cptp_proof_engine.rs
//! status: Goo
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! ---

/// CPTP Monotonicity Proof Engine (Rust Accelerator)
///
/// Provides a fused `batch_verify_cptp_monotonicity` kernel that takes
/// raw density matrix data (flat f64 arrays), per-qubit Kraus unitaries,
/// and the covering edge list, then returns H^1_norm values for each trial
/// in a single FFI call.
///
/// This eliminates all Python object overhead from the hot loop:
///   - No DensityMatrix construction per event per trial
///   - No QuantumPresheaf copy per trial
///   - No Python-level SVD dispatch per edge
///
/// The SVD for matrices up to 8×8 uses a direct Jacobi iteration,
/// avoiding LAPACK linkage entirely — keeping the build dependency-free.

use pyo3::prelude::*;
use std::f64::consts::PI;

// =============================================================================
// Complex number type (stack-allocated, Copy)
// =============================================================================

#[derive(Clone, Copy, Debug)]
struct C64 {
    re: f64,
    im: f64,
}

impl C64 {
    #[inline(always)]
    fn new(re: f64, im: f64) -> Self { C64 { re, im } }
    #[inline(always)]
    fn zero() -> Self { C64 { re: 0.0, im: 0.0 } }
    #[inline(always)]
    fn conj(self) -> Self { C64 { re: self.re, im: -self.im } }
    #[inline(always)]
    fn norm_sq(self) -> f64 { self.re * self.re + self.im * self.im }
    #[inline(always)]
    fn norm(self) -> f64 { self.norm_sq().sqrt() }
}

impl std::ops::Add for C64 {
    type Output = C64;
    #[inline(always)]
    fn add(self, rhs: C64) -> C64 { C64 { re: self.re + rhs.re, im: self.im + rhs.im } }
}

impl std::ops::AddAssign for C64 {
    #[inline(always)]
    fn add_assign(&mut self, rhs: C64) { self.re += rhs.re; self.im += rhs.im; }
}

impl std::ops::Sub for C64 {
    type Output = C64;
    #[inline(always)]
    fn sub(self, rhs: C64) -> C64 { C64 { re: self.re - rhs.re, im: self.im - rhs.im } }
}

impl std::ops::Mul for C64 {
    type Output = C64;
    #[inline(always)]
    fn mul(self, rhs: C64) -> C64 {
        C64 {
            re: self.re * rhs.re - self.im * rhs.im,
            im: self.re * rhs.im + self.im * rhs.re,
        }
    }
}

impl std::ops::Mul<f64> for C64 {
    type Output = C64;
    #[inline(always)]
    fn mul(self, s: f64) -> C64 { C64 { re: self.re * s, im: self.im * s } }
}

// =============================================================================
// Small dense matrix (stack or heap, row-major, complex)
// =============================================================================

/// Dense complex matrix, row-major, max 8×8 for our use case.
#[derive(Clone, Debug)]
struct DenseMat {
    rows: usize,
    cols: usize,
    data: Vec<C64>, // rows * cols
}

impl DenseMat {
    fn zeros(rows: usize, cols: usize) -> Self {
        DenseMat { rows, cols, data: vec![C64::zero(); rows * cols] }
    }

    #[inline(always)]
    fn get(&self, i: usize, j: usize) -> C64 {
        self.data[i * self.cols + j]
    }

    #[inline(always)]
    fn set(&mut self, i: usize, j: usize, v: C64) {
        self.data[i * self.cols + j] = v;
    }

    /// Convert from flat f64 pairs: [re0, im0, re1, im1, ...]
    fn from_flat_complex(dim: usize, flat: &[f64]) -> Self {
        assert!(flat.len() >= dim * dim * 2, "Flat buffer too small");
        let mut mat = DenseMat::zeros(dim, dim);
        for i in 0..dim {
            for j in 0..dim {
                let idx = (i * dim + j) * 2;
                mat.set(i, j, C64::new(flat[idx], flat[idx + 1]));
            }
        }
        mat
    }

    /// Matrix multiply: self * other
    fn matmul(&self, other: &DenseMat) -> DenseMat {
        assert_eq!(self.cols, other.rows);
        let mut result = DenseMat::zeros(self.rows, other.cols);
        for i in 0..self.rows {
            for j in 0..other.cols {
                let mut s = C64::zero();
                for k in 0..self.cols {
                    s += self.get(i, k) * other.get(k, j);
                }
                result.set(i, j, s);
            }
        }
        result
    }

    /// Conjugate transpose (dagger)
    fn dagger(&self) -> DenseMat {
        let mut result = DenseMat::zeros(self.cols, self.rows);
        for i in 0..self.rows {
            for j in 0..self.cols {
                result.set(j, i, self.get(i, j).conj());
            }
        }
        result
    }

    /// A† * A → Hermitian matrix for SVD
    fn ata(&self) -> DenseMat {
        self.dagger().matmul(self)
    }

    /// Schatten 1-norm: sum of singular values = Tr(sqrt(A†A))
    /// Uses Jacobi eigenvalue iteration on A†A (Hermitian).
    fn schatten_1_norm(&self) -> f64 {
        if self.rows == 0 || self.cols == 0 {
            return 0.0;
        }
        let dim = self.rows.min(self.cols);
        if dim == 1 {
            return self.get(0, 0).norm();
        }

        // Compute A†A
        let ata = self.ata();

        // Extract eigenvalues of the Hermitian matrix A†A via Jacobi
        let eigenvalues = jacobi_eigenvalues_hermitian(&ata);

        // Singular values = sqrt(eigenvalues of A†A)
        eigenvalues.iter().map(|&ev| ev.max(0.0).sqrt()).sum()
    }

    /// Partial trace: trace out the "environment" factor.
    /// Given rho on H_A ⊗ H_E with dim = d_A * d_E, returns rho_A.
    fn partial_trace(&self, keep_dim: usize) -> DenseMat {
        let d_total = self.rows;
        if d_total % keep_dim != 0 || keep_dim >= d_total {
            return self.clone(); // No trace needed or incompatible
        }
        let d_env = d_total / keep_dim;
        let mut result = DenseMat::zeros(keep_dim, keep_dim);

        for i in 0..keep_dim {
            for j in 0..keep_dim {
                let mut val = C64::zero();
                for k in 0..d_env {
                    let row = i * d_env + k;
                    let col = j * d_env + k;
                    val += self.get(row, col);
                }
                result.set(i, j, val);
            }
        }
        result
    }

    /// Kronecker product: self ⊗ other
    fn kron(&self, other: &DenseMat) -> DenseMat {
        let nr = self.rows * other.rows;
        let nc = self.cols * other.cols;
        let mut result = DenseMat::zeros(nr, nc);

        for i1 in 0..self.rows {
            for j1 in 0..self.cols {
                let s = self.get(i1, j1);
                for i2 in 0..other.rows {
                    for j2 in 0..other.cols {
                        let v = s * other.get(i2, j2);
                        result.set(i1 * other.rows + i2, j1 * other.cols + j2, v);
                    }
                }
            }
        }
        result
    }
}

// =============================================================================
// Jacobi eigenvalue algorithm for Hermitian matrices (up to 8×8)
// =============================================================================

/// Compute eigenvalues of a Hermitian matrix using Jacobi rotations.
/// Returns eigenvalues (real, since the matrix is Hermitian).
fn jacobi_eigenvalues_hermitian(mat: &DenseMat) -> Vec<f64> {
    let n = mat.rows;
    assert_eq!(n, mat.cols);

    // Work on a real representation: for Hermitian A, eigenvalues are real.
    // We use the 2n×2n real embedding, but for small n it's faster to just
    // iterate on the Hermitian matrix directly.

    // Copy to mutable working matrix (only upper triangle needed for Hermitian)
    let mut a = mat.clone();

    let max_iters = 100 * n * n;
    let eps = 1e-14;

    for _ in 0..max_iters {
        // Find the off-diagonal element with largest magnitude
        let mut max_val = 0.0_f64;
        let mut pi = 0;
        let mut pj = 1;

        for i in 0..n {
            for j in (i + 1)..n {
                let mag = a.get(i, j).norm_sq();
                if mag > max_val {
                    max_val = mag;
                    pi = i;
                    pj = j;
                }
            }
        }

        if max_val.sqrt() < eps {
            break; // Converged
        }

        // Jacobi rotation to zero out a[pi][pj]
        // For Hermitian: use Givens rotation in the complex plane
        let aii = a.get(pi, pi).re;
        let ajj = a.get(pj, pj).re;
        let aij = a.get(pi, pj);

        let diff = ajj - aii;
        let r = (diff * diff + 4.0 * aij.norm_sq()).sqrt();

        let cos_theta;
        let sin_theta_c64; // complex sin(theta) * exp(i*phi)

        if r < eps {
            cos_theta = 1.0 / 2.0_f64.sqrt();
            sin_theta_c64 = C64::new(1.0 / 2.0_f64.sqrt(), 0.0);
        } else {
            // tan(2*theta) = 2|a_ij| / (a_jj - a_ii)
            let aij_norm = aij.norm();
            if aij_norm < eps {
                continue;
            }
            let phase = C64::new(aij.re / aij_norm, aij.im / aij_norm); // exp(i*phi)

            let tau = diff / (2.0 * aij_norm);
            let t = if tau >= 0.0 {
                1.0 / (tau + (1.0 + tau * tau).sqrt())
            } else {
                -1.0 / (-tau + (1.0 + tau * tau).sqrt())
            };

            cos_theta = 1.0 / (1.0 + t * t).sqrt();
            let st = t * cos_theta;
            sin_theta_c64 = phase * st;
        }

        let c = cos_theta;
        let s = sin_theta_c64;
        let sc = s.conj();

        // Apply rotation: columns pi and pj
        for k in 0..n {
            let aki = a.get(k, pi);
            let akj = a.get(k, pj);
            // new a[k][pi] = c * a[k][pi] + s^* * a[k][pj]
            // new a[k][pj] = -s * a[k][pi] + c * a[k][pj]
            let new_ki = aki * c + akj * sc;
            let new_kj = aki * (s * (-1.0)) + akj * c;
            a.set(k, pi, new_ki);
            a.set(k, pj, new_kj);
        }

        // Apply rotation: rows pi and pj
        for k in 0..n {
            let aik = a.get(pi, k);
            let ajk = a.get(pj, k);
            let new_ik = aik * c + ajk * s;
            let new_jk = aik * (sc * (-1.0)) + ajk * c;
            a.set(pi, k, new_ik);
            a.set(pj, k, new_jk);
        }
    }

    // Eigenvalues are the diagonal entries
    (0..n).map(|i| a.get(i, i).re).collect()
}

// =============================================================================
// CPTP Channel Application (Product Unitaries)
// =============================================================================

/// Apply a product-unitary channel to a density matrix.
///
/// channel_data: flat array of [n_terms * n_qubits * 2*2*2] f64 values.
///   Each term: probability (1 f64), then n_qubits * 8 f64 (2×2 complex unitary per qubit).
/// probs: probabilities for each term.
/// qubit_us: per-term per-qubit 2×2 unitaries as flat [re00, im00, re01, im01, re10, im10, re11, im11].
fn apply_product_unitary_channel(
    rho: &DenseMat,
    probs: &[f64],
    qubit_us: &[Vec<[f64; 8]>], // qubit_us[term][qubit] = [re00, im00, re01, im01, re10, im10, re11, im11]
    n_qubits: usize,
) -> DenseMat {
    let dim = rho.rows;
    let mut result = DenseMat::zeros(dim, dim);

    for (k, &prob) in probs.iter().enumerate() {
        // Build full unitary as tensor product of per-qubit unitaries
        let mut u_full = DenseMat::zeros(1, 1);
        u_full.set(0, 0, C64::new(1.0, 0.0));

        for q in 0..n_qubits {
            let u2x2 = if q < qubit_us[k].len() {
                let d = &qubit_us[k][q];
                let mut m = DenseMat::zeros(2, 2);
                m.set(0, 0, C64::new(d[0], d[1]));
                m.set(0, 1, C64::new(d[2], d[3]));
                m.set(1, 0, C64::new(d[4], d[5]));
                m.set(1, 1, C64::new(d[6], d[7]));
                m
            } else {
                // Identity
                let mut m = DenseMat::zeros(2, 2);
                m.set(0, 0, C64::new(1.0, 0.0));
                m.set(1, 1, C64::new(1.0, 0.0));
                m
            };
            u_full = u_full.kron(&u2x2);
        }

        // Truncate if needed
        if u_full.rows > dim || u_full.cols > dim {
            let mut truncated = DenseMat::zeros(dim, dim);
            for i in 0..dim {
                for j in 0..dim {
                    if i < u_full.rows && j < u_full.cols {
                        truncated.set(i, j, u_full.get(i, j));
                    }
                }
            }
            u_full = truncated;
        }

        // U * rho * U†
        let u_dag = u_full.dagger();
        let term = u_full.matmul(rho).matmul(&u_dag);

        // Accumulate: result += prob * term
        for i in 0..dim {
            for j in 0..dim {
                let cur = result.get(i, j);
                result.set(i, j, cur + term.get(i, j) * prob);
            }
        }
    }

    result
}

// =============================================================================
// H^1_norm computation: fused coboundary norm over edges
// =============================================================================

/// Compute H^1_norm from flat state data and edge list.
///
/// states: Map from event_label -> (dim, flat_complex_data[dim*dim*2])
/// edges: covering edges [(a, b)] where a ≺ b (Hasse)
/// dims: Map from event_label -> local dimension
///
/// Returns (coboundary_norm, h1_norm, n_edges)
fn compute_h1_from_data(
    states: &[(usize, usize, Vec<f64>)], // (label, dim, flat_data)
    edges: &[(usize, usize)],            // (a_label, b_label) where a ≺ b
) -> (f64, f64, usize) {
    // Build lookup: label -> (dim, matrix)
    let mut state_map: std::collections::HashMap<usize, (usize, DenseMat)> =
        std::collections::HashMap::new();

    for (label, dim, flat) in states {
        let mat = DenseMat::from_flat_complex(*dim, flat);
        state_map.insert(*label, (*dim, mat));
    }

    let mut total_norm = 0.0;
    let mut valid_edges = 0_usize;

    for &(a_label, b_label) in edges {
        let (d_a, rho_a) = match state_map.get(&a_label) {
            Some(s) => s,
            None => continue,
        };
        let (d_b, rho_b) = match state_map.get(&b_label) {
            Some(s) => s,
            None => continue,
        };

        // Restriction: rho_{b->a} = Tr_env(rho_b) with keep_dim = d_a
        let restricted = if *d_a < *d_b && *d_b % *d_a == 0 {
            rho_b.partial_trace(*d_a)
        } else if *d_a >= *d_b {
            rho_b.clone()
        } else {
            // Dimension incompatible — maximally mixed fallback
            let mut mm = DenseMat::zeros(*d_a, *d_a);
            let inv = 1.0 / (*d_a as f64);
            for i in 0..*d_a {
                mm.set(i, i, C64::new(inv, 0.0));
            }
            mm
        };

        // Diff = restricted - rho_a  (use min dim)
        let d = (*d_a).min(restricted.rows);
        let mut diff = DenseMat::zeros(d, d);
        for i in 0..d {
            for j in 0..d {
                let r = if i < restricted.rows && j < restricted.cols {
                    restricted.get(i, j)
                } else {
                    C64::zero()
                };
                let a = if i < rho_a.rows && j < rho_a.cols {
                    rho_a.get(i, j)
                } else {
                    C64::zero()
                };
                diff.set(i, j, r - a);
            }
        }

        // Schatten 1-norm
        let norm = diff.schatten_1_norm();
        total_norm += norm;
        valid_edges += 1;
    }

    let normalizer = valid_edges as f64 * 2.0;
    let h1 = if normalizer > 0.0 {
        (total_norm / normalizer).min(1.0)
    } else {
        0.0
    };

    (total_norm, h1, valid_edges)
}

// =============================================================================
// PyO3 interface
// =============================================================================

/// Batch CPTP monotonicity verification — the hot kernel.
///
/// Arguments (all flat arrays for zero-copy FFI):
///   states_flat: List of tuples (label: int, dim: int, data: List[float])
///                where data is [re00, im00, re01, im01, ...] row-major.
///   edges: List of tuples (a_label: int, b_label: int) — Hasse covering edges.
///   channel_probs: List[List[float]] — per-trial probabilities for each Kraus term.
///   channel_unitaries: List[List[List[List[float]]]] —
///       [trial][term][qubit] = [re00, im00, re01, im01, re10, im10, re11, im11]
///   n_qubits: int — number of qubits per product unitary.
///
/// Returns:
///   List of (h1_before: float, h1_after: float, is_monotone: bool) per trial.
#[pyfunction]
#[pyo3(signature = (states_flat, edges, channel_probs, channel_unitaries, n_qubits))]
pub fn batch_verify_cptp_monotonicity(
    states_flat: Vec<(usize, usize, Vec<f64>)>,
    edges: Vec<(usize, usize)>,
    channel_probs: Vec<Vec<f64>>,
    channel_unitaries: Vec<Vec<Vec<Vec<f64>>>>,
    n_qubits: usize,
) -> PyResult<Vec<(f64, f64, bool)>> {
    let n_trials = channel_probs.len();
    if n_trials != channel_unitaries.len() {
        return Err(pyo3::exceptions::PyValueError::new_err(
            "channel_probs and channel_unitaries must have same length",
        ));
    }

    // Compute initial H^1
    let (_raw, h1_before, _n_edges) = compute_h1_from_data(&states_flat, &edges);

    // Build initial state lookup
    let mut state_map: std::collections::HashMap<usize, (usize, DenseMat)> =
        std::collections::HashMap::new();
    for (label, dim, flat) in &states_flat {
        let mat = DenseMat::from_flat_complex(*dim, flat);
        state_map.insert(*label, (*dim, mat));
    }

    let tolerance = 1e-8;
    let mut results = Vec::with_capacity(n_trials);

    for trial in 0..n_trials {
        let probs = &channel_probs[trial];
        let unitaries_raw = &channel_unitaries[trial];

        // Convert unitaries to internal format
        let n_terms = probs.len();
        let mut qubit_us: Vec<Vec<[f64; 8]>> = Vec::with_capacity(n_terms);

        for t in 0..n_terms {
            let term_data = &unitaries_raw[t];
            let mut term_qubits: Vec<[f64; 8]> = Vec::new();
            for q_data in term_data {
                if q_data.len() >= 8 {
                    let mut arr = [0.0_f64; 8];
                    arr.copy_from_slice(&q_data[..8]);
                    term_qubits.push(arr);
                }
            }
            qubit_us.push(term_qubits);
        }

        // Apply channel to every state
        let mut noisy_states: Vec<(usize, usize, Vec<f64>)> = Vec::new();

        for (label, (dim, rho)) in &state_map {
            let noisy = apply_product_unitary_channel(rho, probs, &qubit_us, n_qubits);

            // Convert back to flat
            let mut flat = Vec::with_capacity(dim * dim * 2);
            for i in 0..*dim {
                for j in 0..*dim {
                    let v = noisy.get(i, j);
                    flat.push(v.re);
                    flat.push(v.im);
                }
            }
            noisy_states.push((*label, *dim, flat));
        }

        // Compute H^1 after channel
        let (_raw_after, h1_after, _) = compute_h1_from_data(&noisy_states, &edges);

        let is_monotone = h1_after <= h1_before + tolerance;
        results.push((h1_before, h1_after, is_monotone));
    }

    Ok(results)
}

/// Compute H^1_norm from raw state data.
///
/// Pure computation, no channel application. Useful for validation.
#[pyfunction]
pub fn compute_h1_norm(
    states_flat: Vec<(usize, usize, Vec<f64>)>,
    edges: Vec<(usize, usize)>,
) -> PyResult<f64> {
    let (_, h1, _) = compute_h1_from_data(&states_flat, &edges);
    Ok(h1)
}

// =============================================================================
// Tests
// =============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_c64_basic() {
        let a = C64::new(1.0, 2.0);
        let b = C64::new(3.0, -1.0);
        let c = a * b;
        // (1+2i)(3-i) = 3-i+6i-2i² = 3+5i+2 = 5+5i
        assert!((c.re - 5.0).abs() < 1e-10);
        assert!((c.im - 5.0).abs() < 1e-10);
    }

    #[test]
    fn test_identity_matrix_partial_trace() {
        // I_4 = I_2 ⊗ I_2, partial trace should give 2 * I_2
        let mut m = DenseMat::zeros(4, 4);
        for i in 0..4 {
            m.set(i, i, C64::new(0.25, 0.0)); // I/4 (normalized)
        }
        let traced = m.partial_trace(2);
        // Tr_env(I/4) on H_2⊗H_2 = I/2
        assert!((traced.get(0, 0).re - 0.5).abs() < 1e-10);
        assert!((traced.get(1, 1).re - 0.5).abs() < 1e-10);
        assert!(traced.get(0, 1).norm() < 1e-10);
    }

    #[test]
    fn test_schatten_norm_identity() {
        // ||I/2 - I/2||_1 = 0
        let mut a = DenseMat::zeros(2, 2);
        a.set(0, 0, C64::new(0.0, 0.0));
        a.set(1, 1, C64::new(0.0, 0.0));
        assert!(a.schatten_1_norm() < 1e-10);
    }

    #[test]
    fn test_schatten_norm_pure_diff() {
        // ||0><0| - |1><1||_1 = 2
        let mut diff = DenseMat::zeros(2, 2);
        diff.set(0, 0, C64::new(1.0, 0.0));
        diff.set(1, 1, C64::new(-1.0, 0.0));
        let norm = diff.schatten_1_norm();
        assert!((norm - 2.0).abs() < 1e-8, "Expected 2.0, got {}", norm);
    }

    #[test]
    fn test_kron_2x2() {
        // Test Kronecker product of two 2x2 identity matrices
        let mut i2 = DenseMat::zeros(2, 2);
        i2.set(0, 0, C64::new(1.0, 0.0));
        i2.set(1, 1, C64::new(1.0, 0.0));

        let i4 = i2.kron(&i2);
        assert_eq!(i4.rows, 4);
        assert_eq!(i4.cols, 4);
        for i in 0..4 {
            for j in 0..4 {
                let expected = if i == j { 1.0 } else { 0.0 };
                assert!((i4.get(i, j).re - expected).abs() < 1e-10);
            }
        }
    }

    #[test]
    fn test_h1_consistent_states() {
        // Two events with identical 2×2 states → H^1 = 0
        let rho = vec![1.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0]; // |0><0|
        let states = vec![
            (0_usize, 2_usize, rho.clone()),
            (1_usize, 2_usize, rho),
        ];
        let edges = vec![(0_usize, 1_usize)];
        let (_, h1, _) = compute_h1_from_data(&states, &edges);
        assert!(h1 < 1e-10, "Expected H1≈0 for identical states, got {}", h1);
    }

    #[test]
    fn test_h1_inconsistent_states() {
        // Two events with orthogonal 2×2 states → H^1 > 0
        let rho0 = vec![1.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0]; // |0><0|
        let rho1 = vec![0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 1.0, 0.0]; // |1><1|
        let states = vec![
            (0_usize, 2_usize, rho0),
            (1_usize, 2_usize, rho1),
        ];
        let edges = vec![(0_usize, 1_usize)];
        let (_, h1, _) = compute_h1_from_data(&states, &edges);
        assert!(h1 > 0.1, "Expected H1>0 for orthogonal states, got {}", h1);
    }
}
