// --- begin source: omega_engine_v0.1.0__obstruction_engine__types__density_matrix.rs bytes=25158 sha256=3c9187c31f6dad23ef4e55cfc6a02d07c0d9568aa00e3121f8cf234f02a2817a
//! # SBE — Density Matrix
//!
//! Density matrix rho in D(H) for finite-dimensional Hilbert spaces.
//!
//! Represents quantum states as positive semidefinite Hermitian matrices
//! with unit trace. Provides constructors (pure, mixed, thermal, Bloch),
//! physical observables (purity, entropy, coherence), and subsystem
//! operations (tensor product, partial trace, unitary evolution).
//!
//! This module knows nothing about text, proofs, or LLMs.
//! It is pure Hilbert space mechanics.

use crate::obstruction_engine::algebra::scalars::complex::C64;
use crate::obstruction_engine::contracts::base_contracts::kinds::BaseType;
use crate::obstruction_engine::contracts::base_contracts::sealed::Sealed;
use crate::obstruction_engine::engines::eigensolver::{jacobi_eigen_full, jacobi_eigenvalues};

// ============================================================================
// Density Matrix
// ============================================================================

/// Density matrix ρ for an n-dimensional Hilbert space.
///
/// Row-major storage: `data[i * dim + j]` = ρ_{ij}.
#[derive(Clone, Debug)]
pub struct DensityMatrix {
    pub dim: usize,
    pub data: Vec<C64>,
}

#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
pub enum DensityMatrixError {
    #[error("density matrix dimension must be positive")]
    ZeroDimension,
    #[error("density matrix data length mismatch: expected {expected}, got {actual}")]
    ShapeMismatch { expected: usize, actual: usize },
    #[error("density matrix contains non-finite entry at index {index}")]
    NonFiniteEntry { index: usize },
}

impl Sealed for DensityMatrix {}
impl BaseType for DensityMatrix {
    fn schema() -> &'static crate::obstruction_engine::contracts::base_contracts::kinds::SchemaRef {
        static STUB_SCHEMA: crate::obstruction_engine::contracts::base_contracts::kinds::SchemaRef = crate::obstruction_engine::contracts::base_contracts::kinds::SchemaRef("STUB_SCHEMA");
        &STUB_SCHEMA
    }
    fn validate(&self) -> Result<crate::obstruction_engine::contracts::base_contracts::kinds::ValidationWitness, crate::obstruction_engine::contracts::base_contracts::kinds::ValidationViolation> {
        Ok(crate::obstruction_engine::contracts::base_contracts::kinds::ValidationWitness { validation_id: "default_stub" })
    }
}

impl DensityMatrix {
    // --- Constructors ---

    /// Canonical constructor for a square complex matrix with explicit dimension.
    ///
    /// This validates only base carrier integrity: shape and finite entries.
    /// Physical validity (Hermiticity, trace-one, PSD) remains a separate property
    /// checked by `is_valid()` or established by the specialized constructors below.
    pub fn new(dim: usize, data: Vec<C64>) -> Result<Self, DensityMatrixError> {
        if dim == 0 {
            return Err(DensityMatrixError::ZeroDimension);
        }
        let expected = dim * dim;
        if data.len() != expected {
            return Err(DensityMatrixError::ShapeMismatch {
                expected,
                actual: data.len(),
            });
        }
        if let Some((index, _)) = data
            .iter()
            .enumerate()
            .find(|(_, value)| !value.is_finite())
        {
            return Err(DensityMatrixError::NonFiniteEntry { index });
        }
        Ok(Self { dim, data })
    }

    /// Pure state |ψ⟩⟨ψ| from a state vector (auto-normalized).
    pub fn pure(psi: &[C64]) -> Self {
        let dim = psi.len();
        assert!(dim > 0, "state vector must be non-empty");
        let norm2: f64 = psi.iter().map(|c| c.norm_sq()).sum();
        assert!(
            norm2.is_finite() && norm2 > 1e-30,
            "state vector must be non-zero and finite"
        );
        let inv = 1.0 / norm2; // single division, not two sqrt+scale

        let data = (0..dim)
            .flat_map(|i| (0..dim).map(move |j| (i, j)))
            .map(|(i, j)| (psi[i] * psi[j].conj()) * inv)
            .collect();
        DensityMatrix { dim, data }
    }

    /// Maximally mixed state I/d.
    pub fn maximally_mixed(dim: usize) -> Self {
        assert!(dim > 0);
        let p = 1.0 / dim as f64;
        let data = (0..dim)
            .flat_map(|i| (0..dim).map(move |j| if i == j { C64::real(p) } else { C64::ZERO }))
            .collect();
        DensityMatrix { dim, data }
    }

    /// Diagonal state from a probability distribution (auto-normalized).
    pub fn from_probabilities(probs: &[f64]) -> Self {
        let dim = probs.len();
        assert!(dim > 0);
        let sum: f64 = probs.iter().sum();
        assert!(
            sum.is_finite() && sum > 1e-30,
            "probabilities must sum to > 0 and be finite"
        );

        let data = (0..dim)
            .flat_map(|i| {
                (0..dim).map(move |j| {
                    if i == j {
                        C64::real(probs[i] / sum)
                    } else {
                        C64::ZERO
                    }
                })
            })
            .collect();
        DensityMatrix { dim, data }
    }

    /// Diagonal state from probability distribution.
    pub fn from_diagonal_probs(probs: &[f64]) -> Self {
        Self::from_probabilities(probs)
    }

    /// Standard trace distance between density matrices:
    ///   1/2 * ||rho - sigma||_trace.
    pub fn trace_distance(&self, other: &DensityMatrix) -> f64 {
        assert_eq!(self.dim, other.dim);

        let n = self.dim;
        let realified_dim = 2 * n;
        let realified = nalgebra::DMatrix::from_fn(realified_dim, realified_dim, |i, j| {
            let (row_block, row) = if i < n { (0, i) } else { (1, i - n) };
            let (col_block, col) = if j < n { (0, j) } else { (1, j - n) };
            let value = self.data[row * n + col] - other.data[row * n + col];

            match (row_block, col_block) {
                (0, 0) | (1, 1) => value.re,
                (0, 1) => -value.im,
                (1, 0) => value.im,
                _ => unreachable!(),
            }
        });

        let eig = nalgebra::SymmetricEigen::new(realified);
        0.25 * eig.eigenvalues.iter().map(|value| value.abs()).sum::<f64>()
    }

    /// Deprecated compatibility shim. Use `trace_distance`.
    #[deprecated(note = "Use trace_distance for standard 1/2 trace norm.")]
    pub fn trace_distance_l1(&self, other: &DensityMatrix) -> f64 {
        self.trace_distance(other)
    }

    /// Single-qubit state from Bloch vector (rₓ, rᵧ, r_z).
    /// ρ = (I + r·σ) / 2. Requires |r| ≤ 1.
    pub fn from_bloch(r: [f64; 3]) -> Self {
        let norm2 = r[0] * r[0] + r[1] * r[1] + r[2] * r[2];
        assert!(
            norm2 <= 1.0 + 1e-10,
            "|r| must be ≤ 1, got {:.6}",
            norm2.sqrt()
        );

        // ρ = [[(1+rz)/2,   (rx - i·ry)/2],
        //      [(rx + i·ry)/2, (1-rz)/2    ]]
        let data = vec![
            C64::real((1.0 + r[2]) / 2.0),
            C64::new(r[0] / 2.0, -r[1] / 2.0),
            C64::new(r[0] / 2.0, r[1] / 2.0),
            C64::real((1.0 - r[2]) / 2.0),
        ];
        DensityMatrix { dim: 2, data }
    }

    /// Thermal state ρ = exp(-βH) / Z for a diagonal Hamiltonian.
    pub fn thermal(energies: &[f64], beta: f64) -> Self {
        let dim = energies.len();
        assert!(dim > 0);
        let e_min = energies.iter().cloned().fold(f64::INFINITY, f64::min);
        let boltzmann: Vec<f64> = energies
            .iter()
            .map(|e| (-beta * (e - e_min)).exp())
            .collect();
        let z: f64 = boltzmann.iter().sum();

        let data = (0..dim)
            .flat_map(|i| {
                let b_i = boltzmann[i];
                (0..dim).map(move |j| {
                    if i == j {
                        C64::real(b_i / z)
                    } else {
                        C64::ZERO
                    }
                })
            })
            .collect();
        DensityMatrix { dim, data }
    }

    /// Construct from raw data. Enforces Hermiticity and unit trace.
    pub fn from_hermitian(dim: usize, data: Vec<C64>) -> Self {
        Self::from_hermitian_impl(dim, data, false)
    }

    /// Construct from raw data with optional PSD enforcement.
    ///
    /// When `enforce_psd` is true, negative eigenvalues are clamped to zero
    /// and the matrix is reconstructed from its spectral decomposition.
    /// This guarantees a physically valid density matrix.
    pub fn from_hermitian_psd(dim: usize, data: Vec<C64>) -> Self {
        Self::from_hermitian_impl(dim, data, true)
    }

    fn from_hermitian_impl(dim: usize, mut data: Vec<C64>, enforce_psd: bool) -> Self {
        assert_eq!(data.len(), dim * dim);
        // Symmetrize: ρ = (M + M†) / 2
        (0..dim).for_each(|i| {
            ((i + 1)..dim).for_each(|j| {
                let avg = (data[i * dim + j] + data[j * dim + i].conj()).scale(0.5);
                data[i * dim + j] = avg;
                data[j * dim + i] = avg.conj();
            });
            data[i * dim + i].im = 0.0;
        });
        // Normalize trace
        let tr: f64 = (0..dim).map(|i| data[i * dim + i].re).sum();
        assert!(
            tr.is_finite() && tr > 1e-30,
            "trace must be positive and finite"
        );
        data.iter_mut().for_each(|x| *x = x.scale(1.0 / tr));

        if enforce_psd {
            // Eigendecompose, clamp negative eigenvalues, reconstruct
            let mut dm = DensityMatrix { dim, data };
            let (eigs, vecs) = dm.eigendecomposition();
            let mut reconstructed = vec![C64::ZERO; dim * dim];
            (0..dim)
                .filter(|&col| eigs[col].max(0.0) >= 1e-15)
                .for_each(|col| {
                    let lam = eigs[col].max(0.0);
                    (0..dim)
                        .flat_map(|i| (0..dim).map(move |j| (i, j)))
                        .for_each(|(i, j)| {
                            // ρ += λ_k |v_k⟩⟨v_k|
                            reconstructed[i * dim + j] +=
                                (vecs[i * dim + col] * vecs[j * dim + col].conj()).scale(lam);
                        });
                });
            // Re-normalize trace after clamping
            let new_tr: f64 = (0..dim).map(|i| reconstructed[i * dim + i].re).sum();
            if new_tr > 1e-30 {
                reconstructed
                    .iter_mut()
                    .for_each(|x| *x = x.scale(1.0 / new_tr));
            }
            dm.data = reconstructed;
            dm
        } else {
            DensityMatrix { dim, data }
        }
    }

    // --- Access ---

    pub fn get(&self, i: usize, j: usize) -> C64 {
        debug_assert!(
            i < self.dim && j < self.dim,
            "DensityMatrix::get OOB: ({},{}) for dim {}",
            i,
            j,
            self.dim
        );
        self.data[i * self.dim + j]
    }

    pub fn dimension(&self) -> usize {
        self.dim
    }

    pub fn dim(&self) -> usize {
        self.dim
    }

    pub fn to_real_matrix(&self) -> Result<nalgebra::DMatrix<f64>, String> {
        Ok(self.to_nalgebra_real())
    }

    // --- Physical Observables ---

    /// Trace: Σᵢ ρ_{ii}. Should be 1.0 for valid states.
    pub fn trace(&self) -> f64 {
        (0..self.dim).map(|i| self.data[i * self.dim + i].re).sum()
    }

    /// Purity: Tr(ρ²) ∈ [1/d, 1].
    pub fn purity(&self) -> f64 {
        // Tr(ρ²) = Σ_{ij} |ρ_{ij}|²
        self.data.iter().map(|c| c.norm_sq()).sum()
    }

    /// Von Neumann entropy S(ρ) = -Σᵢ λᵢ ln λᵢ in **nats**.
    pub fn von_neumann_entropy(&self) -> f64 {
        let eigenvalues = self.eigenvalues();
        eigenvalues
            .iter()
            .map(|&lam| lam.max(0.0))
            .filter(|&lam| lam > 1e-15)
            .map(|lam| -lam * lam.ln())
            .sum()
    }

    /// Von Neumann entropy in bits.
    pub fn entropy_bits(&self) -> f64 {
        self.von_neumann_entropy() / std::f64::consts::LN_2
    }

    /// l₁-norm of coherence: Σ_{i≠j} |ρ_{ij}|.
    ///
    /// Uses identity: C = (Σ_{i,j} |ρ_{ij}|) - Tr(ρ).
    /// For valid density matrices with real non-negative diagonal, Tr(ρ) = 1.
    pub fn l1_coherence(&self) -> f64 {
        let total: f64 = self.data.iter().map(|c| c.norm()).sum();
        let diag: f64 = (0..self.dim)
            .map(|i| self.data[i * self.dim + i].norm())
            .sum();
        (total - diag).max(0.0)
    }

    /// Expectation value Tr(ρ · O).
    pub fn expectation(&self, observable: &DensityMatrix) -> C64 {
        assert_eq!(self.dim, observable.dim);
        let n = self.dim;
        (0..n)
            .flat_map(|i| (0..n).map(move |k| (i, k)))
            .map(|(i, k)| self.data[i * n + k] * observable.data[k * n + i])
            .fold(C64::ZERO, |acc, x| acc + x)
    }

    /// Bloch vector for a single qubit (dim=2).
    pub fn bloch_vector(&self) -> Option<[f64; 3]> {
        if self.dim != 2 {
            return None;
        }
        Some([
            2.0 * self.data[2].re,             // rₓ = 2·Re(ρ₁₀)
            2.0 * self.data[2].im,             // rᵧ = 2·Im(ρ₁₀)
            self.data[0].re - self.data[3].re, // r_z = ρ₀₀ - ρ₁₁
        ])
    }

    /// Eigenvalues of ρ (real, sorted descending).
    pub fn eigenvalues(&self) -> Vec<f64> {
        let mut work = self.data.clone();
        jacobi_eigenvalues(&mut work, self.dim)
    }

    /// Full eigendecomposition: (eigenvalues, eigenvectors) sorted by descending eigenvalue.
    ///
    /// Eigenvectors are returned as columns: `eigvecs[col * dim + row]` is the
    /// row-th component of the col-th eigenvector.
    pub fn eigendecomposition(&self) -> (Vec<f64>, Vec<C64>) {
        let mut work = self.data.clone();
        jacobi_eigen_full(&mut work, self.dim)
    }

    /// Largest eigenvalue (uses nalgebra SymmetricEigen).
    pub fn largest_eigenvalue_fast(&self) -> f64 {
        let real_mat = self.to_nalgebra_real();
        let eig = nalgebra::SymmetricEigen::new(real_mat);
        eig.eigenvalues
            .iter()
            .cloned()
            .fold(f64::NEG_INFINITY, f64::max)
    }

    /// Smallest eigenvalue (uses nalgebra SymmetricEigen).
    pub fn smallest_eigenvalue_fast(&self) -> f64 {
        let real_mat = self.to_nalgebra_real();
        let eig = nalgebra::SymmetricEigen::new(real_mat);
        eig.eigenvalues
            .iter()
            .cloned()
            .fold(f64::INFINITY, f64::min)
    }

    /// Fast entropy approximation using top-k eigenvalues.
    pub fn entropy_fast(&self, k: usize) -> f64 {
        let real_mat = self.to_nalgebra_real();
        let eig = nalgebra::SymmetricEigen::new(real_mat);
        let mut vals: Vec<f64> = eig.eigenvalues.iter().copied().collect();
        vals.sort_by(|a, b| b.partial_cmp(a).unwrap_or(std::cmp::Ordering::Equal));
        vals.iter()
            .take(k)
            .filter(|&&v| v > 1e-15)
            .map(|v| -v * v.ln())
            .sum()
    }

    /// Validity check: Hermitian, Tr ≈ 1, eigenvalues ≥ 0.
    pub fn is_valid(&self) -> bool {
        if (self.trace() - 1.0).abs() > 1e-10 {
            return false;
        }
        let hermitian_ok = (0..self.dim)
            .flat_map(|i| ((i + 1)..self.dim).map(move |j| (i, j)))
            .all(|(i, j)| {
                let diff = self.data[i * self.dim + j] - self.data[j * self.dim + i].conj();
                diff.norm() <= 1e-10
            });
        hermitian_ok && self.eigenvalues().iter().all(|&e| e > -1e-10)
    }

    // --- Subsystem Operations ---

    /// Tensor product ρ_A ⊗ ρ_B.
    pub fn tensor_product(&self, other: &DensityMatrix) -> DensityMatrix {
        let da = self.dim;
        let db = other.dim;
        let dim = da * db;
        let data = (0..da)
            .flat_map(|ia| (0..da).map(move |ja| (ia, ja)))
            .flat_map(|(ia, ja)| {
                (0..db).flat_map(move |ib| (0..db).map(move |jb| (ia, ja, ib, jb)))
            })
            .fold(vec![C64::ZERO; dim * dim], |mut acc, (ia, ja, ib, jb)| {
                acc[(ia * db + ib) * dim + (ja * db + jb)] =
                    self.data[ia * da + ja] * other.data[ib * db + jb];
                acc
            });
        DensityMatrix { dim, data }
    }

    /// Partial trace over subsystem B. Dimensions: d_A × d_B = self.dim.
    pub fn partial_trace_b(&self, dim_a: usize, dim_b: usize) -> DensityMatrix {
        assert_eq!(dim_a * dim_b, self.dim);
        let data = (0..dim_a)
            .flat_map(|ia| (0..dim_a).map(move |ja| (ia, ja)))
            .map(|(ia, ja)| {
                (0..dim_b)
                    .map(|k| self.data[(ia * dim_b + k) * self.dim + (ja * dim_b + k)])
                    .fold(C64::ZERO, |acc, x| acc + x)
            })
            .collect();
        DensityMatrix { dim: dim_a, data }
    }

    /// Partial trace over subsystem A.
    pub fn partial_trace_a(&self, dim_a: usize, dim_b: usize) -> DensityMatrix {
        assert_eq!(dim_a * dim_b, self.dim);
        let data = (0..dim_b)
            .flat_map(|ib| (0..dim_b).map(move |jb| (ib, jb)))
            .map(|(ib, jb)| {
                (0..dim_a)
                    .map(|k| self.data[(k * dim_b + ib) * self.dim + (k * dim_b + jb)])
                    .fold(C64::ZERO, |acc, x| acc + x)
            })
            .collect();
        DensityMatrix { dim: dim_b, data }
    }

    /// Entanglement entropy: S(Tr_B(ρ)).
    pub fn entanglement_entropy(&self, dim_a: usize, dim_b: usize) -> f64 {
        self.partial_trace_b(dim_a, dim_b).von_neumann_entropy()
    }

    // --- Evolution ---

    /// Unitary evolution: ρ' = U ρ U†. U is row-major dim×dim.
    pub fn evolve(&self, u: &[C64]) -> DensityMatrix {
        let n = self.dim;
        assert_eq!(u.len(), n * n);

        // tmp = U · ρ
        let tmp: Vec<C64> = (0..n)
            .flat_map(|i| (0..n).map(move |j| (i, j)))
            .map(|(i, j)| {
                (0..n)
                    .map(|k| u[i * n + k] * self.data[k * n + j])
                    .fold(C64::ZERO, |acc, x| acc + x)
            })
            .collect();
        // result = tmp · U†
        let data: Vec<C64> = (0..n)
            .flat_map(|i| (0..n).map(move |j| (i, j)))
            .map(|(i, j)| {
                (0..n)
                    .map(|k| tmp[i * n + k] * u[j * n + k].conj())
                    .fold(C64::ZERO, |acc, x| acc + x)
            })
            .collect();
        DensityMatrix { dim: n, data }
    }

    /// Measurement probability: ⟨ψ|ρ|ψ⟩ for projector |ψ⟩⟨ψ|.
    pub fn measurement_probability(&self, state: &[C64]) -> f64 {
        assert_eq!(state.len(), self.dim);
        let norm2: f64 = state.iter().map(|c| c.norm_sq()).sum();
        let inv_norm = if norm2 > 1e-30 { 1.0 / norm2 } else { 1.0 };

        let sum = (0..self.dim)
            .flat_map(|i| (0..self.dim).map(move |j| (i, j)))
            .map(|(i, j)| state[i].conj() * self.data[i * self.dim + j] * state[j])
            .fold(C64::ZERO, |acc, x| acc + x);
        (sum.re * inv_norm).clamp(0.0, 1.0)
    }

    // --- Quantum Channels ---

    /// Apply a quantum channel (CPTP map) via Kraus operators:
    ///
    /// ρ' = Σ_k K_k ρ K_k†
    ///
    /// Each Kraus operator K_k is a dim×dim matrix in row-major.
    /// The map preserves trace iff Σ Kk†Kk = I.
    pub fn apply_kraus(&self, kraus_ops: &[Vec<C64>]) -> DensityMatrix {
        let n = self.dim;
        let result = kraus_ops
            .iter()
            .fold(vec![C64::ZERO; n * n], |mut acc, k_op| {
                assert_eq!(k_op.len(), n * n, "Kraus operator dimension mismatch");

                // tmp = K_k · ρ
                let tmp: Vec<C64> = (0..n)
                    .flat_map(|i| (0..n).map(move |j| (i, j)))
                    .map(|(i, j)| {
                        (0..n)
                            .map(|p| k_op[i * n + p] * self.data[p * n + j])
                            .fold(C64::ZERO, |s, x| s + x)
                    })
                    .collect();

                // result += tmp · K_k†
                (0..n)
                    .flat_map(|i| (0..n).map(move |j| (i, j)))
                    .for_each(|(i, j)| {
                        let s = (0..n)
                            .map(|p| tmp[i * n + p] * k_op[j * n + p].conj())
                            .fold(C64::ZERO, |s, x| s + x);
                        acc[i * n + j] += s;
                    });
                acc
            });

        DensityMatrix {
            dim: n,
            data: result,
        }
    }

    // --- Graph → Quantum State ---

    /// Construct a density matrix from a graph Laplacian:
    ///
    /// ρ = e^{−βL} / Tr(e^{−βL})
    ///
    /// This turns a graph into a **quantum state**. The entropy of ρ
    /// measures graph complexity, and purity measures how "tree-like" it is.
    ///
    /// | β | meaning | ρ approaches |
    /// |---|---------|-------------|
    /// | 0 | infinite temperature | I/d (maximally mixed) |
    /// | ∞ | zero temperature | ground state of L |
    /// | ~1 | moderate | structured state |
    pub fn from_graph_laplacian(laplacian: &[f64], dim: usize, beta: f64) -> Self {
        assert_eq!(laplacian.len(), dim * dim);

        // Build nalgebra matrix for eigendecomposition
        let lap_mat = nalgebra::DMatrix::from_fn(dim, dim, |i, j| laplacian[i * dim + j]);

        // Eigendecompose: L = V Λ V^T
        let eig = nalgebra::SymmetricEigen::new(lap_mat);
        let n = eig.eigenvalues.len();

        // Stabilized exponential: subtract min eigenvalue
        let e_min = eig
            .eigenvalues
            .iter()
            .cloned()
            .fold(f64::INFINITY, f64::min);

        // e^{−β(λ_i − λ_min)}
        let exp_diag: Vec<f64> = (0..n)
            .map(|i| (-beta * (eig.eigenvalues[i] - e_min)).exp())
            .collect();
        let trace: f64 = exp_diag.iter().sum();

        // ρ = V · diag(e^{−βλ}/Z) · V^T → C64 storage
        assert!(trace.is_finite() && trace > 1e-30);
        let data: Vec<C64> = (0..dim)
            .flat_map(|i| (0..dim).map(move |j| (i, j)))
            .map(|(i, j)| {
                let sum: f64 = (0..n)
                    .map(|k| {
                        (exp_diag[k] / trace) * eig.eigenvectors[(i, k)] * eig.eigenvectors[(j, k)]
                    })
                    .sum();
                C64::real(sum)
            })
            .collect();

        DensityMatrix { dim, data }
    }

    // --- Conversion helpers ---

    /// Convert to a real nalgebra DMatrix (takes real parts only).
    ///
    /// Valid for Hermitian matrices where off-diagonal imaginary parts
    /// cancel (real-symmetric case, which includes density matrices
    /// from real feature maps and graph Laplacians).
    fn to_nalgebra_real(&self) -> nalgebra::DMatrix<f64> {
        let n = self.dim;
        nalgebra::DMatrix::from_fn(n, n, |i, j| self.data[i * n + j].re)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    //     use crate::obstruction_engine::types::operators::l097::sbe::complex::C64;

    #[test]
    fn test_purity_pure_state() {
        let mut dm = DensityMatrix {
            dim: 2,
            data: vec![C64::ZERO; 4],
        };
        dm.data[0] = C64::ONE;
        assert!((dm.purity() - 1.0).abs() < 1e-10);
    }

    #[test]
    fn test_partial_trace() {
        let dm_a = DensityMatrix::pure(&[C64::ONE, C64::ZERO]);
        let dm_b = DensityMatrix::maximally_mixed(2);
        let combined = DensityMatrix::tensor_product(&dm_a, &dm_b);
        let recovered_a = combined.partial_trace_b(2, 2);
        assert!((recovered_a.purity() - 1.0).abs() < 1e-10);
        assert!((recovered_a.get(0, 0).re - 1.0).abs() < 1e-10);
    }

    #[test]
    fn test_trace_distance_identical_zero() {
        let rho = DensityMatrix::from_diagonal_probs(&[0.25, 0.75]);
        assert!(rho.trace_distance(&rho) < 1e-12);
    }

    #[test]
    fn test_trace_distance_diagonal_total_variation() {
        let rho = DensityMatrix::from_diagonal_probs(&[1.0, 0.0]);
        let sigma = DensityMatrix::from_diagonal_probs(&[0.0, 1.0]);
        assert!((rho.trace_distance(&sigma) - 1.0).abs() < 1e-12);
    }
}

// SBE heuristics removed, using external single topological function instead.
// --- end source: omega_engine_v0.1.0__obstruction_engine__types__density_matrix.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l097__sbe__density_matrix.rs bytes=20509 sha256=ab370560f6fbcfd5a9ef31e6f1d63b178722c80ab2ea6b3d5c2f031361f69caf
//! --- yaml
//! title: density_matrix
//! file_name: density_matrix.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/ascent/algebra/lambdas/l097/sbe/density_matrix.rs
//! lambda: L097
//! status: Coal
//! invariance_level: Tier 8
//! logic_system: Hilbert Space Mechanics / Density Operators
//! substrate: Rust
//! version: 1
//! ---
//!
//! # SBE — Density Matrix
//!
//! Density matrix rho in D(H) for finite-dimensional Hilbert spaces.
//!
//! Represents quantum states as positive semidefinite Hermitian matrices
//! with unit trace. Provides constructors (pure, mixed, thermal, Bloch),
//! physical observables (purity, entropy, coherence), and subsystem
//! operations (tensor product, partial trace, unitary evolution).
//!
//! This module knows nothing about text, proofs, or LLMs.
//! It is pure Hilbert space mechanics.

use super::complex::C64;
use super::eigensolver::{jacobi_eigen_full, jacobi_eigenvalues};

// ============================================================================
// Density Matrix
// ============================================================================

/// Density matrix ρ for an n-dimensional Hilbert space.
///
/// Row-major storage: `data[i * dim + j]` = ρ_{ij}.
#[derive(Clone, Debug)]
pub struct DensityMatrix {
    pub dim: usize,
    pub data: Vec<C64>,
}

impl DensityMatrix {
    // --- Constructors ---

    /// Pure state |ψ⟩⟨ψ| from a state vector (auto-normalized).
    pub fn pure(psi: &[C64]) -> Self {
        let dim = psi.len();
        assert!(dim > 0, "state vector must be non-empty");
        let norm2: f64 = psi.iter().map(|c| c.norm_sq()).sum();
        assert!(
            norm2.is_finite() && norm2 > 1e-30,
            "state vector must be non-zero and finite"
        );
        let inv = 1.0 / norm2; // single division, not two sqrt+scale

        let data = (0..dim)
            .flat_map(|i| (0..dim).map(move |j| (i, j)))
            .map(|(i, j)| (psi[i] * psi[j].conj()) * inv)
            .collect();
        DensityMatrix { dim, data }
    }

    /// Maximally mixed state I/d.
    pub fn maximally_mixed(dim: usize) -> Self {
        assert!(dim > 0);
        let p = 1.0 / dim as f64;
        let data = (0..dim)
            .flat_map(|i| (0..dim).map(move |j| if i == j { C64::real(p) } else { C64::ZERO }))
            .collect();
        DensityMatrix { dim, data }
    }

    /// Diagonal state from a probability distribution (auto-normalized).
    pub fn from_probabilities(probs: &[f64]) -> Self {
        let dim = probs.len();
        assert!(dim > 0);
        let sum: f64 = probs.iter().sum();
        assert!(
            sum.is_finite() && sum > 1e-30,
            "probabilities must sum to > 0 and be finite"
        );

        let data = (0..dim)
            .flat_map(|i| {
                (0..dim).map(move |j| {
                    if i == j {
                        C64::real(probs[i] / sum)
                    } else {
                        C64::ZERO
                    }
                })
            })
            .collect();
        DensityMatrix { dim, data }
    }

    /// Single-qubit state from Bloch vector (rₓ, rᵧ, r_z).
    /// ρ = (I + r·σ) / 2. Requires |r| ≤ 1.
    pub fn from_bloch(r: [f64; 3]) -> Self {
        let norm2 = r[0] * r[0] + r[1] * r[1] + r[2] * r[2];
        assert!(
            norm2 <= 1.0 + 1e-10,
            "|r| must be ≤ 1, got {:.6}",
            norm2.sqrt()
        );

        // ρ = [[(1+rz)/2,   (rx - i·ry)/2],
        //      [(rx + i·ry)/2, (1-rz)/2    ]]
        let data = vec![
            C64::real((1.0 + r[2]) / 2.0),
            C64::new(r[0] / 2.0, -r[1] / 2.0),
            C64::new(r[0] / 2.0, r[1] / 2.0),
            C64::real((1.0 - r[2]) / 2.0),
        ];
        DensityMatrix { dim: 2, data }
    }

    /// Thermal state ρ = exp(-βH) / Z for a diagonal Hamiltonian.
    pub fn thermal(energies: &[f64], beta: f64) -> Self {
        let dim = energies.len();
        assert!(dim > 0);
        let e_min = energies.iter().cloned().fold(f64::INFINITY, f64::min);
        let boltzmann: Vec<f64> = energies
            .iter()
            .map(|e| (-beta * (e - e_min)).exp())
            .collect();
        let z: f64 = boltzmann.iter().sum();

        let data = (0..dim)
            .flat_map(|i| {
                let b_i = boltzmann[i];
                (0..dim).map(move |j| {
                    if i == j {
                        C64::real(b_i / z)
                    } else {
                        C64::ZERO
                    }
                })
            })
            .collect();
        DensityMatrix { dim, data }
    }

    /// Construct from raw data. Enforces Hermiticity and unit trace.
    pub fn from_hermitian(dim: usize, data: Vec<C64>) -> Self {
        Self::from_hermitian_impl(dim, data, false)
    }

    /// Construct from raw data with optional PSD enforcement.
    ///
    /// When `enforce_psd` is true, negative eigenvalues are clamped to zero
    /// and the matrix is reconstructed from its spectral decomposition.
    /// This guarantees a physically valid density matrix.
    pub fn from_hermitian_psd(dim: usize, data: Vec<C64>) -> Self {
        Self::from_hermitian_impl(dim, data, true)
    }

    fn from_hermitian_impl(dim: usize, mut data: Vec<C64>, enforce_psd: bool) -> Self {
        assert_eq!(data.len(), dim * dim);
        // Symmetrize: ρ = (M + M†) / 2
        (0..dim).for_each(|i| {
            ((i + 1)..dim).for_each(|j| {
                let avg = (data[i * dim + j] + data[j * dim + i].conj()).scale(0.5);
                data[i * dim + j] = avg;
                data[j * dim + i] = avg.conj();
            });
            data[i * dim + i].im = 0.0;
        });
        // Normalize trace
        let tr: f64 = (0..dim).map(|i| data[i * dim + i].re).sum();
        assert!(
            tr.is_finite() && tr > 1e-30,
            "trace must be positive and finite"
        );
        data.iter_mut().for_each(|x| *x = x.scale(1.0 / tr));

        if enforce_psd {
            // Eigendecompose, clamp negative eigenvalues, reconstruct
            let mut dm = DensityMatrix { dim, data };
            let (eigs, vecs) = dm.eigendecomposition();
            let mut reconstructed = vec![C64::ZERO; dim * dim];
            (0..dim)
                .filter(|&col| eigs[col].max(0.0) >= 1e-15)
                .for_each(|col| {
                    let lam = eigs[col].max(0.0);
                    (0..dim)
                        .flat_map(|i| (0..dim).map(move |j| (i, j)))
                        .for_each(|(i, j)| {
                            // ρ += λ_k |v_k⟩⟨v_k|
                            reconstructed[i * dim + j] +=
                                (vecs[i * dim + col] * vecs[j * dim + col].conj()).scale(lam);
                        });
                });
            // Re-normalize trace after clamping
            let new_tr: f64 = (0..dim).map(|i| reconstructed[i * dim + i].re).sum();
            if new_tr > 1e-30 {
                reconstructed
                    .iter_mut()
                    .for_each(|x| *x = x.scale(1.0 / new_tr));
            }
            dm.data = reconstructed;
            dm
        } else {
            DensityMatrix { dim, data }
        }
    }

    // --- Access ---

    pub fn get(&self, i: usize, j: usize) -> C64 {
        debug_assert!(
            i < self.dim && j < self.dim,
            "DensityMatrix::get OOB: ({},{}) for dim {}",
            i,
            j,
            self.dim
        );
        self.data[i * self.dim + j]
    }

    // --- Physical Observables ---

    /// Trace: Σᵢ ρ_{ii}. Should be 1.0 for valid states.
    pub fn trace(&self) -> f64 {
        (0..self.dim).map(|i| self.data[i * self.dim + i].re).sum()
    }

    /// Purity: Tr(ρ²) ∈ [1/d, 1].
    pub fn purity(&self) -> f64 {
        // Tr(ρ²) = Σ_{ij} |ρ_{ij}|²
        self.data.iter().map(|c| c.norm_sq()).sum()
    }

    /// Von Neumann entropy S(ρ) = -Σᵢ λᵢ ln λᵢ in **nats**.
    pub fn von_neumann_entropy(&self) -> f64 {
        let eigenvalues = self.eigenvalues();
        eigenvalues
            .iter()
            .map(|&lam| lam.max(0.0))
            .filter(|&lam| lam > 1e-15)
            .map(|lam| -lam * lam.ln())
            .sum()
    }

    /// Von Neumann entropy in bits.
    pub fn entropy_bits(&self) -> f64 {
        self.von_neumann_entropy() / std::f64::consts::LN_2
    }

    /// l₁-norm of coherence: Σ_{i≠j} |ρ_{ij}|.
    ///
    /// Uses identity: C = (Σ_{i,j} |ρ_{ij}|) - Tr(ρ).
    /// For valid density matrices with real non-negative diagonal, Tr(ρ) = 1.
    pub fn l1_coherence(&self) -> f64 {
        let total: f64 = self.data.iter().map(|c| c.norm()).sum();
        let diag: f64 = (0..self.dim)
            .map(|i| self.data[i * self.dim + i].norm())
            .sum();
        (total - diag).max(0.0)
    }

    /// Expectation value Tr(ρ · O).
    pub fn expectation(&self, observable: &DensityMatrix) -> C64 {
        assert_eq!(self.dim, observable.dim);
        let n = self.dim;
        (0..n)
            .flat_map(|i| (0..n).map(move |k| (i, k)))
            .map(|(i, k)| self.data[i * n + k] * observable.data[k * n + i])
            .fold(C64::ZERO, |acc, x| acc + x)
    }

    /// Bloch vector for a single qubit (dim=2).
    pub fn bloch_vector(&self) -> Option<[f64; 3]> {
        if self.dim != 2 {
            return None;
        }
        Some([
            2.0 * self.data[2].re,             // rₓ = 2·Re(ρ₁₀)
            2.0 * self.data[2].im,             // rᵧ = 2·Im(ρ₁₀)
            self.data[0].re - self.data[3].re, // r_z = ρ₀₀ - ρ₁₁
        ])
    }

    /// Eigenvalues of ρ (real, sorted descending).
    pub fn eigenvalues(&self) -> Vec<f64> {
        let mut work = self.data.clone();
        jacobi_eigenvalues(&mut work, self.dim)
    }

    /// Full eigendecomposition: (eigenvalues, eigenvectors) sorted by descending eigenvalue.
    ///
    /// Eigenvectors are returned as columns: `eigvecs[col * dim + row]` is the
    /// row-th component of the col-th eigenvector.
    pub fn eigendecomposition(&self) -> (Vec<f64>, Vec<C64>) {
        let mut work = self.data.clone();
        jacobi_eigen_full(&mut work, self.dim)
    }

    /// Largest eigenvalue via Lanczos (O(n²) instead of O(n³)).
    ///
    /// For quick purity/rank checks without full decomposition.
    pub fn largest_eigenvalue_fast(&self) -> f64 {
        let real_mat = self.to_nalgebra_real();
        super::lanczos::largest_eigenvalue(&real_mat)
    }

    /// Smallest eigenvalue via Lanczos.
    ///
    /// For rank detection: λ_min ≈ 0 → rank-deficient.
    pub fn smallest_eigenvalue_fast(&self) -> f64 {
        let real_mat = self.to_nalgebra_real();
        super::lanczos::smallest_eigenvalue(&real_mat)
    }

    /// Fast entropy approximation using top-k eigenvalues via Lanczos.
    pub fn entropy_fast(&self, k: usize) -> f64 {
        let real_mat = self.to_nalgebra_real();
        super::lanczos::entropy_approx(&real_mat, k)
    }

    /// Validity check: Hermitian, Tr ≈ 1, eigenvalues ≥ 0.
    pub fn is_valid(&self) -> bool {
        if (self.trace() - 1.0).abs() > 1e-10 {
            return false;
        }
        let hermitian_ok = (0..self.dim)
            .flat_map(|i| ((i + 1)..self.dim).map(move |j| (i, j)))
            .all(|(i, j)| {
                let diff = self.data[i * self.dim + j] - self.data[j * self.dim + i].conj();
                diff.norm() <= 1e-10
            });
        hermitian_ok && self.eigenvalues().iter().all(|&e| e > -1e-10)
    }

    // --- Subsystem Operations ---

    /// Tensor product ρ_A ⊗ ρ_B.
    pub fn tensor_product(&self, other: &DensityMatrix) -> DensityMatrix {
        let da = self.dim;
        let db = other.dim;
        let dim = da * db;
        let data = (0..da)
            .flat_map(|ia| (0..da).map(move |ja| (ia, ja)))
            .flat_map(|(ia, ja)| {
                (0..db).flat_map(move |ib| (0..db).map(move |jb| (ia, ja, ib, jb)))
            })
            .fold(vec![C64::ZERO; dim * dim], |mut acc, (ia, ja, ib, jb)| {
                acc[(ia * db + ib) * dim + (ja * db + jb)] =
                    self.data[ia * da + ja] * other.data[ib * db + jb];
                acc
            });
        DensityMatrix { dim, data }
    }

    /// Partial trace over subsystem B. Dimensions: d_A × d_B = self.dim.
    pub fn partial_trace_b(&self, dim_a: usize, dim_b: usize) -> DensityMatrix {
        assert_eq!(dim_a * dim_b, self.dim);
        let data = (0..dim_a)
            .flat_map(|ia| (0..dim_a).map(move |ja| (ia, ja)))
            .map(|(ia, ja)| {
                (0..dim_b)
                    .map(|k| self.data[(ia * dim_b + k) * self.dim + (ja * dim_b + k)])
                    .fold(C64::ZERO, |acc, x| acc + x)
            })
            .collect();
        DensityMatrix { dim: dim_a, data }
    }

    /// Partial trace over subsystem A.
    pub fn partial_trace_a(&self, dim_a: usize, dim_b: usize) -> DensityMatrix {
        assert_eq!(dim_a * dim_b, self.dim);
        let data = (0..dim_b)
            .flat_map(|ib| (0..dim_b).map(move |jb| (ib, jb)))
            .map(|(ib, jb)| {
                (0..dim_a)
                    .map(|k| self.data[(k * dim_b + ib) * self.dim + (k * dim_b + jb)])
                    .fold(C64::ZERO, |acc, x| acc + x)
            })
            .collect();
        DensityMatrix { dim: dim_b, data }
    }

    /// Entanglement entropy: S(Tr_B(ρ)).
    pub fn entanglement_entropy(&self, dim_a: usize, dim_b: usize) -> f64 {
        self.partial_trace_b(dim_a, dim_b).von_neumann_entropy()
    }

    // --- Evolution ---

    /// Unitary evolution: ρ' = U ρ U†. U is row-major dim×dim.
    pub fn evolve(&self, u: &[C64]) -> DensityMatrix {
        let n = self.dim;
        assert_eq!(u.len(), n * n);

        // tmp = U · ρ
        let tmp: Vec<C64> = (0..n)
            .flat_map(|i| (0..n).map(move |j| (i, j)))
            .map(|(i, j)| {
                (0..n)
                    .map(|k| u[i * n + k] * self.data[k * n + j])
                    .fold(C64::ZERO, |acc, x| acc + x)
            })
            .collect();
        // result = tmp · U†
        let data: Vec<C64> = (0..n)
            .flat_map(|i| (0..n).map(move |j| (i, j)))
            .map(|(i, j)| {
                (0..n)
                    .map(|k| tmp[i * n + k] * u[j * n + k].conj())
                    .fold(C64::ZERO, |acc, x| acc + x)
            })
            .collect();
        DensityMatrix { dim: n, data }
    }

    /// Measurement probability: ⟨ψ|ρ|ψ⟩ for projector |ψ⟩⟨ψ|.
    pub fn measurement_probability(&self, state: &[C64]) -> f64 {
        assert_eq!(state.len(), self.dim);
        let norm2: f64 = state.iter().map(|c| c.norm_sq()).sum();
        let inv_norm = if norm2 > 1e-30 { 1.0 / norm2 } else { 1.0 };

        let sum = (0..self.dim)
            .flat_map(|i| (0..self.dim).map(move |j| (i, j)))
            .map(|(i, j)| state[i].conj() * self.data[i * self.dim + j] * state[j])
            .fold(C64::ZERO, |acc, x| acc + x);
        (sum.re * inv_norm).clamp(0.0, 1.0)
    }

    // --- Quantum Channels ---

    /// Apply a quantum channel (CPTP map) via Kraus operators:
    ///
    /// ρ' = Σ_k K_k ρ K_k†
    ///
    /// Each Kraus operator K_k is a dim×dim matrix in row-major.
    /// The map preserves trace iff Σ Kk†Kk = I.
    pub fn apply_kraus(&self, kraus_ops: &[Vec<C64>]) -> DensityMatrix {
        let n = self.dim;
        let result = kraus_ops
            .iter()
            .fold(vec![C64::ZERO; n * n], |mut acc, k_op| {
                assert_eq!(k_op.len(), n * n, "Kraus operator dimension mismatch");

                // tmp = K_k · ρ
                let tmp: Vec<C64> = (0..n)
                    .flat_map(|i| (0..n).map(move |j| (i, j)))
                    .map(|(i, j)| {
                        (0..n)
                            .map(|p| k_op[i * n + p] * self.data[p * n + j])
                            .fold(C64::ZERO, |s, x| s + x)
                    })
                    .collect();

                // result += tmp · K_k†
                (0..n)
                    .flat_map(|i| (0..n).map(move |j| (i, j)))
                    .for_each(|(i, j)| {
                        let s = (0..n)
                            .map(|p| tmp[i * n + p] * k_op[j * n + p].conj())
                            .fold(C64::ZERO, |s, x| s + x);
                        acc[i * n + j] += s;
                    });
                acc
            });

        DensityMatrix {
            dim: n,
            data: result,
        }
    }

    // --- Graph → Quantum State ---

    /// Construct a density matrix from a graph Laplacian:
    ///
    /// ρ = e^{−βL} / Tr(e^{−βL})
    ///
    /// This turns a graph into a **quantum state**. The entropy of ρ
    /// measures graph complexity, and purity measures how "tree-like" it is.
    ///
    /// | β | meaning | ρ approaches |
    /// |---|---------|-------------|
    /// | 0 | infinite temperature | I/d (maximally mixed) |
    /// | ∞ | zero temperature | ground state of L |
    /// | ~1 | moderate | structured state |
    pub fn from_graph_laplacian(laplacian: &[f64], dim: usize, beta: f64) -> Self {
        assert_eq!(laplacian.len(), dim * dim);

        // Build nalgebra matrix for eigendecomposition
        let lap_mat = nalgebra::DMatrix::from_fn(dim, dim, |i, j| laplacian[i * dim + j]);

        // Eigendecompose: L = V Λ V^T
        let eig = nalgebra::SymmetricEigen::new(lap_mat);
        let n = eig.eigenvalues.len();

        // Stabilized exponential: subtract min eigenvalue
        let e_min = eig
            .eigenvalues
            .iter()
            .cloned()
            .fold(f64::INFINITY, f64::min);

        // e^{−β(λ_i − λ_min)}
        let exp_diag: Vec<f64> = (0..n)
            .map(|i| (-beta * (eig.eigenvalues[i] - e_min)).exp())
            .collect();
        let trace: f64 = exp_diag.iter().sum();

        // ρ = V · diag(e^{−βλ}/Z) · V^T → C64 storage
        assert!(trace.is_finite() && trace > 1e-30);
        let data: Vec<C64> = (0..dim)
            .flat_map(|i| (0..dim).map(move |j| (i, j)))
            .map(|(i, j)| {
                let sum: f64 = (0..n)
                    .map(|k| {
                        (exp_diag[k] / trace) * eig.eigenvectors[(i, k)] * eig.eigenvectors[(j, k)]
                    })
                    .sum();
                C64::real(sum)
            })
            .collect();

        DensityMatrix { dim, data }
    }

    // --- Conversion helpers ---

    /// Convert to a real nalgebra DMatrix (takes real parts only).
    ///
    /// Valid for Hermitian matrices where off-diagonal imaginary parts
    /// cancel (real-symmetric case, which includes density matrices
    /// from real feature maps and graph Laplacians).
    fn to_nalgebra_real(&self) -> nalgebra::DMatrix<f64> {
        let n = self.dim;
        nalgebra::DMatrix::from_fn(n, n, |i, j| self.data[i * n + j].re)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ascent::lambdas::l097::sbe::complex::C64;

    #[test]
    fn test_purity_pure_state() {
        let mut dm = DensityMatrix {
            dim: 2,
            data: vec![C64::ZERO; 4],
        };
        dm.data[0] = C64::ONE;
        assert!((dm.purity() - 1.0).abs() < 1e-10);
    }

    #[test]
    fn test_partial_trace() {
        let dm_a = DensityMatrix::pure(&[C64::ONE, C64::ZERO]);
        let dm_b = DensityMatrix::maximally_mixed(2);
        let combined = DensityMatrix::tensor_product(&dm_a, &dm_b);
        let recovered_a = combined.partial_trace_b(2, 2);
        assert!((recovered_a.purity() - 1.0).abs() < 1e-10);
        assert!((recovered_a.get(0, 0).re - 1.0).abs() < 1e-10);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l097__sbe__density_matrix.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__density_matrix.rs bytes=14964 sha256=bcea1f1c9fe0c34b7e9e140dbb0e9ef75f789711d2f3f87fe127e567fdedb863

use super::complex::C64;
use super::eigensolver::{jacobi_eigen_full, jacobi_eigenvalues};

#[derive(Clone, Debug)]
pub struct DensityMatrix {
    pub dim: usize,
    pub data: Vec<C64>,
}

impl DensityMatrix {

    pub fn pure(psi: &[C64]) -> Self {
        let dim = psi.len();
        assert!(dim > 0, "state vector must be non-empty");
        let norm2: f64 = psi.iter().map(|c| c.norm_sq()).sum();
        assert!(
            norm2.is_finite() && norm2 > 1e-30,
            "state vector must be non-zero and finite"
        );
        let inv = 1.0 / norm2; // single division, not two sqrt+scale

        let data = (0..dim)
            .flat_map(|i| (0..dim).map(move |j| (i, j)))
            .map(|(i, j)| (psi[i] * psi[j].conj()) * inv)
            .collect();
        DensityMatrix { dim, data }
    }

    pub fn maximally_mixed(dim: usize) -> Self {
        assert!(dim > 0);
        let p = 1.0 / dim as f64;
        let data = (0..dim)
            .flat_map(|i| (0..dim).map(move |j| if i == j { C64::real(p) } else { C64::ZERO }))
            .collect();
        DensityMatrix { dim, data }
    }

    pub fn from_probabilities(probs: &[f64]) -> Self {
        let dim = probs.len();
        assert!(dim > 0);
        let sum: f64 = probs.iter().sum();
        assert!(
            sum.is_finite() && sum > 1e-30,
            "probabilities must sum to > 0 and be finite"
        );

        let data = (0..dim)
            .flat_map(|i| {
                (0..dim).map(move |j| {
                    if i == j {
                        C64::real(probs[i] / sum)
                    } else {
                        C64::ZERO
                    }
                })
            })
            .collect();
        DensityMatrix { dim, data }
    }

    pub fn from_bloch(r: [f64; 3]) -> Self {
        let norm2 = r[0] * r[0] + r[1] * r[1] + r[2] * r[2];
        assert!(
            norm2 <= 1.0 + 1e-10,
            "|r| must be ≤ 1, got {:.6}",
            norm2.sqrt()
        );

        let data = vec![
            C64::real((1.0 + r[2]) / 2.0),
            C64::new(r[0] / 2.0, -r[1] / 2.0),
            C64::new(r[0] / 2.0, r[1] / 2.0),
            C64::real((1.0 - r[2]) / 2.0),
        ];
        DensityMatrix { dim: 2, data }
    }

    pub fn thermal(energies: &[f64], beta: f64) -> Self {
        let dim = energies.len();
        assert!(dim > 0);
        let e_min = energies.iter().cloned().fold(f64::INFINITY, f64::min);
        let boltzmann: Vec<f64> = energies
            .iter()
            .map(|e| (-beta * (e - e_min)).exp())
            .collect();
        let z: f64 = boltzmann.iter().sum();

        let data = (0..dim)
            .flat_map(|i| {
                let b_i = boltzmann[i];
                (0..dim).map(move |j| {
                    if i == j {
                        C64::real(b_i / z)
                    } else {
                        C64::ZERO
                    }
                })
            })
            .collect();
        DensityMatrix { dim, data }
    }

    pub fn from_hermitian(dim: usize, data: Vec<C64>) -> Self {
        Self::from_hermitian_impl(dim, data, false)
    }

    pub fn from_hermitian_psd(dim: usize, data: Vec<C64>) -> Self {
        Self::from_hermitian_impl(dim, data, true)
    }

    fn from_hermitian_impl(dim: usize, mut data: Vec<C64>, enforce_psd: bool) -> Self {
        assert_eq!(data.len(), dim * dim);
        (0..dim).for_each(|i| {
            ((i + 1)..dim).for_each(|j| {
                let avg = (data[i * dim + j] + data[j * dim + i].conj()).scale(0.5);
                data[i * dim + j] = avg;
                data[j * dim + i] = avg.conj();
            });
            data[i * dim + i].im = 0.0;
        });
        let tr: f64 = (0..dim).map(|i| data[i * dim + i].re).sum();
        assert!(
            tr.is_finite() && tr > 1e-30,
            "trace must be positive and finite"
        );
        data.iter_mut().for_each(|x| *x = x.scale(1.0 / tr));

        if enforce_psd {
            let mut dm = DensityMatrix { dim, data };
            let (eigs, vecs) = dm.eigendecomposition();
            let mut reconstructed = vec![C64::ZERO; dim * dim];
            (0..dim)
                .filter(|&col| eigs[col].max(0.0) >= 1e-15)
                .for_each(|col| {
                    let lam = eigs[col].max(0.0);
                    (0..dim)
                        .flat_map(|i| (0..dim).map(move |j| (i, j)))
                        .for_each(|(i, j)| {
                            reconstructed[i * dim + j] +=
                                (vecs[i * dim + col] * vecs[j * dim + col].conj()).scale(lam);
                        });
                });
            let new_tr: f64 = (0..dim).map(|i| reconstructed[i * dim + i].re).sum();
            if new_tr > 1e-30 {
                reconstructed
                    .iter_mut()
                    .for_each(|x| *x = x.scale(1.0 / new_tr));
            }
            dm.data = reconstructed;
            dm
        } else {
            DensityMatrix { dim, data }
        }
    }

    pub fn get(&self, i: usize, j: usize) -> C64 {
        debug_assert!(
            i < self.dim && j < self.dim,
            "DensityMatrix::get OOB: ({},{}) for dim {}",
            i,
            j,
            self.dim
        );
        self.data[i * self.dim + j]
    }

    pub fn trace(&self) -> f64 {
        (0..self.dim).map(|i| self.data[i * self.dim + i].re).sum()
    }

    pub fn purity(&self) -> f64 {
        self.data.iter().map(|c| c.norm_sq()).sum()
    }

    pub fn von_neumann_entropy(&self) -> f64 {
        let eigenvalues = self.eigenvalues();
        eigenvalues
            .iter()
            .map(|&lam| lam.max(0.0))
            .filter(|&lam| lam > 1e-15)
            .map(|lam| -lam * lam.ln())
            .sum()
    }

    pub fn entropy_bits(&self) -> f64 {
        self.von_neumann_entropy() / std::f64::consts::LN_2
    }

    pub fn l1_coherence(&self) -> f64 {
        let total: f64 = self.data.iter().map(|c| c.norm()).sum();
        let diag: f64 = (0..self.dim)
            .map(|i| self.data[i * self.dim + i].norm())
            .sum();
        (total - diag).max(0.0)
    }

    pub fn expectation(&self, observable: &DensityMatrix) -> C64 {
        assert_eq!(self.dim, observable.dim);
        let n = self.dim;
        (0..n)
            .flat_map(|i| (0..n).map(move |k| (i, k)))
            .map(|(i, k)| self.data[i * n + k] * observable.data[k * n + i])
            .fold(C64::ZERO, |acc, x| acc + x)
    }

    pub fn bloch_vector(&self) -> Option<[f64; 3]> {
        if self.dim != 2 {
            return None;
        }
        Some([
            2.0 * self.data[2].re,             // rₓ = 2·Re(ρ₁₀)
            2.0 * self.data[2].im,             // rᵧ = 2·Im(ρ₁₀)
            self.data[0].re - self.data[3].re, // r_z = ρ₀₀ - ρ₁₁
        ])
    }

    pub fn eigenvalues(&self) -> Vec<f64> {
        let mut work = self.data.clone();
        jacobi_eigenvalues(&mut work, self.dim)
    }

    pub fn eigendecomposition(&self) -> (Vec<f64>, Vec<C64>) {
        let mut work = self.data.clone();
        jacobi_eigen_full(&mut work, self.dim)
    }

    pub fn largest_eigenvalue_fast(&self) -> f64 {
        let real_mat = self.to_nalgebra_real();
        super::lanczos::largest_eigenvalue(&real_mat)
    }

    pub fn smallest_eigenvalue_fast(&self) -> f64 {
        let real_mat = self.to_nalgebra_real();
        super::lanczos::smallest_eigenvalue(&real_mat)
    }

    pub fn entropy_fast(&self, k: usize) -> f64 {
        let real_mat = self.to_nalgebra_real();
        super::lanczos::entropy_approx(&real_mat, k)
    }

    pub fn is_valid(&self) -> bool {
        if (self.trace() - 1.0).abs() > 1e-10 {
            return false;
        }
        let hermitian_ok = (0..self.dim)
            .flat_map(|i| ((i + 1)..self.dim).map(move |j| (i, j)))
            .all(|(i, j)| {
                let diff = self.data[i * self.dim + j] - self.data[j * self.dim + i].conj();
                diff.norm() <= 1e-10
            });
        hermitian_ok && self.eigenvalues().iter().all(|&e| e > -1e-10)
    }

    pub fn tensor_product(&self, other: &DensityMatrix) -> DensityMatrix {
        let da = self.dim;
        let db = other.dim;
        let dim = da * db;
        let data = (0..da)
            .flat_map(|ia| (0..da).map(move |ja| (ia, ja)))
            .flat_map(|(ia, ja)| {
                (0..db).flat_map(move |ib| (0..db).map(move |jb| (ia, ja, ib, jb)))
            })
            .fold(vec![C64::ZERO; dim * dim], |mut acc, (ia, ja, ib, jb)| {
                acc[(ia * db + ib) * dim + (ja * db + jb)] =
                    self.data[ia * da + ja] * other.data[ib * db + jb];
                acc
            });
        DensityMatrix { dim, data }
    }

    pub fn partial_trace_b(&self, dim_a: usize, dim_b: usize) -> DensityMatrix {
        assert_eq!(dim_a * dim_b, self.dim);
        let data = (0..dim_a)
            .flat_map(|ia| (0..dim_a).map(move |ja| (ia, ja)))
            .map(|(ia, ja)| {
                (0..dim_b)
                    .map(|k| self.data[(ia * dim_b + k) * self.dim + (ja * dim_b + k)])
                    .fold(C64::ZERO, |acc, x| acc + x)
            })
            .collect();
        DensityMatrix { dim: dim_a, data }
    }

    pub fn partial_trace_a(&self, dim_a: usize, dim_b: usize) -> DensityMatrix {
        assert_eq!(dim_a * dim_b, self.dim);
        let data = (0..dim_b)
            .flat_map(|ib| (0..dim_b).map(move |jb| (ib, jb)))
            .map(|(ib, jb)| {
                (0..dim_a)
                    .map(|k| self.data[(k * dim_b + ib) * self.dim + (k * dim_b + jb)])
                    .fold(C64::ZERO, |acc, x| acc + x)
            })
            .collect();
        DensityMatrix { dim: dim_b, data }
    }

    pub fn entanglement_entropy(&self, dim_a: usize, dim_b: usize) -> f64 {
        self.partial_trace_b(dim_a, dim_b).von_neumann_entropy()
    }

    pub fn evolve(&self, u: &[C64]) -> DensityMatrix {
        let n = self.dim;
        assert_eq!(u.len(), n * n);

        let tmp: Vec<C64> = (0..n)
            .flat_map(|i| (0..n).map(move |j| (i, j)))
            .map(|(i, j)| {
                (0..n)
                    .map(|k| u[i * n + k] * self.data[k * n + j])
                    .fold(C64::ZERO, |acc, x| acc + x)
            })
            .collect();
        let data: Vec<C64> = (0..n)
            .flat_map(|i| (0..n).map(move |j| (i, j)))
            .map(|(i, j)| {
                (0..n)
                    .map(|k| tmp[i * n + k] * u[j * n + k].conj())
                    .fold(C64::ZERO, |acc, x| acc + x)
            })
            .collect();
        DensityMatrix { dim: n, data }
    }

    pub fn measurement_probability(&self, state: &[C64]) -> f64 {
        assert_eq!(state.len(), self.dim);
        let norm2: f64 = state.iter().map(|c| c.norm_sq()).sum();
        let inv_norm = if norm2 > 1e-30 { 1.0 / norm2 } else { 1.0 };

        let sum = (0..self.dim)
            .flat_map(|i| (0..self.dim).map(move |j| (i, j)))
            .map(|(i, j)| state[i].conj() * self.data[i * self.dim + j] * state[j])
            .fold(C64::ZERO, |acc, x| acc + x);
        (sum.re * inv_norm).clamp(0.0, 1.0)
    }

    pub fn apply_kraus(&self, kraus_ops: &[Vec<C64>]) -> DensityMatrix {
        let n = self.dim;
        let result = kraus_ops
            .iter()
            .fold(vec![C64::ZERO; n * n], |mut acc, k_op| {
                assert_eq!(k_op.len(), n * n, "Kraus operator dimension mismatch");

                let tmp: Vec<C64> = (0..n)
                    .flat_map(|i| (0..n).map(move |j| (i, j)))
                    .map(|(i, j)| {
                        (0..n)
                            .map(|p| k_op[i * n + p] * self.data[p * n + j])
                            .fold(C64::ZERO, |s, x| s + x)
                    })
                    .collect();

                (0..n)
                    .flat_map(|i| (0..n).map(move |j| (i, j)))
                    .for_each(|(i, j)| {
                        let s = (0..n)
                            .map(|p| tmp[i * n + p] * k_op[j * n + p].conj())
                            .fold(C64::ZERO, |s, x| s + x);
                        acc[i * n + j] += s;
                    });
                acc
            });

        DensityMatrix {
            dim: n,
            data: result,
        }
    }

    pub fn from_graph_laplacian(laplacian: &[f64], dim: usize, beta: f64) -> Self {
        assert_eq!(laplacian.len(), dim * dim);

        let lap_mat = nalgebra::DMatrix::from_fn(dim, dim, |i, j| laplacian[i * dim + j]);

        let eig = nalgebra::SymmetricEigen::new(lap_mat);
        let n = eig.eigenvalues.len();

        let e_min = eig
            .eigenvalues
            .iter()
            .cloned()
            .fold(f64::INFINITY, f64::min);

        let exp_diag: Vec<f64> = (0..n)
            .map(|i| (-beta * (eig.eigenvalues[i] - e_min)).exp())
            .collect();
        let trace: f64 = exp_diag.iter().sum();

        assert!(trace.is_finite() && trace > 1e-30);
        let data: Vec<C64> = (0..dim)
            .flat_map(|i| (0..dim).map(move |j| (i, j)))
            .map(|(i, j)| {
                let sum: f64 = (0..n)
                    .map(|k| {
                        (exp_diag[k] / trace) * eig.eigenvectors[(i, k)] * eig.eigenvectors[(j, k)]
                    })
                    .sum();
                C64::real(sum)
            })
            .collect();

        DensityMatrix { dim, data }
    }

    fn to_nalgebra_real(&self) -> nalgebra::DMatrix<f64> {
        let n = self.dim;
        nalgebra::DMatrix::from_fn(n, n, |i, j| self.data[i * n + j].re)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ascent::lambdas::l097::sbe::complex::C64;

    #[test]
    fn test_purity_pure_state() {
        let mut dm = DensityMatrix {
            dim: 2,
            data: vec![C64::ZERO; 4],
        };
        dm.data[0] = C64::ONE;
        assert!((dm.purity() - 1.0).abs() < 1e-10);
    }

    #[test]
    fn test_partial_trace() {
        let dm_a = DensityMatrix::pure(&[C64::ONE, C64::ZERO]);
        let dm_b = DensityMatrix::maximally_mixed(2);
        let combined = DensityMatrix::tensor_product(&dm_a, &dm_b);
        let recovered_a = combined.partial_trace_b(2, 2);
        assert!((recovered_a.purity() - 1.0).abs() < 1e-10);
        assert!((recovered_a.get(0, 0).re - 1.0).abs() < 1e-10);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__density_matrix.rs
