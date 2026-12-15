use crate::obstruction_engine::constants::numeric_constants::EPSILON_QUANTUM_EIGEN;
use crate::obstruction_engine::types::quip::quantum_types::DensityMatrix;
use nalgebra::{DMatrix, DVector, SymmetricEigen};
use std::fmt;

pub struct QuantumDensityEngine;

impl QuantumDensityEngine {
    // ─── Construction ────────────────────────────────────────────────────────

    /// Build a density matrix from an ensemble of real state vectors.
    /// Each vector is L2-normalised before the outer product, then averaged.
    /// Input vectors of near-zero norm are silently skipped.
    pub fn from_states(states: &[Vec<f64>]) -> Option<DensityMatrix> {
        if states.is_empty() {
            return None;
        }
        let dim = states[0].len();
        if states.iter().any(|s| s.len() != dim) {
            return None;
        }

        let mut valid_count = 0.0;
        let rho_sum = states
            .iter()
            .filter_map(|vec_data| {
                let v = DVector::from_vec(vec_data.clone());
                let norm_sq = v.dot(&v);
                if norm_sq >= EPSILON_QUANTUM_EIGEN {
                    valid_count += 1.0;
                    let n = v / norm_sq.sqrt();
                    Some(&n * n.transpose())
                } else {
                    None
                }
            })
            .fold(DMatrix::zeros(dim, dim), |acc, m| acc + m);

        if valid_count < 1.0 {
            return None;
        }
        let rho = rho_sum / valid_count;

        let mut dm = DensityMatrix { rho };
        Self::normalize(&mut dm);
        Some(dm)
    }

    /// Maximally mixed state: ρ = I / dim
    pub fn maximally_mixed(dim: usize) -> DensityMatrix {
        let rho = DMatrix::identity(dim, dim) / dim as f64;
        DensityMatrix { rho }
    }

    /// Build a density matrix from weighted state vectors: ρ = Σ wᵢ |ψᵢ⟩⟨ψᵢ|.
    /// Weights must sum to 1 (±tolerance). Vectors are L2-normalised.
    pub fn from_weighted_states(states: &[(Vec<f64>, f64)]) -> Option<DensityMatrix> {
        if states.is_empty() {
            return None;
        }
        let dim = states[0].0.len();
        if states.iter().any(|(s, _)| s.len() != dim) {
            return None;
        }
        let weight_sum: f64 = states.iter().map(|(_, w)| w).sum();
        if (weight_sum - 1.0).abs() > 1e-6 {
            return None;
        }
        let mut rho = DMatrix::zeros(dim, dim);
        for (vec_data, weight) in states {
            if *weight < EPSILON_QUANTUM_EIGEN {
                continue;
            }
            let v = DVector::from_vec(vec_data.clone());
            let norm_sq = v.dot(&v);
            if norm_sq < EPSILON_QUANTUM_EIGEN {
                continue;
            }
            let n = v / norm_sq.sqrt();
            rho += *weight * (&n * n.transpose());
        }
        let mut dm = DensityMatrix { rho };
        Self::normalize(&mut dm);
        Some(dm)
    }

    // ─── Transformations ─────────────────────────────────────────────────────

    /// Unitary evolution: ρ → U ρ Uᵀ (enforces symmetry and PSD-trace=1).
    pub fn apply_unitary(dm: &mut DensityMatrix, u: &DMatrix<f64>) {
        if u.nrows() == dm.rho.nrows() && u.ncols() == dm.rho.ncols() {
            let evolved = u.clone() * &dm.rho * u.transpose();
            dm.rho = evolved;
            Self::normalize(dm);
        }
    }

    /// Project onto PSD cone and rescale so Tr(ρ) = 1. Enforces symmetry implicitly.
    pub fn normalize(dm: &mut DensityMatrix) {
        let sym = (dm.rho.clone() + dm.rho.transpose()) * 0.5;
        dm.rho = Self::project_psd(sym);
    }

    // ─── Scalar Metrics ───────────────────────────────────────────────────────

    /// Purity: Tr(ρ²).  Range [1/dim, 1].  1 = pure state.
    pub fn purity(dm: &DensityMatrix) -> f64 {
        let p = (&dm.rho * &dm.rho).trace();
        if p.is_finite() {
            p.clamp(0.0, 1.0)
        } else {
            1.0
        }
    }

    /// Von Neumann entropy: S(ρ) = −Tr(ρ ln ρ).  0 = pure.
    pub fn von_neumann_entropy(dm: &DensityMatrix) -> f64 {
        let eig = SymmetricEigen::new(dm.rho.clone());
        eig.eigenvalues
            .iter()
            .filter(|&&lam| lam > EPSILON_QUANTUM_EIGEN)
            .map(|&lam| -lam * lam.ln())
            .sum::<f64>()
            .max(0.0)
    }

    /// ℓ¹-coherence: Σ_{i≠j} |ρ_{ij}|.
    /// Measures off-diagonal "quantumness" (0 = fully classical).
    pub fn l1_coherence(dm: &DensityMatrix) -> f64 {
        let n = dm.rho.nrows();
        (0..n)
            .flat_map(|i| (0..n).filter(move |&j| j != i).map(move |j| (i, j)))
            .map(|(i, j)| dm.rho[(i, j)].abs())
            .sum()
    }

    // ─── Fidelity ─────────────────────────────────────────────────────────────

    /// Fidelity to a pure state: F = ⟨ψ|ρ|ψ⟩ ∈ [0,1].
    pub fn fidelity_to_pure(dm: &DensityMatrix, pure_state: &[f64]) -> f64 {
        let n = dm.rho.nrows();
        if pure_state.len() != n {
            return 0.0;
        }
        let psi = DVector::from_row_slice(pure_state);
        let norm_sq = psi.dot(&psi);
        if norm_sq < EPSILON_QUANTUM_EIGEN {
            return 0.0;
        }
        let psi_n = psi / norm_sq.sqrt();
        psi_n.dot(&(&dm.rho * &psi_n)).clamp(0.0, 1.0)
    }

    /// Quantum fidelity: F(ρ,σ) = ||√ρ σ √ρ||₁² ∈ [0,1].
    pub fn fidelity(dm: &DensityMatrix, other: &DensityMatrix) -> f64 {
        if dm.rho.nrows() != other.rho.nrows() {
            return 0.0;
        }
        let sqrt_rho = Self::matrix_sqrt(&dm.rho);
        let product = &sqrt_rho * &other.rho * &sqrt_rho;
        let eig = SymmetricEigen::new(product);
        let trace_sqrt: f64 = eig
            .eigenvalues
            .iter()
            .map(|&lam| {
                if lam > EPSILON_QUANTUM_EIGEN {
                    lam.sqrt()
                } else {
                    0.0
                }
            })
            .sum();
        (trace_sqrt * trace_sqrt).clamp(0.0, 1.0)
    }

    /// Hilbert-Schmidt fidelity: Tr(ρσ) ∈ [0,1].  O(n²) — fast screening metric.
    pub fn hs_fidelity(dm: &DensityMatrix, other: &DensityMatrix) -> f64 {
        if dm.rho.nrows() != other.rho.nrows() {
            return 0.0;
        }
        (&dm.rho * &other.rho).trace().clamp(0.0, 1.0)
    }

    // ─── Projections ──────────────────────────────────────────────────────────

    /// Diagonal as classical probability vector (clamped ≥ 0).
    pub fn classical_projection(dm: &DensityMatrix) -> Vec<f64> {
        (0..dm.rho.nrows())
            .map(|i| dm.rho[(i, i)].max(0.0))
            .collect()
    }

    /// Top-k diagonal indices by probability.
    /// Maps onto most-probable tokens / semantic directions.
    pub fn most_likely_indices(dm: &DensityMatrix, k: usize) -> Vec<(usize, f64)> {
        let mut probs: Vec<(usize, f64)> = (0..dm.rho.nrows())
            .map(|i| (i, dm.rho[(i, i)]))
            .filter(|&(_, p)| p > EPSILON_QUANTUM_EIGEN)
            .collect();
        probs.sort_by(|a, b| b.1.partial_cmp(&a.1).unwrap_or(std::cmp::Ordering::Equal));
        probs.into_iter().take(k).collect()
    }

    // ─── Partial Trace ────────────────────────────────────────────────────────

    /// Partial trace over a bipartite system ρ ∈ ℂ^{d_A × d_B}.
    /// `dim_a` and `dim_b` must satisfy `dim_a * dim_b == dm.rho.nrows()`.
    /// If `keep_a` is true, traces out B and returns the reduced state on A.
    /// If `keep_a` is false, traces out A and returns the reduced state on B.
    pub fn partial_trace(
        dm: &DensityMatrix,
        dim_a: usize,
        dim_b: usize,
        keep_a: bool,
    ) -> Option<DensityMatrix> {
        let n = dm.rho.nrows();
        if dim_a * dim_b != n {
            return None;
        }
        // Basis order: |i_A⟩ ⊗ |k_B⟩ → index = i * dim_b + k
        if keep_a {
            // Trace out B: ρ_A[i,j] = Σ_k ρ[(i*d_B + k), (j*d_B + k)]
            let mut reduced = DMatrix::zeros(dim_a, dim_a);
            for i in 0..dim_a {
                for j in 0..dim_a {
                    let mut sum = 0.0;
                    for k in 0..dim_b {
                        sum += dm.rho[(i * dim_b + k, j * dim_b + k)];
                    }
                    reduced[(i, j)] = sum;
                }
            }
            let trace = reduced.trace();
            if trace > EPSILON_QUANTUM_EIGEN {
                reduced /= trace;
            }
            Some(DensityMatrix { rho: reduced })
        } else {
            // Trace out A: ρ_B[k,l] = Σ_i ρ[(i*d_B + k), (i*d_B + l)]
            let mut reduced = DMatrix::zeros(dim_b, dim_b);
            for k in 0..dim_b {
                for l in 0..dim_b {
                    let mut sum = 0.0;
                    for i in 0..dim_a {
                        sum += dm.rho[(i * dim_b + k, i * dim_b + l)];
                    }
                    reduced[(k, l)] = sum;
                }
            }
            let trace = reduced.trace();
            if trace > EPSILON_QUANTUM_EIGEN {
                reduced /= trace;
            }
            Some(DensityMatrix { rho: reduced })
        }
    }

    // ─── Validation ───────────────────────────────────────────────────────────

    /// Returns true iff ρ is square, trace ≈ 1, symmetric, and PSD.
    pub fn is_physical(dm: &DensityMatrix) -> bool {
        let n = dm.rho.nrows();
        if dm.rho.ncols() != n {
            return false;
        }
        if (dm.rho.trace() - 1.0).abs() > 1e-6 {
            return false;
        }
        // Symmetry: max |ρ_{ij} − ρ_{ji}| < ε
        let max_asymmetry = (0..n)
            .flat_map(|i| (0..n).map(move |j| (i, j)))
            .map(|(i, j)| (dm.rho[(i, j)] - dm.rho[(j, i)]).abs())
            .fold(0.0_f64, f64::max);
        if max_asymmetry > 1e-8 {
            return false;
        }
        // Positive semi-definite
        let eig = SymmetricEigen::new(dm.rho.clone());
        eig.eigenvalues
            .iter()
            .all(|&lam| lam >= -EPSILON_QUANTUM_EIGEN)
    }

    // ─── Prompt Embedding Bridge ───────────────────────────────────────────────

    /// Convert an LLM embedding to quantum amplitudes: √softmax(embedding).
    /// Returns amplitude vector whose squared-norm sums to 1.
    pub fn state_from_prompt_embedding(embedding: &[f64]) -> Option<Vec<f64>> {
        if embedding.is_empty() {
            return None;
        }
        let max_val = embedding.iter().cloned().fold(f64::NEG_INFINITY, f64::max);
        let exps: Vec<f64> = embedding.iter().map(|x| (x - max_val).exp()).collect();
        let sum: f64 = exps.iter().sum();
        if sum < EPSILON_QUANTUM_EIGEN {
            return None;
        }
        Some(exps.into_iter().map(|e| (e / sum).sqrt()).collect())
    }

    /// Build a density matrix from an LLM embedding using the top-k semantic
    /// directions as a sparse pure-state mixture.
    pub fn from_prompt_embedding(embedding: &[f64], top_k: usize) -> Option<DensityMatrix> {
        let amplitudes = Self::state_from_prompt_embedding(embedding)?;
        let dim = amplitudes.len();
        let mut indexed: Vec<(usize, f64)> = amplitudes.into_iter().enumerate().collect();

        // Sort by absolute amplitude descending
        indexed.sort_by(|a, b| {
            b.1.abs()
                .partial_cmp(&a.1.abs())
                .unwrap_or(std::cmp::Ordering::Equal)
        });

        let keep = top_k.max(1).min(dim);
        let mut psi = DVector::zeros(dim);
        let mut norm_sq = 0.0;

        for (idx, amp) in indexed.into_iter().take(keep) {
            if amp.abs() >= EPSILON_QUANTUM_EIGEN {
                psi[idx] = amp;
                norm_sq += amp * amp;
            }
        }

        if norm_sq < EPSILON_QUANTUM_EIGEN {
            return None;
        }

        let psi_n = psi / norm_sq.sqrt();
        let rho = &psi_n * psi_n.transpose(); // sparse pure-state preserving quantum coherence

        let mut dm = DensityMatrix { rho };
        Self::normalize(&mut dm);
        Some(dm)
    }

    // ─── Graded Structure ─────────────────────────────────────────────────────

    // pub fn graded_tensor_product(
    //     dm: &DensityMatrix,
    //     other: &DensityMatrix,
    //     self_parity: Parity,
    //     other_parity: Parity,
    // ) -> DensityMatrix {
    // ...
    // }

    // ─── Internal Utilities ───────────────────────────────────────────────────

    fn matrix_sqrt(m: &DMatrix<f64>) -> DMatrix<f64> {
        let eig = SymmetricEigen::new(m.clone());
        eig.eigenvalues
            .iter()
            .enumerate()
            .filter(|(_, &lam)| lam > EPSILON_QUANTUM_EIGEN)
            .map(|(i, &lam)| {
                let v = eig.eigenvectors.column(i).into_owned();
                lam.sqrt() * &v * v.transpose()
            })
            .fold(DMatrix::zeros(m.nrows(), m.ncols()), |acc, m| acc + m)
    }

    /// Project a real generic matrix onto the PSD cone with trace = 1.
    fn project_psd(rho: DMatrix<f64>) -> DMatrix<f64> {
        let eig = SymmetricEigen::new(rho.clone());
        let mut rebuilt = DMatrix::zeros(rho.nrows(), rho.ncols());
        let mut trace = 0.0;

        for i in 0..eig.eigenvalues.len() {
            let lam = eig.eigenvalues[i].max(0.0);
            trace += lam;
            let v = eig.eigenvectors.column(i);
            rebuilt += lam * v.clone_owned() * v.transpose();
        }

        if trace > 1e-15 {
            rebuilt / trace
        } else {
            DMatrix::identity(rho.nrows(), rho.ncols()) / rho.nrows() as f64
        }
    }
}

impl fmt::Debug for DensityMatrix {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let n = self.rho.nrows();
        write!(
            f,
            "DensityMatrix({}×{} purity={:.4} entropy={:.4})",
            n,
            n,
            QuantumDensityEngine::purity(self),
            QuantumDensityEngine::von_neumann_entropy(self),
        )
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_purity_maximally_mixed() {
        let dm = QuantumDensityEngine::maximally_mixed(4);
        let p = QuantumDensityEngine::purity(&dm);
        assert!(
            (p - 0.25).abs() < 1e-10,
            "purity of 4×4 mixed = 1/4, got {p}"
        );
    }

    #[test]
    fn test_purity_pure_state() {
        let state = vec![vec![1.0, 0.0]];
        let dm = QuantumDensityEngine::from_states(&state).unwrap();
        let p = QuantumDensityEngine::purity(&dm);
        assert!((p - 1.0).abs() < 1e-10, "pure state purity = 1.0, got {p}");
    }

    #[test]
    fn test_von_neumann_entropy_maximally_mixed() {
        let dm = QuantumDensityEngine::maximally_mixed(4);
        let s = QuantumDensityEngine::von_neumann_entropy(&dm);
        let expected = (4.0_f64).ln();
        assert!((s - expected).abs() < 1e-10, "S_max = ln(4), got {s}");
    }

    #[test]
    fn test_von_neumann_entropy_pure_state_is_zero() {
        let dm = QuantumDensityEngine::from_states(&[vec![1.0, 0.0]]).unwrap();
        let s = QuantumDensityEngine::von_neumann_entropy(&dm);
        assert!(s < 1e-10, "pure state entropy = 0, got {s}");
    }

    #[test]
    fn test_l1_coherence_diagonal_is_zero() {
        let dm = QuantumDensityEngine::maximally_mixed(3);
        let c = QuantumDensityEngine::l1_coherence(&dm);
        assert!(
            c < 1e-10,
            "diagonal matrix has zero off-diagonal coherence, got {c}"
        );
    }

    #[test]
    fn test_l1_coherence_superposition() {
        let state = vec![vec![1.0, 1.0]]; // |+⟩ (unnormalized)
        let dm = QuantumDensityEngine::from_states(&state).unwrap();
        let c = QuantumDensityEngine::l1_coherence(&dm);
        assert!(c > 0.0, "superposition should have nonzero coherence");
    }

    #[test]
    fn test_is_physical_valid() {
        let dm = QuantumDensityEngine::maximally_mixed(3);
        assert!(QuantumDensityEngine::is_physical(&dm));
    }

    #[test]
    fn test_is_physical_invalid_trace() {
        let rho = DMatrix::identity(2, 2); // trace = 2, not 1
        let dm = DensityMatrix { rho };
        assert!(!QuantumDensityEngine::is_physical(&dm));
    }

    #[test]
    fn test_state_from_prompt_embedding_amplitude_sum() {
        let embedding = vec![1.0, 2.0, 3.0, 1.0];
        let amps = QuantumDensityEngine::state_from_prompt_embedding(&embedding).unwrap();
        let sum_sq: f64 = amps.iter().map(|a| a * a).sum();
        assert!(
            (sum_sq - 1.0).abs() < 1e-10,
            "amplitudes² should sum to 1, got {sum_sq}"
        );
    }

    #[test]
    fn test_from_prompt_embedding_trace_is_one() {
        let embedding = vec![1.0, 2.0, 3.0, 4.0];
        let dm = QuantumDensityEngine::from_prompt_embedding(&embedding, 3).unwrap();
        assert!(
            QuantumDensityEngine::is_physical(&dm) || (dm.rho.trace() - 1.0).abs() < 0.1,
            "density matrix from embedding should be near-physical"
        );
    }

    #[test]
    fn test_from_prompt_embedding_preserves_top_k_weight_ordering() {
        let embedding = vec![0.0, 1.0, 3.0, 2.0];
        let dm = QuantumDensityEngine::from_prompt_embedding(&embedding, 2).unwrap();

        assert!(dm.rho[(2, 2)] > dm.rho[(3, 3)]);
        assert_eq!(dm.rho[(0, 0)], 0.0);
        assert_eq!(dm.rho[(1, 1)], 0.0);
    }

    #[test]
    fn test_normalize_restores_trace() {
        let mut dm = QuantumDensityEngine::maximally_mixed(3);
        dm.rho *= 2.0; // break trace
        QuantumDensityEngine::normalize(&mut dm);
        assert!((dm.rho.trace() - 1.0).abs() < 1e-10);
    }

    #[test]
    fn test_most_likely_indices_ordering() {
        let dm = QuantumDensityEngine::from_states(&[vec![0.0, 1.0, 0.0]]).unwrap();
        let top = QuantumDensityEngine::most_likely_indices(&dm, 1);
        assert_eq!(top[0].0, 1, "index 1 has all the probability mass");
    }

    #[test]
    fn test_fidelity_self_is_one() {
        let dm = QuantumDensityEngine::maximally_mixed(4);
        let f = QuantumDensityEngine::fidelity(&dm, &dm);
        assert!((f - 1.0).abs() < 1e-8, "F(ρ,ρ)=1, got {f}");
    }

    #[test]
    fn test_trace_remains_one_after_unitary_drift() {
        let mut dm = QuantumDensityEngine::maximally_mixed(3);
        // Non-orthogonal drift matrix to simulate bad U
        let mut u = DMatrix::identity(3, 3);
        u[(0, 1)] = 0.5;
        QuantumDensityEngine::apply_unitary(&mut dm, &u);
        assert!((dm.rho.trace() - 1.0).abs() < 1e-10);
        assert!(QuantumDensityEngine::is_physical(&dm));
    }

    #[test]
    fn test_psd_projection_removes_negative_eigenvalues() {
        let mut dm = QuantumDensityEngine::maximally_mixed(2);
        dm.rho[(0, 0)] = -0.5; // violently unphysical
        QuantumDensityEngine::normalize(&mut dm);
        assert!(QuantumDensityEngine::is_physical(&dm));
    }

    #[test]
    fn test_from_states_skipped_norms_dont_shrink_trace() {
        let states = vec![
            vec![1.0, 0.0],
            vec![0.0, 0.0], // skipped
            vec![0.0, 1.0],
        ];
        let dm = QuantumDensityEngine::from_states(&states).unwrap();
        assert!((dm.rho.trace() - 1.0).abs() < 1e-10);
    }

    #[test]
    fn test_purity_bounded_and_clamped() {
        let mut dm = QuantumDensityEngine::maximally_mixed(2);
        dm.rho *= 100.0; // artificially pump purity > 1
        let p = QuantumDensityEngine::purity(&dm);
        assert!(p <= 1.0 + 1e-10);

        dm.rho[(0, 0)] = std::f64::NAN;
        let p_nan = QuantumDensityEngine::purity(&dm);
        assert_eq!(p_nan, 1.0);
    }
}
