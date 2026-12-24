// ═════════════════════════════════════════════════════════════════════════════
// ComplexQuantumDensityEngine — phase-aware complex Hilbert space operations
// ═════════════════════════════════════════════════════════════════════════════
//
// Uses the real-block embedding for all eigendecompositions:
//   A + iB  →  [[A, -B], [B, A]]
// This avoids any external crate dependency while using nalgebra's real SymmetricEigen.

use crate::obstruction_engine::constants::numeric_constants::EPSILON_QUANTUM_EIGEN;
use crate::obstruction_engine::types::quip::quantum_types::{CVector, ComplexDensityMatrix};
use nalgebra::{Complex, SymmetricEigen};

pub struct ComplexQuantumDensityEngine;

impl ComplexQuantumDensityEngine {
    // ─── Construction ─────────────────────────────────────────────────────────

    /// Convert an LLM embedding to complex amplitudes with optional semantic phase.
    ///
    /// Amplitude = √softmax(embedding).
    /// Phase = `phase_fn(index, amplitude)` in radians (default: 0 = no phase).
    ///
    /// Returns a normalized `CVector` |ψ⟩ with |ψ|² = 1.
    pub fn complex_state_from_embedding(
        embedding: &[f64],
        phase_fn: Option<&dyn Fn(usize, f64) -> f64>,
    ) -> Option<CVector> {
        if embedding.is_empty() {
            return None;
        }
        let max_val = embedding.iter().cloned().fold(f64::NEG_INFINITY, f64::max);
        let exps: Vec<f64> = embedding.iter().map(|x| (x - max_val).exp()).collect();
        let sum: f64 = exps.iter().sum();
        if sum < EPSILON_QUANTUM_EIGEN {
            return None;
        }
        let entries: Vec<Complex<f64>> = exps
            .into_iter()
            .enumerate()
            .map(|(i, e)| {
                let amp = (e / sum).sqrt();
                let phase = phase_fn.map_or(0.0, |f| f(i, amp));
                Complex::new(amp * phase.cos(), amp * phase.sin())
            })
            .collect();
        Some(CVector::from_vec(entries))
    }

    /// Apply complex unitary: ρ ← U ρ U†, then Hermitian-project.
    pub fn apply_complex_unitary(
        dm: &mut ComplexDensityMatrix,
        u: &nalgebra::DMatrix<Complex<f64>>,
    ) {
        if u.nrows() == dm.rho.nrows() && u.ncols() == dm.rho.ncols() {
            dm.rho = u * &dm.rho * u.adjoint();
            dm.hermitian_project();
        }
    }

    /// Renormalize so Tr(ρ) = 1, then re-project to Hermitian to enforce PSD.
    pub fn normalize_complex(dm: &mut ComplexDensityMatrix) {
        let trace = dm.rho.trace().re;
        if trace.abs() > EPSILON_QUANTUM_EIGEN {
            dm.rho /= Complex::new(trace, 0.0);
            dm.hermitian_project();
        }
    }

    // ─── Scalar Metrics ───────────────────────────────────────────────────────

    /// Purity: Re(Tr(ρ²)). Range [1/dim, 1].
    pub fn purity_complex(dm: &ComplexDensityMatrix) -> f64 {
        let p = (&dm.rho * &dm.rho).trace().re;
        if p.is_finite() {
            p.clamp(0.0, 1.0)
        } else {
            1.0
        }
    }

    /// Von Neumann entropy via real-block eigenvalues.
    /// S(ρ) = −Tr(ρ ln ρ). Returns 0 for pure states.
    pub fn von_neumann_entropy_complex(dm: &ComplexDensityMatrix) -> f64 {
        let block = dm.to_real_block();
        let eig = SymmetricEigen::new(block);
        // Eigenvalues of the 2n×2n block come in pairs λ, λ.
        // Take every other one (stride 2) to avoid double-counting.
        let n = dm.dim();
        let mut s = 0.0;
        for i in (0..2 * n).step_by(2) {
            let lam = eig.eigenvalues[i];
            if lam > EPSILON_QUANTUM_EIGEN {
                s -= lam * lam.ln();
            }
        }
        s.max(0.0)
    }

    /// ℓ¹-coherence on complex entries: Σ |ρ_{ij}| (i≠j).
    pub fn l1_coherence_complex(dm: &ComplexDensityMatrix) -> f64 {
        let n = dm.rho.nrows();
        (0..n)
            .flat_map(|i| (0..n).filter(move |&j| j != i).map(move |j| (i, j)))
            .map(|(i, j)| dm.rho[(i, j)].norm())
            .sum()
    }

    /// Diagonal overlap fidelity (Bhattacharyya coefficient on diagonals).
    ///
    /// NOTE: This is NOT full quantum fidelity F(ρ,σ) = (Tr √(√ρ σ √ρ))².
    /// It ignores off-diagonal (coherence) structure entirely. Two states
    /// with identical diagonals but different phases will score 1.0.
    /// Use only as a conservative anomaly-detection signal.
    pub fn diagonal_overlap_fidelity(a: &ComplexDensityMatrix, b: &ComplexDensityMatrix) -> f64 {
        if a.dim() != b.dim() {
            return 0.0;
        }
        let n = a.dim();
        let overlap: f64 = (0..n)
            .map(|i| {
                let ai = a.rho[(i, i)].re.max(0.0);
                let bi = b.rho[(i, i)].re.max(0.0);
                ai.sqrt() * bi.sqrt()
            })
            .sum::<f64>()
            .powi(2);
        overlap.clamp(0.0, 1.0)
    }
}

#[cfg(test)]
mod complex_tests {
    use super::*;

    #[test]
    fn test_complex_state_amplitude_sq_sums_to_one() {
        let emb = vec![1.0, 2.0, 3.0];
        let psi = ComplexQuantumDensityEngine::complex_state_from_embedding(&emb, None).unwrap();
        let norm_sq: f64 = psi.iter().map(|c| c.norm_sqr()).sum();
        assert!((norm_sq - 1.0).abs() < 1e-10, "norm²=1, got {norm_sq}");
    }

    #[test]
    fn test_complex_pure_state_purity_is_one() {
        let emb = vec![0.0, 1.0, 0.0];
        let psi = ComplexQuantumDensityEngine::complex_state_from_embedding(&emb, None).unwrap();
        let dm = ComplexDensityMatrix::from_pure_state(&psi);
        let p = ComplexQuantumDensityEngine::purity_complex(&dm);
        assert!((p - 1.0).abs() < 1e-8, "pure state purity=1, got {p}");
    }

    #[test]
    fn test_l1_coherence_pure_state_nonzero() {
        let emb = vec![1.0, 1.0];
        let psi = ComplexQuantumDensityEngine::complex_state_from_embedding(&emb, None).unwrap();
        let dm = ComplexDensityMatrix::from_pure_state(&psi);
        let c = ComplexQuantumDensityEngine::l1_coherence_complex(&dm);
        assert!(c > 0.0, "superposition has nonzero coherence");
    }

    #[test]
    fn test_phase_fn_changes_state() {
        let emb = vec![1.0, 1.0, 1.0];
        let no_phase =
            ComplexQuantumDensityEngine::complex_state_from_embedding(&emb, None).unwrap();
        let with_phase = ComplexQuantumDensityEngine::complex_state_from_embedding(
            &emb,
            Some(&|i, _| if i == 1 { std::f64::consts::PI } else { 0.0 }),
        )
        .unwrap();
        // Phase changes imaginaries while preserving norm
        let norm: f64 = with_phase.iter().map(|c| c.norm_sqr()).sum();
        assert!((norm - 1.0).abs() < 1e-10);
        // The imaginary parts should differ from the zero-phase case
        let same = no_phase
            .iter()
            .zip(with_phase.iter())
            .all(|(a, b)| (a - b).norm() < 1e-10);
        assert!(!same, "phase_fn should change the state vector");
    }

    #[test]
    fn test_normalize_complex_restores_trace() {
        let emb = vec![1.0, 2.0];
        let psi = ComplexQuantumDensityEngine::complex_state_from_embedding(&emb, None).unwrap();
        let mut dm = ComplexDensityMatrix::from_pure_state(&psi);
        dm.rho *= Complex::new(3.0, 0.0); // break trace
        ComplexQuantumDensityEngine::normalize_complex(&mut dm);
        let trace = dm.rho.trace().re;
        assert!(
            (trace - 1.0).abs() < 1e-10,
            "trace=1 after normalize, got {trace}"
        );
    }

    #[test]
    fn test_diagonal_overlap_fidelity_self_is_one() {
        let emb = vec![1.0, 2.0, 3.0];
        let psi = ComplexQuantumDensityEngine::complex_state_from_embedding(&emb, None).unwrap();
        let dm = ComplexDensityMatrix::from_pure_state(&psi);
        let f = ComplexQuantumDensityEngine::diagonal_overlap_fidelity(&dm, &dm);
        assert!((f - 1.0).abs() < 1e-6, "F(ρ,ρ)=1, got {f}");
    }
}
