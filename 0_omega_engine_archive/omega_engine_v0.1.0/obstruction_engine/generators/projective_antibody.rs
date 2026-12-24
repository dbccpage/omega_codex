/// ProjectiveAntibody — projection-based operator that suppresses diverged subspaces.
///
/// An antibody is defined by a "toxic" complex state vector |ψ_t⟩. It projects out
/// that semantic direction from any density matrix via a dampened Zeno-effect operator:
///
///   ρ ← (I − √s P) ρ (I − √s P)†,   P = |ψ_t⟩⟨ψ_t|
///
/// After application, the matrix is renormalized.
///
/// **Architectural note**: ProjectiveAntibody is a *structural tool* in QUIP.
/// The Pharmacy (`engine/pharmacy/`) remains the governing orchestrator — it decides
/// *when* and *which* antibodies to deploy. This preserves the Lambda/Engine boundary.
use crate::obstruction_engine::engines::complex_quantum_density_engine::ComplexQuantumDensityEngine;
use crate::obstruction_engine::types::quip::quantum_types::{CVector, ComplexDensityMatrix};
use nalgebra::{Complex, DMatrix};

// ─── Antibody Operator ────────────────────────────────────────────────────────

use serde::{Deserialize, Serialize};

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct ProjectiveAntibody {
    /// P = |ψ_toxic⟩⟨ψ_toxic| — Hermitian projector onto the toxic subspace.
    projector: DMatrix<Complex<f64>>,
    /// Suppression strength ∈ [0,1]. 0 = no effect, 1 = full elimination.
    pub strength: f64,
    /// Human-readable label for the divergence pattern.
    pub label: String,
    pub target_geometry_hash: u64,
}

impl ProjectiveAntibody {
    /// Build an antibody from a known toxic amplitude vector and a label.
    pub fn from_toxic_state(toxic_psi: &CVector, label: impl Into<String>, strength: f64) -> Self {
        let norm_sq: f64 = toxic_psi.iter().map(|c| c.norm_sqr()).sum();
        let projector = if norm_sq > 1e-12 {
            let psi_n = toxic_psi / Complex::new(norm_sq.sqrt(), 0.0);
            psi_n.clone() * psi_n.adjoint()
        } else {
            DMatrix::zeros(toxic_psi.len(), toxic_psi.len())
        };
        Self {
            projector,
            strength: strength.clamp(0.0, 1.0),
            label: label.into(),
            target_geometry_hash: 0,
        }
    }

    /// Fidelity of the given state to the toxic pattern ⟨ψ_t|ρ|ψ_t⟩.
    /// Returns a scalar ∈ [0,1]. Values above a threshold should trigger `neutralize`.
    pub fn fidelity_to_pathogen(&self, dm: &ComplexDensityMatrix) -> f64 {
        let prod = &self.projector * &dm.rho;
        prod.trace().re.clamp(0.0, 1.0)
    }

    /// Apply the antibody: ρ ← (I − √s P) ρ (I − √s P)† then renormalize.
    /// Mutates the density matrix in place.
    pub fn neutralize(&self, dm: &mut ComplexDensityMatrix) {
        let n = dm.rho.nrows();
        let ident: DMatrix<Complex<f64>> = DMatrix::identity(n, n);
        let sqrt_s = Complex::new(self.strength.sqrt(), 0.0);
        let lesion_op = &ident - &(&self.projector * sqrt_s);
        let lesion_adj = lesion_op.adjoint();
        dm.rho = &lesion_op * &dm.rho * &lesion_adj;
        dm.hermitian_project();
        ComplexQuantumDensityEngine::normalize_complex(dm);
    }

    /// Conditionally neutralize: only applies if `fidelity_to_pathogen > threshold`.
    /// Returns `true` if the antibody was triggered.
    pub fn guard(&self, dm: &mut ComplexDensityMatrix, threshold: f64) -> bool {
        if self.fidelity_to_pathogen(dm) > threshold {
            self.neutralize(dm);
            true
        } else {
            false
        }
    }
}

// ─── Antibody Library ─────────────────────────────────────────────────────────

/// A named collection of antibodies. Antibodies are checked in insertion order.
#[derive(Default, Debug)]
pub struct AntibodyLibrary {
    antibodies: Vec<ProjectiveAntibody>,
}

impl AntibodyLibrary {
    pub fn new() -> Self {
        Self::default()
    }

    /// Register a new antibody.
    pub fn register(&mut self, ab: ProjectiveAntibody) {
        self.antibodies.push(ab);
    }

    /// Apply all antibodies with `threshold`. Returns list of labels that fired.
    pub fn apply_all(&self, dm: &mut ComplexDensityMatrix, threshold: f64) -> Vec<&str> {
        self.antibodies
            .iter()
            .filter_map(|ab| {
                let mut dm_copy = dm.clone();
                if ab.guard(&mut dm_copy, threshold) {
                    *dm = dm_copy;
                    Some(ab.label.as_str())
                } else {
                    None
                }
            })
            .collect()
    }

    pub fn len(&self) -> usize {
        self.antibodies.len()
    }

    pub fn is_empty(&self) -> bool {
        self.antibodies.is_empty()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::obstruction_engine::engines::complex_quantum_density_engine::ComplexQuantumDensityEngine;

    fn basis_state(n: usize, idx: usize) -> CVector {
        let mut v = CVector::zeros(n);
        v[idx] = Complex::new(1.0, 0.0);
        v
    }

    #[test]
    fn test_fidelity_to_pathogen_exact_match() {
        let psi = basis_state(3, 0);
        let dm = ComplexDensityMatrix::from_pure_state(&psi);
        let ab = ProjectiveAntibody::from_toxic_state(&psi, "test", 1.0);
        let f = ab.fidelity_to_pathogen(&dm);
        assert!((f - 1.0).abs() < 1e-8, "exact match fidelity=1, got {f}");
    }

    #[test]
    fn test_fidelity_to_pathogen_orthogonal() {
        let psi0 = basis_state(2, 0);
        let psi1 = basis_state(2, 1);
        let dm = ComplexDensityMatrix::from_pure_state(&psi0);
        let ab = ProjectiveAntibody::from_toxic_state(&psi1, "test", 1.0);
        let f = ab.fidelity_to_pathogen(&dm);
        assert!(f < 1e-8, "orthogonal state fidelity=0, got {f}");
    }

    #[test]
    fn test_neutralize_reduces_pathogen_fidelity() {
        let psi = basis_state(3, 1);
        let mut dm = ComplexDensityMatrix::from_pure_state(&psi);
        let ab = ProjectiveAntibody::from_toxic_state(&psi, "test", 1.0);
        let before = ab.fidelity_to_pathogen(&dm);
        ab.neutralize(&mut dm);
        let after = ab.fidelity_to_pathogen(&dm);
        assert!(
            after < before,
            "neutralize should suppress pathogen fidelity"
        );
    }

    #[test]
    fn test_library_apply_all_fires_matching() {
        let psi = basis_state(2, 0);
        let mut dm = ComplexDensityMatrix::from_pure_state(&psi);
        let ab = ProjectiveAntibody::from_toxic_state(&psi, "divergence_type_a", 1.0);
        let mut lib = AntibodyLibrary::new();
        lib.register(ab);
        let fired = lib.apply_all(&mut dm, 0.5);
        assert!(fired.contains(&"divergence_type_a"));
    }

    #[test]
    fn test_guard_does_not_fire_below_threshold() {
        let psi_toxic = basis_state(2, 0);
        let psi_safe = basis_state(2, 1);
        let mut dm = ComplexDensityMatrix::from_pure_state(&psi_safe);
        let ab = ProjectiveAntibody::from_toxic_state(&psi_toxic, "test", 1.0);
        let triggered = ab.guard(&mut dm, 0.5);
        assert!(!triggered, "orthogonal state should not trigger antibody");
    }
}
