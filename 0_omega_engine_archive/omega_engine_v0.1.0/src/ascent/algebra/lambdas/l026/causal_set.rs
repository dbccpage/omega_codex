use crate::omega_engine::omega_engine_sbe::{DensityMatrix, C64};

/// Representation of a causal graph in quantum superposition.
/// The adjacency matrix is elevated to a density matrix to
/// handle entangled covering relations.
pub struct QuantumCausalSet {
    pub num_events: usize,
    pub amplitudes: DensityMatrix,
}

impl QuantumCausalSet {
    pub fn new(num_events: usize, amplitudes: DensityMatrix) -> Self {
        Self {
            num_events,
            amplitudes,
        }
    }
}

/// Generalized Coboundary trait over Quantum Posets
pub trait Coboundary {
    type State;

    /// The restriction map \rho_{b,a} conditioned on the amplitude of the causal link.
    /// Instead of boolean existence, incorporates amplitude |\psi|.
    fn restrict(&self, from: &Self::State, link_amplitude: C64) -> Self::State;

    /// Compute marginal inconsistency I(\rho) over the superposed topology
    fn compute_inconsistency(&self, local_states: &[Self::State]) -> f64;
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::omega_engine::omega_engine_sbe::{DensityMatrix, C64};

    struct BlackHoleDiagnostic;
    impl Coboundary for BlackHoleDiagnostic {
        type State = f64; // Using scalar entropy measure for Proof of Concept

        fn restrict(&self, from: &Self::State, link_amplitude: C64) -> Self::State {
            *from * link_amplitude.norm() // Amplitude actively controls information flow
        }

        fn compute_inconsistency(&self, local_states: &[Self::State]) -> f64 {
            if local_states.is_empty() {
                return 0.0;
            }
            let mean: f64 = local_states.iter().sum::<f64>() / (local_states.len() as f64);
            let variance: f64 = local_states
                .iter()
                .map(|&s| (s - mean).powi(2))
                .sum::<f64>()
                / (local_states.len() as f64);
            variance.sqrt()
        }
    }

    #[test]
    fn test_black_hole_discriminator() {
        let dim = 2;
        let dm = DensityMatrix::from_bloch([0.8, 0.0, 0.0]);

        let causal_set = QuantumCausalSet::new(dim, dm);
        let diagnostic = BlackHoleDiagnostic;

        let interior_entropy = 100.0;
        let link_amp = causal_set.amplitudes.data[1]; // Horizon link

        let exterior_entropy = diagnostic.restrict(&interior_entropy, link_amp);
        let i_rho = diagnostic.compute_inconsistency(&[interior_entropy, exterior_entropy]);

        // Assert continuous Page Curve behavior (I(rho) remains stable over fuzzy base space)
        // No collapse to Boolean 0 or 1 required.
        assert!(i_rho > 10.0 && i_rho < 100.0);
    }

    #[test]
    fn test_quantum_causal_set_construction() {
        let dm = DensityMatrix::from_bloch([0.0, 0.0, 1.0]); // pure state |0>
        let qcs = QuantumCausalSet::new(3, dm);
        assert_eq!(qcs.num_events, 3);
        // Density matrix should be 2x2
        assert_eq!(qcs.amplitudes.data.len(), 4);
    }

    #[test]
    fn test_coboundary_restrict_zero_amplitude() {
        let diag = BlackHoleDiagnostic;
        let state = 50.0;
        let zero_amp = C64::new(0.0, 0.0);
        let restricted = diag.restrict(&state, zero_amp);
        assert_eq!(
            restricted, 0.0,
            "Zero amplitude should kill all information flow"
        );
    }

    #[test]
    fn test_coboundary_restrict_unit_amplitude() {
        let diag = BlackHoleDiagnostic;
        let state = 42.0;
        let unit_amp = C64::new(1.0, 0.0);
        let restricted = diag.restrict(&state, unit_amp);
        assert!(
            (restricted - 42.0).abs() < 1e-10,
            "Unit amplitude should preserve state"
        );
    }

    #[test]
    fn test_coboundary_inconsistency_uniform() {
        let diag = BlackHoleDiagnostic;
        let uniform = vec![5.0, 5.0, 5.0, 5.0];
        let i_rho = diag.compute_inconsistency(&uniform);
        assert!(
            i_rho.abs() < 1e-10,
            "Uniform states should have zero inconsistency"
        );
    }

    #[test]
    fn test_coboundary_inconsistency_empty() {
        let diag = BlackHoleDiagnostic;
        let i_rho = diag.compute_inconsistency(&[]);
        assert_eq!(
            i_rho, 0.0,
            "Empty state list should have zero inconsistency"
        );
    }

    #[test]
    fn test_coboundary_inconsistency_single() {
        let diag = BlackHoleDiagnostic;
        let i_rho = diag.compute_inconsistency(&[100.0]);
        assert!(
            i_rho.abs() < 1e-10,
            "Single state should have zero inconsistency"
        );
    }
}
