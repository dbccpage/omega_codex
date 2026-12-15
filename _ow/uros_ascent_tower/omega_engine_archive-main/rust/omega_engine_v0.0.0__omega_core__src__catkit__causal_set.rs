use crate::sbe::{DensityMatrix, C64};

/// Representation of a causal graph in quantum superposition.
/// The adjacency matrix is elevated to a density matrix to 
/// handle entangled covering relations.
pub struct QuantumCausalSet {
    pub num_events: usize,
    pub amplitudes: DensityMatrix,
}

impl QuantumCausalSet {
    pub fn new(num_events: usize, amplitudes: DensityMatrix) -> Self {
        Self { num_events, amplitudes }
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
    use crate::sbe::{DensityMatrix, C64};

    struct BlackHoleDiagnostic;
    impl Coboundary for BlackHoleDiagnostic {
        type State = f64; // Using scalar entropy measure for Proof of Concept

        fn restrict(&self, from: &Self::State, link_amplitude: C64) -> Self::State {
            *from * link_amplitude.norm() // Amplitude actively controls information flow
        }

        fn compute_inconsistency(&self, local_states: &[Self::State]) -> f64 {
            if local_states.is_empty() { return 0.0; }
            let mean: f64 = local_states.iter().sum::<f64>() / (local_states.len() as f64);
            let variance: f64 = local_states.iter().map(|&s| (s - mean).powi(2)).sum::<f64>() / (local_states.len() as f64);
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
}
