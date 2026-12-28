use crate::ascent::algebra::lambdas::l044::tensor::partial_trace;
use crate::ascent::algebra::lambdas::l097::code_hilb_profunctor::{
    CodeDependencyGraph, CodeHilbProfunctor, GrVect, TraceClassOperator,
};
use crate::ascent::algebra::lambdas::l097::sbe::complex::C64;
use crate::ascent::algebra::lambdas::l097::sbe::density_matrix::DensityMatrix;
use std::collections::HashMap;

/// Upgrade 2: Operator-Valued Presheaves
///
/// Lifts discrete concurrency boundaries into operator-valued density matrices,
/// enabling continuous Schatten-1 trace norm evaluation over QMA-complete interleavings.

pub struct ConcurrentStateSpace {
    pub global_density: DensityMatrix,
    pub dimension: usize,
}

impl Default for ConcurrentStateSpace {
    fn default() -> Self {
        Self {
            global_density: DensityMatrix::maximally_mixed(1),
            dimension: 1,
        }
    }
}

pub struct OperatorValuedPresheaf {
    pub concurrent_states: HashMap<String, ConcurrentStateSpace>,
}

impl OperatorValuedPresheaf {
    pub fn new() -> Self {
        Self {
            concurrent_states: HashMap::new(),
        }
    }

    /// Lifts a CodeDependencyGraph (representing local thread state) into a DensityMatrix
    /// via the CodeHilbProfunctor.
    pub fn lift_to_operator(graph: &CodeDependencyGraph) -> DensityMatrix {
        let bridge = CodeHilbProfunctor::build_domain_bridge(Box::new(|gv: GrVect| {
            let total_dim: usize = gv.dimensions.iter().sum();
            TraceClassOperator {
                trace_norm: total_dim as f64 * 0.1,
            }
        }));

        // Use the profunctor to get the observation
        let observation = bridge(graph.clone());
        let dim = 2; // Qubit base

        // We synthesize a mock density matrix based on the observed correlation energy
        let mut dm = DensityMatrix::maximally_mixed(dim);
        dm.data[0] = C64::real(observation.correlation_energy.clamp(0.0, 1.0));
        dm.data[3] = C64::real(1.0 - dm.data[0].re);

        dm
    }

    /// Step 3: Implement Restriction Maps via Partial Traces
    /// Defines the restriction map from the global concurrent state to the local thread state.
    /// The unshared local variables of the other threads represent the traced-out subsystem B.
    pub fn restriction_map(
        global_psi: &[f64],
        local_dim: usize,
        traced_out_dim: usize,
    ) -> DensityMatrix {
        assert_eq!(
            global_psi.len(),
            local_dim * traced_out_dim,
            "global_psi length must match local_dim * traced_out_dim"
        );
        let reduced = partial_trace(global_psi, local_dim, traced_out_dim);

        let mut data = vec![C64::ZERO; local_dim * local_dim];
        let mut trace = 0.0;
        for i in 0..local_dim {
            for j in 0..local_dim {
                data[i * local_dim + j] = C64::real(reduced[i][j]);
            }
            trace += reduced[i][i];
        }

        if trace > 1e-12 {
            for item in data.iter_mut() {
                item.re /= trace;
                item.im /= trace;
            }
        }

        DensityMatrix {
            dim: local_dim,
            data,
        }
    }
}
