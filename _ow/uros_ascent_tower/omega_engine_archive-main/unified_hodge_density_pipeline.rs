use crate::obstruction_engine::functionals::density_from_h1::{
    density_from_h1_with_phase_witness, incidence_density_from_h1, PhaseWitness, PhaseWitnessKind,
};
use crate::obstruction_engine::functionals::dual_certificate::{
    certify_cycle_dual_witness, DualWitness,
};
use crate::obstruction_engine::functionals::l1_seminorm::EdgeCochain;
use crate::obstruction_engine::functionals::phi1::residual_l1;
use crate::obstruction_engine::observables::cycle_phase::canonical_edge_phase;

use crate::obstruction_engine::solvers::solver_hodge_primal_dual_decomp::solve_l1_hodge;
use crate::obstruction_engine::types::density_matrix::DensityMatrix;
use crate::obstruction_engine::types::finite_poset_graph::FinitePosetGraph;
use crate::obstruction_engine::types::hodge_structs::L1HodgeCoreOutput as L1HodgePrimalDualOutput;

#[derive(Clone, Debug)]
pub struct HodgeDensityState {
    pub graph: FinitePosetGraph,
    pub delta: Vec<f64>,
    pub rho: Option<DensityMatrix>,
    pub hodge: L1HodgePrimalDualOutput,
}

impl HodgeDensityState {
    /// External target 1-cochain tau. This is data, not part of the sheaf map.
    pub fn target_tau(&self) -> &[f64] {
        &self.delta
    }

    /// Exact component `B f*` selected by the L1 fit.
    pub fn exact_component(&self) -> &[f64] {
        &self.hodge.delta_exact
    }

    /// Irreducible obstruction representative `h1 = tau - B f*`.
    pub fn obstruction_representative(&self) -> &[f64] {
        &self.hodge.delta_irr
    }

    /// Bounded cycle-space dual witness `p`.
    pub fn dual_cycle_witness(&self) -> &[f64] {
        &self.hodge.dual_witness
    }

    pub fn phi_1(&self) -> f64 {
        residual_l1(&self.hodge.delta_irr)
    }

    pub fn dual_tau_value(&self) -> f64 {
        self.hodge
            .dual_witness
            .iter()
            .zip(self.delta.iter())
            .map(|(p, tau)| p * tau)
            .sum()
    }

    pub fn xi(&self) -> f64 {
        crate::obstruction_engine::functionals::xi::xi_representative_distortion_graph_only(
            self.graph.node_count(),
            self.graph.edges(),
            &self.delta,
        )
        .unwrap_or(0.0)
    }

    pub fn validate_representation(&self) -> Result<(), String> {
        if self.delta.len() != self.graph.num_edges() {
            return Err("delta length does not match graph edge count".to_string());
        }

        if self.hodge.delta_irr.len() != self.graph.num_edges() {
            return Err("hodge.delta_irr length does not match graph edge count".to_string());
        }

        if self.hodge.delta_exact.len() != self.graph.num_edges() {
            return Err("hodge.delta_exact length does not match graph edge count".to_string());
        }

        if self.hodge.dual_witness.len() != self.graph.num_edges() {
            return Err("hodge.dual_witness length does not match graph edge count".to_string());
        }

        for edge in 0..self.graph.num_edges() {
            let reconstructed = self.hodge.delta_exact[edge] + self.hodge.delta_irr[edge];
            if (reconstructed - self.delta[edge]).abs() > 1e-7 {
                return Err(format!(
                    "target tau is not reconstructed by exact + obstruction at edge {edge}"
                ));
            }
        }

        if let Some(rho) = &self.rho {
            if !rho.is_valid() {
                return Err("rho is not a valid density matrix".to_string());
            }
        }

        if !self.phi_1().is_finite() {
            return Err("hodge residual L1 is not finite".to_string());
        }

        Ok(())
    }
}

#[derive(Clone, Debug)]
pub struct HodgeDensityDiagnostics {
    pub phi1: f64,
    pub dual_tau_value: f64,
    pub dual_cycle_certified: bool,
    pub entropy_bits: Option<f64>,
    pub purity: Option<f64>,
    pub l1_coherence: Option<f64>,
}

#[derive(Clone, Debug)]
pub struct HodgeDensityPipelineOutput {
    pub state: HodgeDensityState,
    pub diagnostics: HodgeDensityDiagnostics,
}

pub fn run_hodge_density_pipeline(
    graph: FinitePosetGraph,
    delta: Vec<f64>,
    cycles: Option<&[Vec<usize>]>,
) -> Result<HodgeDensityPipelineOutput, String> {
    let hodge = solve_l1_hodge(&graph, &delta)
        .map_err(|e| format!("run_hodge_density_pipeline: L1 Hodge solve failed: {e}"))?;

    let rho = if let Some(cyc) = cycles {
        let phases: Vec<f64> = (0..graph.edges().len())
            .map(|i| {
                let (u, v) = graph.edges()[i];
                canonical_edge_phase(u, v, cyc)
            })
            .collect();
        let witness = PhaseWitness {
            kind: PhaseWitnessKind::OrientedCycleTransport,
            phases,
        };
        density_from_h1_with_phase_witness(&hodge.delta_irr, witness)
            .map_err(|e| format!("run_hodge_density_pipeline: phased density bridge failed: {e}"))?
            .map(|lift| lift.density)
    } else {
        incidence_density_from_h1(graph.node_count(), graph.edges(), &hodge.delta_irr)
            .map_err(|e| format!("run_hodge_density_pipeline: density bridge failed: {e}"))?
            .map(|lift| lift.density)
    };

    let phi1 = residual_l1(&hodge.delta_irr);
    let dual_tau_value: f64 = hodge
        .dual_witness
        .iter()
        .zip(delta.iter())
        .map(|(p, tau)| p * tau)
        .sum();
    let dual_cycle_certified = certify_cycle_dual_witness(
        graph.node_count(),
        graph.edges(),
        &EdgeCochain {
            values: delta.clone(),
        },
        &DualWitness {
            values: hodge.dual_witness.clone(),
        },
        phi1,
        1e-7,
    )
    .map(|cert| cert.certified())
    .unwrap_or(false);

    let diagnostics = HodgeDensityDiagnostics {
        phi1,
        dual_tau_value,
        dual_cycle_certified,
        entropy_bits: rho.as_ref().map(DensityMatrix::entropy_bits),
        purity: rho.as_ref().map(DensityMatrix::purity),
        l1_coherence: rho.as_ref().map(DensityMatrix::l1_coherence),
    };

    let state = HodgeDensityState {
        graph,
        delta,
        rho,
        hodge,
    };

    state
        .validate_representation()
        .map_err(|msg| format!("run_hodge_density_pipeline: malformed HodgeDensityState: {msg}"))?;

    Ok(HodgeDensityPipelineOutput { state, diagnostics })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn cycle_graph() -> FinitePosetGraph {
        FinitePosetGraph::from_pairs(&[(0, 1), (1, 2), (2, 0)])
    }

    #[test]
    fn pipeline_surfaces_tau_dual_cycle_certificate() {
        let graph = cycle_graph();
        let tau = vec![1.0, 1.0, 1.0];

        let output = run_hodge_density_pipeline(graph, tau.clone(), None).unwrap();

        assert_eq!(output.state.target_tau(), tau.as_slice());
        assert!(output.diagnostics.phi1 > 2.9);
        assert!(output.diagnostics.dual_cycle_certified);
        assert!((output.diagnostics.dual_tau_value - output.diagnostics.phi1).abs() < 1e-7);
        assert!((output.state.dual_tau_value() - output.state.phi_1()).abs() < 1e-7);
    }
}
