//! Graph-Flow Co-evolution Engine.
//!
//! Orchestrates the co-evolution of a causal graph and vertex potentials
//! by wiring together:
//!   - **Solver**: `compute_flow_step` (pure Laplacian diffusion)
//!   - **Generator**: `propose_topology_changes` (refinement/coarsening)
//!   - **Validation**: `validate_proposals` (DAG enforcement)
//!
//! This is an ENGINE. It owns the iteration loop, convergence logic,
//! and snapshot construction. It does not contain math, proposals, or
//! validation logic — those are delegated to their respective layers.

use crate::obstruction_engine::generators::generator_graph_topology::{
    TopologyProposal, TopologyProposalConfig, propose_topology_changes,
};
use crate::obstruction_engine::solvers::solver_graph_flow_coevolution::{
    GraphFlowSnapshot, build_snapshot, compute_flow_step,
};
use crate::obstruction_engine::solvers::validation_dag::{find_cycles, validate_proposals};
use crate::obstruction_engine::types::finite_poset_graph::FinitePosetGraph;
use std::collections::HashSet;

/// Configuration for the co-evolution engine.
///
/// Separates engine concerns (iteration, convergence) from solver
/// concerns (learning rate) and generator concerns (thresholds).
#[derive(Debug, Clone)]
pub struct GraphFlowEngineConfig {
    /// Solver: learning rate η for the geodesic flow step.
    pub learning_rate: f64,
    /// Engine: maximum number of evolution steps.
    pub max_steps: usize,
    /// Engine: convergence tolerance — stop when |ΔE| < ε.
    pub convergence_tol: f64,
    /// Generator: topology proposal configuration.
    pub topology_config: TopologyProposalConfig,
}

impl Default for GraphFlowEngineConfig {
    fn default() -> Self {
        Self {
            learning_rate: 0.1,
            max_steps: 100,
            convergence_tol: 1e-8,
            topology_config: TopologyProposalConfig::default(),
        }
    }
}

/// Result of a full co-evolution run.
#[derive(Debug, Clone)]
pub struct GraphFlowEvolutionResult {
    /// The full immutable trajectory of snapshots.
    pub trajectory: Vec<GraphFlowSnapshot>,
    /// Whether the flow converged (|ΔE| < tolerance).
    pub converged: bool,
    /// Total edges added across all steps.
    pub total_edges_added: usize,
    /// Total edges removed across all steps.
    pub total_edges_removed: usize,
    /// Total cycle rejections across all steps.
    pub total_cycle_rejections: usize,
}

/// Run the graph-flow co-evolution engine.
///
/// Orchestrates: solver → generator → validation → snapshot per step.
/// Produces a trajectory of immutable `GraphFlowSnapshot`s.
pub fn run_graph_flow_coevolution(
    initial_graph: &FinitePosetGraph,
    initial_potentials: &[f64],
    config: &GraphFlowEngineConfig,
) -> Result<GraphFlowEvolutionResult, String> {
    let n = initial_graph.num_nodes();
    if initial_potentials.len() != n {
        return Err(format!(
            "Potential count {} does not match vertex count {}",
            initial_potentials.len(),
            n
        ));
    }

    let mut potentials = initial_potentials.to_vec();
    let mut current_edges: Vec<(usize, usize)> = initial_graph.edges().to_vec();
    let mut trajectory = Vec::with_capacity(config.max_steps + 1);

    // Record initial snapshot (t=0).
    let initial_snapshot = build_snapshot(initial_graph, &potentials, 0, vec![], vec![], 0);
    let mut prev_energy = initial_snapshot.gradient_energy;
    trajectory.push(initial_snapshot);

    let mut total_added = 0usize;
    let mut total_removed = 0usize;
    let mut total_cycle_rejections = 0usize;
    let mut converged = false;

    for step in 1..=config.max_steps {
        // ── Step 1: Solver — pure flow computation ─────────────
        let flow = compute_flow_step(&potentials, &current_edges, config.learning_rate);
        potentials = flow.new_potentials;

        // ── Step 2: Generator — propose topology changes ───────
        let existing_set: HashSet<(usize, usize)> = current_edges.iter().cloned().collect();
        let proposal: TopologyProposal = propose_topology_changes(
            n,
            &existing_set,
            &flow.vertex_norms,
            &current_edges,
            &flow.edge_gradients,
            &config.topology_config,
        );

        // ── Step 3: Apply coarsening (remove low-gradient edges) ──
        let remove_set: HashSet<(usize, usize)> = proposal.remove.iter().cloned().collect();
        let edges_after_coarsen: Vec<(usize, usize)> = current_edges
            .iter()
            .filter(|e| !remove_set.contains(e))
            .cloned()
            .collect();

        // ── Step 4: Validation — DAG enforcement on proposals ──
        let dag_result = validate_proposals(n, &edges_after_coarsen, &proposal.add);

        // ── Step 5: Build immutable snapshot ───────────────────
        let mut final_edges = edges_after_coarsen;
        final_edges.extend_from_slice(&dag_result.accepted);

        let graph = FinitePosetGraph::from_pairs(&final_edges);
        let snapshot = build_snapshot(
            &graph,
            &potentials,
            step,
            dag_result.accepted.clone(),
            proposal.remove.clone(),
            dag_result.rejected.len(),
        );

        let current_energy = snapshot.gradient_energy;
        total_added += dag_result.accepted.len();
        total_removed += proposal.remove.len();
        total_cycle_rejections += dag_result.rejected.len();

        trajectory.push(snapshot);
        current_edges = final_edges;

        // ── Step 6: Engine convergence check ───────────────────
        let delta_e = (prev_energy - current_energy).abs();
        if delta_e < config.convergence_tol && step > 1 {
            converged = true;
            break;
        }
        prev_energy = current_energy;
    }

    // Final DAG validation via Tarjan.
    let final_cycles = find_cycles(n, &current_edges);
    if !final_cycles.is_empty() {
        return Err(format!(
            "DAG invariant violated: {} cycles found in final graph",
            final_cycles.len()
        ));
    }

    Ok(GraphFlowEvolutionResult {
        trajectory,
        converged,
        total_edges_added: total_added,
        total_edges_removed: total_removed,
        total_cycle_rejections,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::obstruction_engine::solvers::validation_dag::find_cycles;

    /// Linear chain: 0→1→2→3 with gradient potentials.
    fn linear_chain() -> (FinitePosetGraph, Vec<f64>) {
        let graph = FinitePosetGraph::from_pairs(&[(0, 1), (1, 2), (2, 3)]);
        let potentials = vec![0.0, 1.0, 3.0, 6.0]; // increasing non-uniformly
        (graph, potentials)
    }

    /// Diamond DAG: 0→1, 0→2, 1→3, 2→3.
    fn diamond_dag() -> (FinitePosetGraph, Vec<f64>) {
        let graph = FinitePosetGraph::from_pairs(&[(0, 1), (0, 2), (1, 3), (2, 3)]);
        let potentials = vec![0.0, 2.0, 1.0, 5.0];
        (graph, potentials)
    }

    #[test]
    fn coevolution_converges_on_linear_chain() {
        let (graph, potentials) = linear_chain();
        let config = GraphFlowEngineConfig {
            learning_rate: 0.1,
            max_steps: 200,
            convergence_tol: 1e-8,
            topology_config: TopologyProposalConfig {
                coarsen_threshold: 1e-6,
                refine_threshold: 10.0, // high threshold = no refinement
                max_proposals: 5,
            },
        };

        let result = run_graph_flow_coevolution(&graph, &potentials, &config).unwrap();
        assert!(result.converged, "Flow must converge on a simple chain");

        // Energy must decrease monotonically.
        let energies: Vec<f64> = result.trajectory.iter().map(|s| s.gradient_energy).collect();
        for window in energies.windows(2) {
            assert!(
                window[1] <= window[0] + 1e-10,
                "Energy must decrease: {} > {}",
                window[1],
                window[0]
            );
        }
    }

    #[test]
    fn coevolution_on_diamond_dag() {
        let (graph, potentials) = diamond_dag();
        let config = GraphFlowEngineConfig::default();

        let result = run_graph_flow_coevolution(&graph, &potentials, &config).unwrap();
        assert!(
            result.trajectory.len() >= 2,
            "Must have at least initial + one step"
        );

        // Final snapshot must still be a DAG.
        let final_snap = result.trajectory.last().unwrap();
        let cycles = find_cycles(final_snap.graph.num_nodes(), final_snap.graph.edges());
        assert!(cycles.is_empty(), "Final graph must be a DAG");
    }

    #[test]
    fn coevolution_rejects_dimension_mismatch() {
        let graph = FinitePosetGraph::from_pairs(&[(0, 1)]);
        let potentials = vec![1.0, 2.0, 3.0]; // wrong length

        let result = run_graph_flow_coevolution(&graph, &potentials, &GraphFlowEngineConfig::default());
        assert!(result.is_err());
    }

    #[test]
    fn snapshot_immutability() {
        let (graph, potentials) = linear_chain();
        let config = GraphFlowEngineConfig {
            max_steps: 5,
            ..GraphFlowEngineConfig::default()
        };

        let result = run_graph_flow_coevolution(&graph, &potentials, &config).unwrap();

        // Each snapshot must have a unique timestep.
        let timesteps: Vec<usize> = result.trajectory.iter().map(|s| s.timestep).collect();
        let unique: HashSet<usize> = timesteps.iter().cloned().collect();
        assert_eq!(
            timesteps.len(),
            unique.len(),
            "Each snapshot must have a unique timestep"
        );

        // Initial snapshot must have original potentials.
        assert_eq!(result.trajectory[0].potentials, potentials);
    }
}
