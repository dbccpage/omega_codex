//! Graph-Flow Solver — Pure Computation Layer.
//!
//! Provides the mathematical core for graph-flow co-evolution:
//!   - Discrete gradient computation: (∇α)_e = α_tgt − α_src
//!   - Gradient energy: E(α) = Σ_e (∇α)_e²
//!   - Geodesic flow step: α ← α − η · L·α (Laplacian diffusion)
//!   - Per-vertex gradient norm diagnostics
//!
//! This is a SOLVER. It performs pure computation. It does NOT:
//!   - Propose topology changes (→ Generator)
//!   - Validate DAG constraints (→ Validation)
//!   - Iterate or check convergence (→ Engine)
//!   - Accept or reject candidates (→ Evaluator)
//!
//! ## Mathematical Formulation
//!
//! Given a directed graph G = (V, E) with vertex potentials α: V → ℝ,
//! the discrete gradient on each edge e = (u, v) is:
//!
//!   (∇α)_e = α_v − α_u
//!
//! The geodesic flow step minimizes the L² gradient energy:
//!
//!   E(α) = Σ_e (∇α)_e²
//!
//! by updating: α_v ← α_v − η · (∂E/∂α_v)
//!
//! where ∂E/∂α_v = 2 · (Laplacian · α)_v

use crate::obstruction_engine::types::finite_poset_graph::FinitePosetGraph;
use serde::{Deserialize, Serialize};

// ════════════════════════════════════════════════════════════════
// Data types
// ════════════════════════════════════════════════════════════════

/// An immutable snapshot of the graph + flow state at time t.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct GraphFlowSnapshot {
    /// The causal graph at this timestep.
    pub graph: FinitePosetGraph,
    /// Vertex potentials α: V → ℝ.
    pub potentials: Vec<f64>,
    /// Per-edge discrete gradient (∇α)_e = α_tgt − α_src.
    pub edge_gradients: Vec<f64>,
    /// Global gradient energy E(α) = Σ_e (∇α)_e².
    pub gradient_energy: f64,
    /// Timestep index.
    pub timestep: usize,
    /// Edges added during this step.
    pub edges_added: Vec<(usize, usize)>,
    /// Edges removed during this step.
    pub edges_removed: Vec<(usize, usize)>,
    /// Number of cycle violations rejected.
    pub cycle_rejections: usize,
}

/// Result of a single flow computation step.
#[derive(Debug, Clone)]
pub struct FlowStepResult {
    /// Updated vertex potentials after one Laplacian diffusion step.
    pub new_potentials: Vec<f64>,
    /// Per-edge discrete gradients computed on the NEW potentials.
    pub edge_gradients: Vec<f64>,
    /// Gradient energy E(α) = Σ_e (∇α)_e² on the NEW potentials.
    pub energy: f64,
    /// Per-vertex average gradient norm (for topology adaptation).
    pub vertex_norms: Vec<f64>,
}

// ════════════════════════════════════════════════════════════════
// Pure computation
// ════════════════════════════════════════════════════════════════

/// Compute discrete edge gradients: (∇α)_e = α_tgt − α_src.
pub fn compute_edge_gradients(potentials: &[f64], edges: &[(usize, usize)]) -> Vec<f64> {
    edges
        .iter()
        .map(|&(src, tgt)| potentials[tgt] - potentials[src])
        .collect()
}

/// Compute gradient energy: E(α) = Σ_e (∇α)_e².
pub fn gradient_energy(edge_gradients: &[f64]) -> f64 {
    edge_gradients.iter().map(|g| g * g).sum()
}

/// Compute per-vertex gradient norm: mean |∇α| over incident edges.
pub fn vertex_gradient_norms(
    n_vertices: usize,
    edges: &[(usize, usize)],
    edge_gradients: &[f64],
) -> Vec<f64> {
    let mut sum = vec![0.0; n_vertices];
    let mut count = vec![0usize; n_vertices];

    for (i, &(src, tgt)) in edges.iter().enumerate() {
        let abs_grad = edge_gradients[i].abs();
        sum[src] += abs_grad;
        count[src] += 1;
        sum[tgt] += abs_grad;
        count[tgt] += 1;
    }

    sum.iter()
        .zip(count.iter())
        .map(|(&s, &c)| if c > 0 { s / c as f64 } else { 0.0 })
        .collect()
}

/// One step of geodesic flow: α ← α − η · L·α
/// where L is the graph Laplacian.
fn geodesic_flow_step(
    potentials: &[f64],
    edges: &[(usize, usize)],
    learning_rate: f64,
) -> Vec<f64> {
    let n = potentials.len();
    // Compute Laplacian action: (Lα)_v = deg(v)·α_v − Σ_{neighbors} α_w
    let mut laplacian_action = vec![0.0; n];

    for &(src, tgt) in edges {
        // Each edge (src → tgt) contributes:
        //   (Lα)_src += α_src − α_tgt
        //   (Lα)_tgt += α_tgt − α_src
        let diff = potentials[src] - potentials[tgt];
        laplacian_action[src] += diff;
        laplacian_action[tgt] -= diff;
    }

    // Update: α_v ← α_v − η · (Lα)_v
    potentials
        .iter()
        .zip(laplacian_action.iter())
        .map(|(&a, &la)| a - learning_rate * la)
        .collect()
}

/// Compute a single flow step: geodesic diffusion + diagnostics.
///
/// This is the ONLY public entry point for flow computation.
/// Returns new potentials, gradients, energy, and vertex norms.
pub fn compute_flow_step(
    potentials: &[f64],
    edges: &[(usize, usize)],
    learning_rate: f64,
) -> FlowStepResult {
    let new_potentials = geodesic_flow_step(potentials, edges, learning_rate);
    let n = new_potentials.len();
    let edge_gradients = compute_edge_gradients(&new_potentials, edges);
    let energy = gradient_energy(&edge_gradients);
    let vertex_norms = vertex_gradient_norms(n, edges, &edge_gradients);

    FlowStepResult {
        new_potentials,
        edge_gradients,
        energy,
        vertex_norms,
    }
}

// ════════════════════════════════════════════════════════════════
// Snapshot construction (pure, no side effects)
// ════════════════════════════════════════════════════════════════

/// Build an immutable snapshot from a graph, potentials, and step metadata.
pub fn build_snapshot(
    graph: &FinitePosetGraph,
    potentials: &[f64],
    timestep: usize,
    edges_added: Vec<(usize, usize)>,
    edges_removed: Vec<(usize, usize)>,
    cycle_rejections: usize,
) -> GraphFlowSnapshot {
    let edge_gradients = compute_edge_gradients(potentials, graph.edges());
    let energy = gradient_energy(&edge_gradients);

    GraphFlowSnapshot {
        graph: graph.clone(),
        potentials: potentials.to_vec(),
        edge_gradients,
        gradient_energy: energy,
        timestep,
        edges_added,
        edges_removed,
        cycle_rejections,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn geodesic_flow_reduces_energy() {
        let graph = FinitePosetGraph::from_pairs(&[(0, 1), (1, 2), (2, 3)]);
        let potentials = vec![0.0, 1.0, 3.0, 6.0];

        let grads_before = compute_edge_gradients(&potentials, graph.edges());
        let energy_before = gradient_energy(&grads_before);

        let result = compute_flow_step(&potentials, graph.edges(), 0.1);

        assert!(
            result.energy < energy_before,
            "Flow must reduce gradient energy: {} >= {}",
            result.energy, energy_before
        );
    }

    #[test]
    fn flat_potentials_are_fixed_point() {
        let graph = FinitePosetGraph::from_pairs(&[(0, 1), (1, 2)]);
        let potentials = vec![1.0, 1.0, 1.0]; // flat

        let result = compute_flow_step(&potentials, graph.edges(), 0.1);
        for (a, b) in potentials.iter().zip(result.new_potentials.iter()) {
            assert!(
                (a - b).abs() < 1e-12,
                "Flat potentials must be a fixed point"
            );
        }
    }

    #[test]
    fn compute_flow_step_returns_consistent_diagnostics() {
        let graph = FinitePosetGraph::from_pairs(&[(0, 1), (1, 2)]);
        let potentials = vec![0.0, 1.0, 3.0];

        let result = compute_flow_step(&potentials, graph.edges(), 0.05);

        // Edge gradients match manual computation
        let expected_grads = compute_edge_gradients(&result.new_potentials, graph.edges());
        assert_eq!(result.edge_gradients, expected_grads);

        // Energy matches
        let expected_energy = gradient_energy(&result.edge_gradients);
        assert!((result.energy - expected_energy).abs() < 1e-15);

        // Vertex norms are non-negative
        assert!(result.vertex_norms.iter().all(|&v| v >= 0.0));
    }
}
