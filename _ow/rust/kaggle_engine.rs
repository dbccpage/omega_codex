use crate::obstruction_engine::constructors::trace_graph::{
    trace_steps_to_graph, trace_steps_to_section,
};
use crate::obstruction_engine::contracts::base_contracts::kinds::EngineKind;
use crate::obstruction_engine::contracts::base_contracts::sealed::Sealed;
use crate::obstruction_engine::engines::finite_poset_graph_builder_engine::FinitePosetGraphBuilder;
use crate::obstruction_engine::solvers::solver_hodge_primal_dual_decomp::solve_l1_hodge_primal_dual;
use crate::obstruction_engine::types::finite_poset_graph::FinitePosetGraph;
use crate::obstruction_engine::types::hodge_structs::L1HodgeCoreOutput as L1HodgePrimalDualOutput;
use crate::obstruction_engine::types::incidence_matrix::incidence_matrix_from_graph;
use crate::obstruction_engine::types::section::Section;
use crate::obstruction_engine::types::trace_step::{TraceDependency, TraceStep};
use nalgebra::DVector;

// ═══════════════════════════════════════════════════════════════════
// Error
// ═══════════════════════════════════════════════════════════════════

#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
pub enum KaggleSolverError {
    #[error("adapter failed: {0}")]
    AdapterFailed(String),
    #[error("solver failed: {0}")]
    SolverFailed(String),
}

impl Sealed for KaggleSolverError {}

// ═══════════════════════════════════════════════════════════════════
// Output — the result of a single solver pass
// ═══════════════════════════════════════════════════════════════════

#[derive(Debug, Clone)]
pub struct KaggleSolverOutput {
    pub graph: FinitePosetGraph,
    pub section: Section,
    pub phi: f64,
    pub hodge: L1HodgePrimalDualOutput,
}

// ═══════════════════════════════════════════════════════════════════
// Engine
// ═══════════════════════════════════════════════════════════════════

const DEFAULT_HODGE_ITER: usize = 10000;
const DEFAULT_HODGE_TOL: f64 = 1e-12;

/// Thin engine: builds canonical inputs, calls run_hodge, returns output.
///
/// Does not select operators. Does not diagnose. Does not repair.
/// Those are meta_00's responsibility.
#[derive(Debug, Clone)]
pub struct KaggleSolver {
    hodge_iterations: usize,
    hodge_tolerance: f64,
}

impl Sealed for KaggleSolver {}
impl EngineKind for KaggleSolver {}

impl KaggleSolver {
    pub fn new() -> Self {
        Self {
            hodge_iterations: DEFAULT_HODGE_ITER,
            hodge_tolerance: DEFAULT_HODGE_TOL,
        }
    }

    pub fn with_hodge_params(mut self, iterations: usize, tolerance: f64) -> Self {
        self.hodge_iterations = iterations;
        self.hodge_tolerance = tolerance;
        self
    }

    /// Single pass: trace data → graph → section → edge field → Hodge decomposition.
    pub fn solve(
        &self,
        steps: &[TraceStep],
        deps: &[TraceDependency],
    ) -> Result<KaggleSolverOutput, KaggleSolverError> {
        // 1. Adapter: build graph
        let graph = trace_steps_to_graph(steps, deps)
            .map_err(|e| KaggleSolverError::AdapterFailed(format!("{}", e)))?;

        // 2. Adapter: build section (strict 1:1 mapping)
        let section = trace_steps_to_section(steps, &graph)
            .map_err(|e| KaggleSolverError::AdapterFailed(format!("{}", e)))?;

        assert_eq!(
            section.len(),
            graph.num_nodes(),
            "CRITICAL: Section length must exactly match graph node count"
        );

        // 3. Compute edge field canonically: δ₀σ = B * σ
        let b_matrix = incidence_matrix_from_graph(&graph).map_err(|e| {
            KaggleSolverError::SolverFailed(format!("Incidence matrix failed: {}", e))
        })?;

        // Convert section map to column vector in graph node order without fallbacks
        let mut sigma = DVector::zeros(graph.num_nodes());
        for (i, name) in graph.nodes().iter().enumerate() {
            let val = section.values().get(name).ok_or_else(|| {
                KaggleSolverError::AdapterFailed(format!(
                    "Missing section value for node '{}'",
                    name
                ))
            })?;
            sigma[i] = *val;
        }

        let edge_field_vec = &b_matrix * &sigma;
        let edge_field: Vec<f64> = edge_field_vec.as_slice().to_vec();

        assert_eq!(
            edge_field.len(),
            graph.num_edges(),
            "CRITICAL: Edge field dimension must exactly match graph edge count"
        );

        // 4. Canonical Hodge decomposition
        let hodge = solve_l1_hodge_primal_dual(
            &graph,
            &edge_field,
            self.hodge_iterations,
            self.hodge_tolerance,
        )
        .map_err(|e| KaggleSolverError::SolverFailed(format!("{}", e)))?;

        let phi = hodge.diagnostics.reconstruction_error;

        Ok(KaggleSolverOutput {
            graph,
            section,
            phi,
            hodge,
        })
    }

    pub fn compute_hamming_distance(a: &str, b: &str) -> f64 {
        let mut dist = 0.0;
        for (c1, c2) in a.chars().zip(b.chars()) {
            if c1 != c2 {
                dist += 1.0;
            }
        }
        dist += (a.len() as isize - b.len() as isize).abs() as f64;
        dist
    }

    pub fn parse_examples(prompt: &str) -> Vec<(String, String)> {
        let mut examples = Vec::new();
        let lines: Vec<&str> = prompt.split('\n').collect();
        for line in lines {
            if line.contains("->") {
                let parts: Vec<&str> = line.split("->").collect();
                if parts.len() == 2 {
                    examples.push((parts[0].trim().to_string(), parts[1].trim().to_string()));
                }
            }
        }
        examples
    }

    pub fn build_geometry_from_prompt(
        prompt: &str,
    ) -> Result<(FinitePosetGraph, Vec<f64>, usize), KaggleSolverError> {
        let examples = Self::parse_examples(prompt);
        if examples.is_empty() {
            return Err(KaggleSolverError::AdapterFailed(
                "No '->' examples found in prompt.".into(),
            ));
        }
        let mut node_names = vec!["Hub".to_string()];
        let mut edge_pairs = Vec::new();
        let mut edge_field = Vec::new();

        for (i, (input, output)) in examples.iter().enumerate() {
            let node_name = format!("Ex{}", i + 1);
            node_names.push(node_name.clone());
            edge_pairs.push(("Hub".to_string(), node_name.clone()));

            let dist = Self::compute_hamming_distance(input, output);
            edge_field.push(dist);
        }

        let graph = FinitePosetGraphBuilder::from_named(node_names, &edge_pairs)
            .map_err(|e| KaggleSolverError::AdapterFailed(format!("{:?}", e)))?;

        Ok((graph, edge_field, examples.len()))
    }
}
