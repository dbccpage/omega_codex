use crate::obstruction_engine::types::cochain::{Cochain0, Cochain1, CochainError};
use crate::obstruction_engine::types::finite_poset_graph::FinitePosetGraph;
use crate::obstruction_engine::types::section::Section;

/// Error for cochain construction from named-node representations.
#[derive(Debug, Clone, PartialEq, thiserror::Error)]
pub enum CochainBuildError {
    #[error("section missing value for node `{0}`")]
    MissingNode(String),
    #[error(transparent)]
    CochainError(#[from] CochainError),
}

/// Builder utility for constructing Cochain0 and Cochain1 over a FinitePosetGraph.
///
/// Cochains are linear functionals on chains:
/// - Cochain0 ∈ C⁰(G; ℝ) = ℝ^V (vertex potentials)
/// - Cochain1 ∈ C¹(G; ℝ) = ℝ^E (edge fields / measurements)
pub struct CochainBuilder;

impl CochainBuilder {
    /// Build a Cochain0 from a Section by resolving named nodes → indexed vector.
    /// The Section must contain a value for every node in the graph.
    pub fn cochain0_from_section(
        graph: &FinitePosetGraph,
        section: &Section,
    ) -> Result<Cochain0, CochainBuildError> {
        let coefficients: Result<Vec<f64>, CochainBuildError> = graph
            .nodes()
            .iter()
            .map(|name| {
                section
                    .value(name)
                    .ok_or_else(|| CochainBuildError::MissingNode(name.clone()))
            })
            .collect();
        Ok(Cochain0::new(coefficients?, graph.num_nodes())?)
    }

    /// Build a Cochain0 from raw indexed coefficients.
    pub fn cochain0(
        graph: &FinitePosetGraph,
        coefficients: Vec<f64>,
    ) -> Result<Cochain0, CochainError> {
        Cochain0::new(coefficients, graph.num_nodes())
    }

    /// Build a Cochain1 from raw indexed edge values.
    pub fn cochain1(
        graph: &FinitePosetGraph,
        coefficients: Vec<f64>,
    ) -> Result<Cochain1, CochainError> {
        Cochain1::new(coefficients, graph.num_edges())
    }

    /// Compute the coboundary operator δ₀: Cochain0 → Cochain1 (gradient).
    /// (δ₀f)(e) = f(head(e)) − f(tail(e))
    pub fn coboundary(graph: &FinitePosetGraph, cochain: &Cochain0) -> Cochain1 {
        let f = cochain.coefficients();
        let coefficients: Vec<f64> = graph
            .edges()
            .iter()
            .map(|&(src, tgt)| f[tgt] - f[src])
            .collect();
        Cochain1::new(coefficients, graph.num_edges()).expect("coboundary dimension matches graph")
    }

    /// Zero 0-cochain over a graph.
    pub fn zero_cochain0(graph: &FinitePosetGraph) -> Cochain0 {
        Cochain0::zero(graph.num_nodes())
    }

    /// Zero 1-cochain over a graph.
    pub fn zero_cochain1(graph: &FinitePosetGraph) -> Cochain1 {
        Cochain1::zero(graph.num_edges())
    }
}
