use crate::obstruction_engine::types::{Chain0, Chain1, FinitePosetGraph};

/// Validation error for chain construction during engine building.
#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
pub enum ChainBuildError {
    #[error("chain dimension mismatch: expected {expected}, got {actual}")]
    DimensionMismatch { expected: usize, actual: usize },
    #[error("non-finite coefficient at index {0}")]
    NonFiniteCoefficient(usize),
}

/// Builder utility for constructing Chain0 and Chain1 over a FinitePosetGraph.
///
/// Chains are formal sums of cells with real coefficients:
/// - Chain0 ∈ C₀(G; ℝ) = ℝ^V (vertex weights)
/// - Chain1 ∈ C₁(G; ℝ) = ℝ^E (edge flows)
pub struct ChainBuilder;

impl ChainBuilder {
    /// Build a 0-chain from vertex coefficients, validated against graph dimension.
    pub fn chain0(
        graph: &FinitePosetGraph,
        coefficients: Vec<f64>,
    ) -> Result<Chain0, ChainBuildError> {
        if coefficients.len() != graph.num_nodes() {
            return Err(ChainBuildError::DimensionMismatch {
                expected: graph.num_nodes(),
                actual: coefficients.len(),
            });
        }
        if let Some((i, _)) = coefficients
            .iter()
            .enumerate()
            .find(|(_, v)| !v.is_finite())
        {
            return Err(ChainBuildError::NonFiniteCoefficient(i));
        }
        Ok(Chain0::new(coefficients))
    }

    /// Build a 1-chain from edge coefficients, validated against graph dimension.
    pub fn chain1(
        graph: &FinitePosetGraph,
        coefficients: Vec<f64>,
    ) -> Result<Chain1, ChainBuildError> {
        if coefficients.len() != graph.num_edges() {
            return Err(ChainBuildError::DimensionMismatch {
                expected: graph.num_edges(),
                actual: coefficients.len(),
            });
        }
        if let Some((i, _)) = coefficients
            .iter()
            .enumerate()
            .find(|(_, v)| !v.is_finite())
        {
            return Err(ChainBuildError::NonFiniteCoefficient(i));
        }
        Ok(Chain1::new(coefficients))
    }

    /// Build a 1-chain from a subset of edge indices with unit coefficients.
    /// Each listed edge gets coefficient 1.0; all others get 0.0.
    pub fn chain1_from_edges(
        graph: &FinitePosetGraph,
        edge_indices: &[usize],
    ) -> Result<Chain1, ChainBuildError> {
        let mut coefficients = vec![0.0; graph.num_edges()];
        for &idx in edge_indices {
            if idx >= graph.num_edges() {
                return Err(ChainBuildError::DimensionMismatch {
                    expected: graph.num_edges(),
                    actual: idx + 1,
                });
            }
            coefficients[idx] = 1.0;
        }
        Self::chain1(graph, coefficients)
    }

    /// Build a 1-chain from oriented edge indices with signed coefficients.
    /// Positive index = forward (+1.0), negative contribution via (index, -1.0).
    pub fn chain1_oriented(
        graph: &FinitePosetGraph,
        oriented_edges: &[(usize, f64)],
    ) -> Result<Chain1, ChainBuildError> {
        let mut coefficients = vec![0.0; graph.num_edges()];
        for &(idx, coeff) in oriented_edges {
            if idx >= graph.num_edges() {
                return Err(ChainBuildError::DimensionMismatch {
                    expected: graph.num_edges(),
                    actual: idx + 1,
                });
            }
            coefficients[idx] += coeff;
        }
        Self::chain1(graph, coefficients)
    }

    /// Zero 0-chain over a graph.
    pub fn zero_chain0(graph: &FinitePosetGraph) -> Chain0 {
        Chain0::new(vec![0.0; graph.num_nodes()])
    }

    /// Zero 1-chain over a graph.
    pub fn zero_chain1(graph: &FinitePosetGraph) -> Chain1 {
        Chain1::new(vec![0.0; graph.num_edges()])
    }

    /// Compute the boundary operator ∂₁: Chain1 → Chain0.
    /// (∂₁c)(v) = Σ_{e: v=head(e)} c(e) − Σ_{e: v=tail(e)} c(e)
    pub fn boundary(graph: &FinitePosetGraph, chain: &Chain1) -> Chain0 {
        let mut result = vec![0.0; graph.num_nodes()];
        graph
            .edges()
            .iter()
            .zip(chain.coefficients().iter())
            .for_each(|(&(src, tgt), &coeff)| {
                result[tgt] += coeff;
                result[src] -= coeff;
            });
        Self::chain0(graph, result).expect("boundary dimension matches graph")
    }
}
