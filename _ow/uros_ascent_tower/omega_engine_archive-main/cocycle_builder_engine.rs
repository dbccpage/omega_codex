use crate::obstruction_engine::types::cochain::Cochain1;
use crate::obstruction_engine::types::cocycle::{Cocycle1, CocycleError};
use crate::obstruction_engine::types::finite_poset_graph::FinitePosetGraph;

/// Builder utility for constructing Cocycle1 over a FinitePosetGraph.
///
/// A 1-cocycle (harmonic) is a Cochain1 in ker(Bᵀ):
/// the edge field ω satisfies Bᵀω = 0 (zero adjoint divergence).
///
/// For a graph with no 2-cells, all Cochain1 are trivially cocycles
/// (ker δ₁ = C¹ since δ₁ doesn't exist). The meaningful subtype is
/// the harmonic component: ker(Bᵀ) ∩ C¹.
pub struct CocycleBuilder;

const COCYCLE_ZERO_TOL: f64 = 1e-12;

impl CocycleBuilder {
    /// Validate a Cochain1 as a Cocycle1.
    /// Checks that Bᵀω = 0 (adjoint divergence has zero ℓ¹ norm within tolerance).
    pub fn cocycle1_from_cochain(
        graph: &FinitePosetGraph,
        cochain: Cochain1,
    ) -> Result<Cocycle1, CocycleError> {
        let adjoint_div = Self::compute_adjoint_divergence(graph, &cochain);
        let adjoint_norm: f64 = adjoint_div.iter().map(|x| x.abs()).sum();
        if adjoint_norm >= COCYCLE_ZERO_TOL {
            return Err(CocycleError::NonZeroAdjoint { adjoint_norm });
        }
        Ok(Cocycle1::from_verified(cochain))
    }

    /// Build a Cocycle1 directly from edge coefficients, validating both
    /// dimension and the cocycle condition Bᵀω = 0.
    pub fn cocycle1_from_coefficients(
        graph: &FinitePosetGraph,
        coefficients: Vec<f64>,
    ) -> Result<Cocycle1, CocycleBuildError> {
        let cochain = Cochain1::new(coefficients, graph.num_edges())?;
        Ok(Self::cocycle1_from_cochain(graph, cochain)?)
    }

    /// Compute Bᵀω: adjoint divergence of an edge field.
    /// (Bᵀω)(v) = Σ_{e: v=head(e)} ω(e) − Σ_{e: v=tail(e)} ω(e)
    fn compute_adjoint_divergence(graph: &FinitePosetGraph, cochain: &Cochain1) -> Vec<f64> {
        let mut result = vec![0.0; graph.num_nodes()];
        graph
            .edges()
            .iter()
            .zip(cochain.coefficients().iter())
            .for_each(|(&(src, tgt), &coeff)| {
                result[tgt] += coeff;
                result[src] -= coeff;
            });
        result
    }
}

/// Combined error for cocycle construction from raw coefficients.
#[derive(Debug, Clone, PartialEq, thiserror::Error)]
pub enum CocycleBuildError {
    #[error(transparent)]
    CochainError(#[from] crate::obstruction_engine::types::cochain::CochainError),
    #[error(transparent)]
    CocycleError(#[from] CocycleError),
}
