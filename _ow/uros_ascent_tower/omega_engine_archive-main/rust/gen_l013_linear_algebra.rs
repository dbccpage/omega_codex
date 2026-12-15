use crate::obstruction_engine::generators::candidate::CandidateGenerator;
use crate::obstruction_engine::generators::gen_l001_power_series::{
    Candidate, Metadata, SearchEngine,
};

#[derive(Debug, Clone)]
pub struct OperatorState {
    pub matrix_repr: String,
    pub dimension: usize,
}

#[derive(Debug, Clone)]
pub struct SpectralDecompositionState {
    pub origin_state: OperatorState,
    pub spectrum_repr: String,
}

// 1. EigenDecompositionGenerator
#[derive(Debug, Clone)]
pub struct EigenDecompositionGenerator;

impl CandidateGenerator<OperatorState, Candidate<SpectralDecompositionState>>
    for EigenDecompositionGenerator
{
    fn generate(&self, state: &OperatorState) -> Vec<Candidate<SpectralDecompositionState>> {
        vec![Candidate::new(
            SpectralDecompositionState {
                origin_state: state.clone(),
                spectrum_repr: format!("EigenSpectrum({})", state.matrix_repr),
            },
            Metadata::from_semantic("spectral_decomposition.eigen")
                .with("method", "eigendecomposition_transform")
                .with_bool("degenerate_eigenvalues", false), // Safely attaches degeneracy properties without culling state paths.
        )]
    }
}

pub struct LinearAlgebraEngine {
    pub generators:
        Vec<Box<dyn CandidateGenerator<OperatorState, Candidate<SpectralDecompositionState>>>>,
}

impl SearchEngine<OperatorState, Candidate<SpectralDecompositionState>> for LinearAlgebraEngine {
    fn expand(&self, state: &OperatorState) -> Vec<Candidate<SpectralDecompositionState>> {
        let mut c = Vec::new();
        for g in &self.generators {
            c.extend(g.generate(state));
        }
        c
    }
}
