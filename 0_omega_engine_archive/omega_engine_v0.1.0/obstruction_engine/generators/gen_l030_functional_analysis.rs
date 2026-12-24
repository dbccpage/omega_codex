use crate::obstruction_engine::generators::candidate::CandidateGenerator;
use crate::obstruction_engine::generators::gen_l001_power_series::{
    Candidate, Metadata, SearchEngine,
};

#[derive(Debug, Clone)]
pub struct FunctionalSpaceState {
    pub operator_repr: String,
    pub space_bounds: String,
}

#[derive(Debug, Clone)]
pub struct OperatorDecompositionState {
    pub origin_space: FunctionalSpaceState,
    pub solution_ansatz: String,
}

// 1. SpectralDecompositionProposalGenerator
#[derive(Debug, Clone)]
pub struct SpectralDecompositionProposalGenerator;

impl CandidateGenerator<FunctionalSpaceState, Candidate<OperatorDecompositionState>>
    for SpectralDecompositionProposalGenerator
{
    fn generate(&self, state: &FunctionalSpaceState) -> Vec<Candidate<OperatorDecompositionState>> {
        vec![Candidate::new(
            OperatorDecompositionState {
                origin_space: state.clone(),
                solution_ansatz: "SpectralDecompositionCandidate".to_string(),
            },
            Metadata::from_semantic("operator_theory.spectral_theorem")
                .with("method", "spectral_ansatz_generator")
                .with_bool("compactness_observed", true),
        )]
    }
}

pub struct FunctionalAnalysisEngine {
    pub generators: Vec<
        Box<dyn CandidateGenerator<FunctionalSpaceState, Candidate<OperatorDecompositionState>>>,
    >,
}

impl SearchEngine<FunctionalSpaceState, Candidate<OperatorDecompositionState>>
    for FunctionalAnalysisEngine
{
    fn expand(&self, state: &FunctionalSpaceState) -> Vec<Candidate<OperatorDecompositionState>> {
        let mut c = Vec::new();
        for g in &self.generators {
            c.extend(g.generate(state));
        }
        c
    }
}
