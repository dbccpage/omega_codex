use crate::obstruction_engine::generators::candidate::CandidateGenerator;
use crate::obstruction_engine::generators::gen_l001_power_series::{
    Candidate, Metadata, SearchEngine,
};
use crate::obstruction_engine::generators::gen_l036_combinatorics::CombinatorialState;

#[derive(Debug, Clone)]
pub struct SpectralGraphState {
    pub origin_graph: CombinatorialState,
    pub eigenvalue_ansatz: String,
}

#[derive(Debug, Clone)]
pub struct SpectralGraphGenerator;

impl CandidateGenerator<CombinatorialState, Candidate<SpectralGraphState>>
    for SpectralGraphGenerator
{
    fn generate(&self, state: &CombinatorialState) -> Vec<Candidate<SpectralGraphState>> {
        vec![Candidate::new(
            SpectralGraphState {
                origin_graph: state.clone(),
                eigenvalue_ansatz: "LaplacianSpectrumAnsatz".to_string(),
            },
            Metadata::from_semantic("graph_algorithm.spectral_graph")
                .with("method", "matrix_spectrum_proposal")
                .with_bool("connectivity_observed", true),
        )]
    }
}

pub struct GraphTheoryEngine {
    pub generators:
        Vec<Box<dyn CandidateGenerator<CombinatorialState, Candidate<SpectralGraphState>>>>,
}

impl SearchEngine<CombinatorialState, Candidate<SpectralGraphState>> for GraphTheoryEngine {
    fn expand(&self, state: &CombinatorialState) -> Vec<Candidate<SpectralGraphState>> {
        let mut c = Vec::new();
        for g in &self.generators {
            c.extend(g.generate(state));
        }
        c
    }
}
