use crate::obstruction_engine::generators::candidate::CandidateGenerator;
use crate::obstruction_engine::generators::gen_l001_power_series::{
    Candidate, Metadata, SearchEngine,
};

#[derive(Debug, Clone)]
pub struct CombinatorialState {
    pub base_structure: String,
}

#[derive(Debug, Clone)]
pub struct GeneratingFunctionProposalGenerator;

impl CandidateGenerator<CombinatorialState, Candidate<CombinatorialState>>
    for GeneratingFunctionProposalGenerator
{
    fn generate(&self, state: &CombinatorialState) -> Vec<Candidate<CombinatorialState>> {
        vec![Candidate::new(
            CombinatorialState {
                base_structure: format!("GeneratingFunction({})", state.base_structure),
            },
            Metadata::from_semantic("counting_principle.generating_function")
                .with("method", "counts_structure_proposals"),
        )]
    }
}

pub struct CombinatoricsEngine {
    pub generators:
        Vec<Box<dyn CandidateGenerator<CombinatorialState, Candidate<CombinatorialState>>>>,
}

impl SearchEngine<CombinatorialState, Candidate<CombinatorialState>> for CombinatoricsEngine {
    fn expand(&self, state: &CombinatorialState) -> Vec<Candidate<CombinatorialState>> {
        let mut c = Vec::new();
        for g in &self.generators {
            c.extend(g.generate(state));
        }
        c
    }
}
