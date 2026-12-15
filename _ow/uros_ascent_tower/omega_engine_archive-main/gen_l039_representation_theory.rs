use crate::obstruction_engine::generators::candidate::CandidateGenerator;
use crate::obstruction_engine::generators::gen_l001_power_series::{
    Candidate, Metadata, SearchEngine,
};
use crate::obstruction_engine::generators::gen_l031_abstract_algebra::AlgebraicStructuralState;

#[derive(Debug, Clone)]
pub struct InducedRepresentationGenerator;

impl CandidateGenerator<AlgebraicStructuralState, Candidate<AlgebraicStructuralState>>
    for InducedRepresentationGenerator
{
    fn generate(
        &self,
        state: &AlgebraicStructuralState,
    ) -> Vec<Candidate<AlgebraicStructuralState>> {
        vec![Candidate::new(
            AlgebraicStructuralState {
                base_set: format!("InducedRep({})", state.base_set),
                operations: vec!["character_trace".to_string()],
            },
            Metadata::from_semantic("representation_construction.induced_representation")
                .with("method", "representation_ansatz_generator"),
        )]
    }
}

pub struct RepresentationTheoryEngine {
    pub generators: Vec<
        Box<dyn CandidateGenerator<AlgebraicStructuralState, Candidate<AlgebraicStructuralState>>>,
    >,
}

impl SearchEngine<AlgebraicStructuralState, Candidate<AlgebraicStructuralState>>
    for RepresentationTheoryEngine
{
    fn expand(&self, state: &AlgebraicStructuralState) -> Vec<Candidate<AlgebraicStructuralState>> {
        let mut c = Vec::new();
        for g in &self.generators {
            c.extend(g.generate(state));
        }
        c
    }
}
