use crate::obstruction_engine::generators::candidate::CandidateGenerator;
use crate::obstruction_engine::generators::gen_l001_power_series::{
    Candidate, Metadata, SearchEngine,
};
use crate::obstruction_engine::generators::gen_l031_abstract_algebra::AlgebraicStructuralState;

#[derive(Debug, Clone)]
pub struct ModuleResolutionProposalGenerator;

impl CandidateGenerator<AlgebraicStructuralState, Candidate<AlgebraicStructuralState>>
    for ModuleResolutionProposalGenerator
{
    fn generate(
        &self,
        state: &AlgebraicStructuralState,
    ) -> Vec<Candidate<AlgebraicStructuralState>> {
        vec![Candidate::new(
            AlgebraicStructuralState {
                base_set: format!("FreeResolution({})", state.base_set),
                operations: state.operations.clone(),
            },
            Metadata::from_semantic("resolution_construction.free_resolution")
                .with("method", "resolution_candidate_proposal")
                .with_bool("exactness_observed", true),
        )]
    }
}

pub struct ModuleTheoryEngine {
    pub generators: Vec<
        Box<dyn CandidateGenerator<AlgebraicStructuralState, Candidate<AlgebraicStructuralState>>>,
    >,
}

impl SearchEngine<AlgebraicStructuralState, Candidate<AlgebraicStructuralState>>
    for ModuleTheoryEngine
{
    fn expand(&self, state: &AlgebraicStructuralState) -> Vec<Candidate<AlgebraicStructuralState>> {
        let mut c = Vec::new();
        for g in &self.generators {
            c.extend(g.generate(state));
        }
        c
    }
}
