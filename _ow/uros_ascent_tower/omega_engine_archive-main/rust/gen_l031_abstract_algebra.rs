use crate::obstruction_engine::generators::candidate::CandidateGenerator;
use crate::obstruction_engine::generators::gen_l001_power_series::{
    Candidate, Metadata, SearchEngine,
};

#[derive(Debug, Clone)]
pub struct AlgebraicStructuralState {
    pub base_set: String,
    pub operations: Vec<String>,
}

#[derive(Debug, Clone)]
pub struct GroupActionProposalGenerator;

impl CandidateGenerator<AlgebraicStructuralState, Candidate<AlgebraicStructuralState>>
    for GroupActionProposalGenerator
{
    fn generate(
        &self,
        state: &AlgebraicStructuralState,
    ) -> Vec<Candidate<AlgebraicStructuralState>> {
        vec![Candidate::new(
            AlgebraicStructuralState {
                base_set: format!("OrbitSpace({})", state.base_set),
                operations: state.operations.clone(),
            },
            Metadata::from_semantic("group_action.orbit_stabilizer")
                .with("method", "orbit_decomposition_proposal")
                .with("assumption_tag", "finite_group"), // observer diagnostics only
        )]
    }
}

pub struct AbstractAlgebraEngine {
    pub generators: Vec<
        Box<dyn CandidateGenerator<AlgebraicStructuralState, Candidate<AlgebraicStructuralState>>>,
    >,
}

impl SearchEngine<AlgebraicStructuralState, Candidate<AlgebraicStructuralState>>
    for AbstractAlgebraEngine
{
    fn expand(&self, state: &AlgebraicStructuralState) -> Vec<Candidate<AlgebraicStructuralState>> {
        let mut c = Vec::new();
        for g in &self.generators {
            c.extend(g.generate(state));
        }
        c
    }
}
