use crate::obstruction_engine::generators::candidate::CandidateGenerator;
use crate::obstruction_engine::generators::gen_l001_power_series::{
    Candidate, Metadata, SearchEngine,
};
use crate::obstruction_engine::generators::gen_l031_abstract_algebra::AlgebraicStructuralState;

#[derive(Debug, Clone)]
pub struct GaloisGroupCandidateGenerator;

impl CandidateGenerator<AlgebraicStructuralState, Candidate<AlgebraicStructuralState>>
    for GaloisGroupCandidateGenerator
{
    fn generate(
        &self,
        state: &AlgebraicStructuralState,
    ) -> Vec<Candidate<AlgebraicStructuralState>> {
        vec![Candidate::new(
            AlgebraicStructuralState {
                base_set: format!("GaloisGroup(L/{})", state.base_set),
                operations: vec!["automorphism".to_string()],
            },
            Metadata::from_semantic("field_extension.galois_group")
                .with("method", "generates_extension_candidates")
                .with("annotates_solvability_conditions", "finite_extension"),
        )]
    }
}

#[derive(Debug, Clone)]
pub struct SplittingFieldProposal;

impl CandidateGenerator<AlgebraicStructuralState, Candidate<AlgebraicStructuralState>>
    for SplittingFieldProposal
{
    fn generate(
        &self,
        state: &AlgebraicStructuralState,
    ) -> Vec<Candidate<AlgebraicStructuralState>> {
        vec![Candidate::new(
            AlgebraicStructuralState {
                base_set: format!("SplittingField({})", state.base_set),
                operations: state.operations.clone(),
            },
            Metadata::from_semantic("field_extension.splitting_field")
                .with("method", "generates_root_adjunction_candidates"),
        )]
    }
}

pub struct GaloisTheoryEngine {
    pub generators: Vec<
        Box<dyn CandidateGenerator<AlgebraicStructuralState, Candidate<AlgebraicStructuralState>>>,
    >,
}

impl SearchEngine<AlgebraicStructuralState, Candidate<AlgebraicStructuralState>>
    for GaloisTheoryEngine
{
    fn expand(&self, state: &AlgebraicStructuralState) -> Vec<Candidate<AlgebraicStructuralState>> {
        let mut c = Vec::new();
        for g in &self.generators {
            c.extend(g.generate(state));
        }
        c
    }
}
