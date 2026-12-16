use crate::obstruction_engine::generators::candidate::CandidateGenerator;
use crate::obstruction_engine::generators::gen_l001_power_series::{
    Candidate, Metadata, SearchEngine,
};
use crate::obstruction_engine::generators::gen_l021_topology::TopologicalSpaceState;
use crate::obstruction_engine::generators::gen_l031_abstract_algebra::AlgebraicStructuralState;

#[derive(Debug, Clone)]
pub struct SchemeConstructionState {
    pub origin_ring: AlgebraicStructuralState,
    pub zariski_topology_repr: TopologicalSpaceState,
}

#[derive(Debug, Clone)]
pub struct SpecFunctorCandidateGenerator;

impl CandidateGenerator<AlgebraicStructuralState, Candidate<SchemeConstructionState>>
    for SpecFunctorCandidateGenerator
{
    fn generate(
        &self,
        state: &AlgebraicStructuralState,
    ) -> Vec<Candidate<SchemeConstructionState>> {
        vec![Candidate::new(
            SchemeConstructionState {
                origin_ring: state.clone(),
                zariski_topology_repr: TopologicalSpaceState {
                    space_repr: "ZariskiSpecR".to_string(),
                },
            },
            Metadata::from_semantic("scheme_construction.spec_functor")
                .with("method", "topological_sheaf_ansatz_proposal")
                .with("assumption_tag", "noetherian_ring"), // Pure hypothesis tagged correctly.
        )]
    }
}

pub struct CommutativeAlgebraEngine {
    pub generators: Vec<
        Box<dyn CandidateGenerator<AlgebraicStructuralState, Candidate<SchemeConstructionState>>>,
    >,
}

impl SearchEngine<AlgebraicStructuralState, Candidate<SchemeConstructionState>>
    for CommutativeAlgebraEngine
{
    fn expand(&self, state: &AlgebraicStructuralState) -> Vec<Candidate<SchemeConstructionState>> {
        let mut c = Vec::new();
        for g in &self.generators {
            c.extend(g.generate(state));
        }
        c
    }
}
