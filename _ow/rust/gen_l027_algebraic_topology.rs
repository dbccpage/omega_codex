use crate::obstruction_engine::generators::candidate::CandidateGenerator;
use crate::obstruction_engine::generators::gen_l001_power_series::{
    Candidate, Metadata, SearchEngine,
};
use crate::obstruction_engine::generators::gen_l021_topology::TopologicalSpaceState;

#[derive(Debug, Clone)]
pub struct InvariantTaggedSpace {
    pub origin_space: TopologicalSpaceState,
    pub invariant_repr: String,
}

// 1. FundamentalGroupGenerator
#[derive(Debug, Clone)]
pub struct FundamentalGroupGenerator;

impl CandidateGenerator<TopologicalSpaceState, Candidate<InvariantTaggedSpace>>
    for FundamentalGroupGenerator
{
    fn generate(&self, state: &TopologicalSpaceState) -> Vec<Candidate<InvariantTaggedSpace>> {
        vec![Candidate::new(
            InvariantTaggedSpace {
                origin_space: state.clone(),
                invariant_repr: "Pi1_Group_Representation".to_string(),
            },
            Metadata::from_semantic("homotopy_invariant.fundamental_group")
                .with("method", "homotopy_class_estimation"),
        )]
    }
}

pub struct AlgebraicTopologyEngine {
    pub generators:
        Vec<Box<dyn CandidateGenerator<TopologicalSpaceState, Candidate<InvariantTaggedSpace>>>>,
}

impl SearchEngine<TopologicalSpaceState, Candidate<InvariantTaggedSpace>>
    for AlgebraicTopologyEngine
{
    fn expand(&self, state: &TopologicalSpaceState) -> Vec<Candidate<InvariantTaggedSpace>> {
        let mut c = Vec::new();
        for g in &self.generators {
            c.extend(g.generate(state));
        }
        c
    }
}
