use crate::obstruction_engine::generators::candidate::CandidateGenerator;
use crate::obstruction_engine::generators::gen_l001_power_series::{
    Candidate, Metadata, SearchEngine,
};
use crate::obstruction_engine::generators::gen_l021_topology::TopologicalSpaceState;

#[derive(Debug, Clone)]
pub struct LocalEuclideanState {
    pub origin_space: TopologicalSpaceState,
    pub atlas_repr: String,
}

// 1. HomeomorphismProposalGenerator
#[derive(Debug, Clone)]
pub struct HomeomorphismProposalGenerator;

impl CandidateGenerator<TopologicalSpaceState, Candidate<LocalEuclideanState>>
    for HomeomorphismProposalGenerator
{
    fn generate(&self, state: &TopologicalSpaceState) -> Vec<Candidate<LocalEuclideanState>> {
        vec![Candidate::new(
            LocalEuclideanState {
                origin_space: state.clone(),
                atlas_repr: "HomeomorphicAtlasCandidate".to_string(),
            },
            Metadata::from_semantic("topological_atlas.homeomorphism_test")
                .with("method", "local_euclidean_candidate_generator"),
        )]
    }
}

pub struct TopologicalManifoldsEngine {
    pub generators:
        Vec<Box<dyn CandidateGenerator<TopologicalSpaceState, Candidate<LocalEuclideanState>>>>,
}

impl SearchEngine<TopologicalSpaceState, Candidate<LocalEuclideanState>>
    for TopologicalManifoldsEngine
{
    fn expand(&self, state: &TopologicalSpaceState) -> Vec<Candidate<LocalEuclideanState>> {
        let mut c = Vec::new();
        for g in &self.generators {
            c.extend(g.generate(state));
        }
        c
    }
}
