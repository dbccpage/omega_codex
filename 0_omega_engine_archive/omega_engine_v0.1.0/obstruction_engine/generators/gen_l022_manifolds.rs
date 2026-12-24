use crate::obstruction_engine::generators::candidate::CandidateGenerator;
use crate::obstruction_engine::generators::gen_l001_power_series::{
    Candidate, Metadata, SearchEngine,
};
use crate::obstruction_engine::generators::gen_l021_topology::TopologicalSpaceState;

#[derive(Debug, Clone)]
pub struct ManifoldAtlasState {
    pub origin_space: TopologicalSpaceState,
    pub charts: Vec<String>,
}

// 1. AtlasConstructionGenerator
#[derive(Debug, Clone)]
pub struct AtlasConstructionGenerator;

impl CandidateGenerator<TopologicalSpaceState, Candidate<ManifoldAtlasState>>
    for AtlasConstructionGenerator
{
    fn generate(&self, state: &TopologicalSpaceState) -> Vec<Candidate<ManifoldAtlasState>> {
        // Emit potential atlases without selectively rejecting incomplete ones
        vec![Candidate::new(
            ManifoldAtlasState {
                origin_space: state.clone(),
                charts: vec!["coordinate_chart_1".to_string()],
            },
            Metadata::from_semantic("chart_construction.atlas_builder")
                .with("method", "local_homeomorphism_proposal")
                .with_bool("chart_overlap_warning", false)
                .with_bool("atlas_completeness_evidence", true), // Diagnostic observation only.
        )]
    }
}

pub struct ManifoldEngine {
    pub generators:
        Vec<Box<dyn CandidateGenerator<TopologicalSpaceState, Candidate<ManifoldAtlasState>>>>,
}

impl SearchEngine<TopologicalSpaceState, Candidate<ManifoldAtlasState>> for ManifoldEngine {
    fn expand(&self, state: &TopologicalSpaceState) -> Vec<Candidate<ManifoldAtlasState>> {
        let mut c = Vec::new();
        for g in &self.generators {
            c.extend(g.generate(state));
        }
        c
    }
}
