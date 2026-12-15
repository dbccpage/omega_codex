use crate::obstruction_engine::generators::candidate::CandidateGenerator;
use crate::obstruction_engine::generators::gen_l001_power_series::{
    Candidate, Metadata, SearchEngine,
};
use crate::obstruction_engine::generators::gen_l022_manifolds::ManifoldAtlasState;

#[derive(Debug, Clone)]
pub struct BundleState {
    pub base_manifold: ManifoldAtlasState,
    pub bundle_repr: String,
}

// 1. PrincipalBundleConstructionGenerator
#[derive(Debug, Clone)]
pub struct PrincipalBundleConstructionGenerator;

impl CandidateGenerator<ManifoldAtlasState, Candidate<BundleState>>
    for PrincipalBundleConstructionGenerator
{
    fn generate(&self, state: &ManifoldAtlasState) -> Vec<Candidate<BundleState>> {
        vec![Candidate::new(
            BundleState {
                base_manifold: state.clone(),
                bundle_repr: "PrincipalGBundle".to_string(),
            },
            Metadata::from_semantic("bundle_construction.principal_bundle")
                .with("method", "generates_connection_candidates")
                .with("transition_function_consistency_log", "unverified"),
        )]
    }
}

pub struct FiberBundlesEngine {
    pub generators: Vec<Box<dyn CandidateGenerator<ManifoldAtlasState, Candidate<BundleState>>>>,
}

impl SearchEngine<ManifoldAtlasState, Candidate<BundleState>> for FiberBundlesEngine {
    fn expand(&self, state: &ManifoldAtlasState) -> Vec<Candidate<BundleState>> {
        let mut c = Vec::new();
        for g in &self.generators {
            c.extend(g.generate(state));
        }
        c
    }
}
