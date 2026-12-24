use crate::obstruction_engine::generators::candidate::CandidateGenerator;
use crate::obstruction_engine::generators::gen_l001_power_series::{
    Candidate, Metadata, SearchEngine,
};
use crate::obstruction_engine::generators::gen_l022_manifolds::ManifoldAtlasState;

#[derive(Debug, Clone)]
pub struct CobordismState {
    pub origin_manifold: ManifoldAtlasState,
    pub classification_repr: String,
}

// 1. MorseFunctionGenerator
#[derive(Debug, Clone)]
pub struct MorseFunctionGenerator;

impl CandidateGenerator<ManifoldAtlasState, Candidate<CobordismState>> for MorseFunctionGenerator {
    fn generate(&self, state: &ManifoldAtlasState) -> Vec<Candidate<CobordismState>> {
        vec![Candidate::new(
            CobordismState {
                origin_manifold: state.clone(),
                classification_repr: "MorseFunctionCandidate".to_string(),
            },
            Metadata::from_semantic("cobordism_invariant.morse_function")
                .with("method", "critical_point_evaluation_proposal")
                .with_usize("critical_point_count", 0), // Merely observer tags instead of gating mechanisms.
        )]
    }
}

pub struct DifferentialTopologyEngine {
    pub generators: Vec<Box<dyn CandidateGenerator<ManifoldAtlasState, Candidate<CobordismState>>>>,
}

impl SearchEngine<ManifoldAtlasState, Candidate<CobordismState>> for DifferentialTopologyEngine {
    fn expand(&self, state: &ManifoldAtlasState) -> Vec<Candidate<CobordismState>> {
        let mut c = Vec::new();
        for g in &self.generators {
            c.extend(g.generate(state));
        }
        c
    }
}
