use crate::obstruction_engine::generators::candidate::CandidateGenerator;
use crate::obstruction_engine::generators::gen_l001_power_series::{
    Candidate, Metadata, SearchEngine,
};

#[derive(Debug, Clone)]
pub struct VectorFieldState {
    pub field_repr: String,
    pub dimension: usize,
}

#[derive(Debug, Clone)]
pub struct MultivariableTransformState {
    pub origin_state: VectorFieldState,
    pub transformed_repr: String,
}

// 1. StokesTransformGenerator
#[derive(Debug, Clone)]
pub struct StokesTransformGenerator;

impl CandidateGenerator<VectorFieldState, Candidate<MultivariableTransformState>>
    for StokesTransformGenerator
{
    fn generate(&self, state: &VectorFieldState) -> Vec<Candidate<MultivariableTransformState>> {
        vec![Candidate::new(
            MultivariableTransformState {
                origin_state: state.clone(),
                transformed_repr: format!("BoundaryIntegral({})", state.field_repr),
            },
            Metadata::from_semantic("generator.stokes_transform")
                .with("method", "stokes_theorem_mapping")
                .with_bool("topological_equivalence_assumed", true), // Metadata merely asserts transformation intent, not verification gating.
        )]
    }
}

pub struct MultivariableEngine {
    pub generators:
        Vec<Box<dyn CandidateGenerator<VectorFieldState, Candidate<MultivariableTransformState>>>>,
}

impl SearchEngine<VectorFieldState, Candidate<MultivariableTransformState>>
    for MultivariableEngine
{
    fn expand(&self, state: &VectorFieldState) -> Vec<Candidate<MultivariableTransformState>> {
        let mut c = Vec::new();
        for g in &self.generators {
            c.extend(g.generate(state));
        }
        c
    }
}
