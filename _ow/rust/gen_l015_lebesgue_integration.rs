use crate::obstruction_engine::generators::candidate::CandidateGenerator;
use crate::obstruction_engine::generators::gen_l001_power_series::{
    Candidate, Metadata, SearchEngine,
};

#[derive(Debug, Clone)]
pub struct MeasureSpaceState {
    pub sigma_algebra_repr: String,
}

#[derive(Debug, Clone)]
pub struct IntegrationTransformState {
    pub origin_space: MeasureSpaceState,
    pub integral_repr: String,
}

// 1. LebesgueMeasureGenerator
#[derive(Debug, Clone)]
pub struct LebesgueMeasureGenerator;

impl CandidateGenerator<MeasureSpaceState, Candidate<IntegrationTransformState>>
    for LebesgueMeasureGenerator
{
    fn generate(&self, state: &MeasureSpaceState) -> Vec<Candidate<IntegrationTransformState>> {
        vec![Candidate::new(
            IntegrationTransformState {
                origin_space: state.clone(),
                integral_repr: "LebesgueIntegralMapping".to_string(),
            },
            Metadata::from_semantic("measure_integral.lebesgue_measure")
                .with("method", "measurable_function_proposal"),
        )]
    }
}

pub struct LebesgueIntegrationEngine {
    pub generators:
        Vec<Box<dyn CandidateGenerator<MeasureSpaceState, Candidate<IntegrationTransformState>>>>,
}

impl SearchEngine<MeasureSpaceState, Candidate<IntegrationTransformState>>
    for LebesgueIntegrationEngine
{
    fn expand(&self, state: &MeasureSpaceState) -> Vec<Candidate<IntegrationTransformState>> {
        let mut c = Vec::new();
        for g in &self.generators {
            c.extend(g.generate(state));
        }
        c
    }
}
