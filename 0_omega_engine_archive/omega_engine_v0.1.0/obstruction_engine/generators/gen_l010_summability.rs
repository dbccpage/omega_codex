use crate::obstruction_engine::generators::candidate::CandidateGenerator;
use crate::obstruction_engine::generators::gen_l001_power_series::{
    Candidate, Metadata, SearchEngine, SeriesState,
};
use crate::obstruction_engine::generators::gen_l006_asymptotics::AnalyticFunction;

// Carrier models
#[derive(Debug, Clone)]
pub struct BorelSummationState {
    pub origin_series: SeriesState,
    pub borel_transform: AnalyticFunction,
    pub summed_value: Option<f64>,
}

// 1. BorelSummationGenerator
#[derive(Debug, Clone)]
pub struct BorelSummationGenerator;

impl CandidateGenerator<SeriesState, Candidate<BorelSummationState>> for BorelSummationGenerator {
    fn generate(&self, state: &SeriesState) -> Vec<Candidate<BorelSummationState>> {
        vec![Candidate::new(
            BorelSummationState {
                origin_series: state.clone(),
                borel_transform: AnalyticFunction {
                    expression: "Borel(t)".to_string(),
                },
                summed_value: None,
            },
            Metadata::from_semantic("dynamical_translation.borel_summation")
                .with("method", "borel_sum_integral")
                .with_bool("exponential_bound_validated", false),
        )]
    }
}

// 2. SummabilityEngine
pub struct SummabilityEngine {
    pub generators: Vec<Box<dyn CandidateGenerator<SeriesState, Candidate<BorelSummationState>>>>,
}

impl SearchEngine<SeriesState, Candidate<BorelSummationState>> for SummabilityEngine {
    fn expand(&self, state: &SeriesState) -> Vec<Candidate<BorelSummationState>> {
        let mut candidates = Vec::new();
        for gen in &self.generators {
            candidates.extend(gen.generate(state));
        }
        candidates
    }
}
