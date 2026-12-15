use crate::obstruction_engine::generators::candidate::CandidateGenerator;
use crate::obstruction_engine::generators::gen_l001_power_series::{
    Candidate, Metadata, SearchEngine,
};

#[derive(Debug, Clone)]
pub struct MeasureState {
    pub distribution_repr: String,
}

#[derive(Debug, Clone)]
pub struct ConditionalMeasureState {
    pub origin_state: MeasureState,
    pub conditional_repr: String,
}

// 1. ConditionalExpectationTransformGenerator
#[derive(Debug, Clone)]
pub struct ConditionalExpectationTransformGenerator;

impl CandidateGenerator<MeasureState, Candidate<ConditionalMeasureState>>
    for ConditionalExpectationTransformGenerator
{
    fn generate(&self, state: &MeasureState) -> Vec<Candidate<ConditionalMeasureState>> {
        vec![Candidate::new(
            ConditionalMeasureState {
                origin_state: state.clone(),
                conditional_repr: format!("ConditionedOnSigmaAlgebra({})", state.distribution_repr),
            },
            Metadata::from_semantic("measure_construction.conditional_expectation")
                .with("method", "conditioning_transform")
                .with_bool("mass_preserved_globally", true), // Acknowledges transformation bounds without directly filtering away density slices.
        )]
    }
}

pub struct MeasureTheoryEngine {
    pub generators:
        Vec<Box<dyn CandidateGenerator<MeasureState, Candidate<ConditionalMeasureState>>>>,
}

impl SearchEngine<MeasureState, Candidate<ConditionalMeasureState>> for MeasureTheoryEngine {
    fn expand(&self, state: &MeasureState) -> Vec<Candidate<ConditionalMeasureState>> {
        let mut c = Vec::new();
        for g in &self.generators {
            c.extend(g.generate(state));
        }
        c
    }
}
