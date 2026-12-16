use crate::obstruction_engine::generators::candidate::CandidateGenerator;
use crate::obstruction_engine::generators::gen_l001_power_series::{
    Candidate, Metadata, SearchEngine,
};

#[derive(Debug, Clone)]
pub struct AnalysisSequenceState {
    pub expression: String,
}

#[derive(Debug, Clone)]
pub struct RatioGrowthEstimatorGenerator;

impl CandidateGenerator<AnalysisSequenceState, Candidate<AnalysisSequenceState>>
    for RatioGrowthEstimatorGenerator
{
    fn generate(&self, state: &AnalysisSequenceState) -> Vec<Candidate<AnalysisSequenceState>> {
        vec![Candidate::new(
            AnalysisSequenceState {
                expression: format!("RatioLimit({})", state.expression),
            },
            Metadata::from_semantic("convergence_test.ratio_growth_estimator")
                .with("method", "growth_vector_candidate")
                .with("annotates_growth_behavior", "convergent_proposal"),
        )]
    }
}

pub struct RealAnalysisEngine {
    pub generators:
        Vec<Box<dyn CandidateGenerator<AnalysisSequenceState, Candidate<AnalysisSequenceState>>>>,
}

impl SearchEngine<AnalysisSequenceState, Candidate<AnalysisSequenceState>> for RealAnalysisEngine {
    fn expand(&self, state: &AnalysisSequenceState) -> Vec<Candidate<AnalysisSequenceState>> {
        let mut c = Vec::new();
        for g in &self.generators {
            c.extend(g.generate(state));
        }
        c
    }
}
