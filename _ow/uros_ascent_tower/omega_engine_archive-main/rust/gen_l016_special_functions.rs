use crate::obstruction_engine::generators::candidate::CandidateGenerator;
use crate::obstruction_engine::generators::gen_l001_power_series::{
    Candidate, Metadata, SearchEngine,
};
use crate::obstruction_engine::generators::gen_l006_asymptotics::AnalyticFunction;

#[derive(Debug, Clone)]
pub struct SpecialFunctionState {
    pub origin_state: AnalyticFunction,
    pub representation: String,
    pub branch_choice: Option<String>,
}

// 1. GammaFunctionGenerator
#[derive(Debug, Clone)]
pub struct GammaFunctionGenerator;

impl CandidateGenerator<AnalyticFunction, Candidate<SpecialFunctionState>>
    for GammaFunctionGenerator
{
    fn generate(&self, state: &AnalyticFunction) -> Vec<Candidate<SpecialFunctionState>> {
        // Enumerate branch variants safely mapping metadata exclusively rather than silently reducing.
        vec![
            Candidate::new(
                SpecialFunctionState {
                    origin_state: state.clone(),
                    representation: format!("Gamma({})", state.expression),
                    branch_choice: Some("principal".to_string()),
                },
                Metadata::from_semantic("analytic_continuation.gamma_function")
                    .with("method", "gamma_analytic_continuation")
                    .with("branch_choice", "principal")
                    .with_bool("branch_cut_warning", true),
            ),
            Candidate::new(
                SpecialFunctionState {
                    origin_state: state.clone(),
                    representation: format!("LogGamma({})", state.expression),
                    branch_choice: Some("k=1_branch".to_string()),
                },
                Metadata::from_semantic("analytic_continuation.gamma_function")
                    .with("method", "gamma_analytic_continuation")
                    .with("branch_choice", "k_1")
                    .with_bool("branch_cut_warning", true),
            ),
        ]
    }
}

pub struct SpecialFunctionsEngine {
    pub generators:
        Vec<Box<dyn CandidateGenerator<AnalyticFunction, Candidate<SpecialFunctionState>>>>,
}

impl SearchEngine<AnalyticFunction, Candidate<SpecialFunctionState>> for SpecialFunctionsEngine {
    fn expand(&self, state: &AnalyticFunction) -> Vec<Candidate<SpecialFunctionState>> {
        let mut c = Vec::new();
        for g in &self.generators {
            c.extend(g.generate(state));
        }
        c
    }
}
