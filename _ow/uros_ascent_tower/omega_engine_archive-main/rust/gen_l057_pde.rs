use crate::obstruction_engine::generators::candidate::CandidateGenerator;
use crate::obstruction_engine::generators::gen_l001_power_series::{
    Candidate, Metadata, SearchEngine,
};

#[derive(Debug, Clone)]
pub struct PdeState {
    pub equation_repr: String,
}

#[derive(Debug, Clone)]
pub struct FundamentalSolutionState {
    pub origin_state: PdeState,
    pub fundamental_solution_repr: String,
}

// 1. HeatKernelTransformGenerator
#[derive(Debug, Clone)]
pub struct HeatKernelTransformGenerator;

impl CandidateGenerator<PdeState, Candidate<FundamentalSolutionState>>
    for HeatKernelTransformGenerator
{
    fn generate(&self, state: &PdeState) -> Vec<Candidate<FundamentalSolutionState>> {
        vec![Candidate::new(
            FundamentalSolutionState {
                origin_state: state.clone(),
                fundamental_solution_repr: format!("HeatKernelState({})", state.equation_repr),
            },
            Metadata::from_semantic("evolution_operator.heat_kernel")
                .with("method", "fundamental_solution_proposal")
                .with("status", "candidate_generated_no_evolution"), // Excludes internal iterative evolution loops for safety.
        )]
    }
}

pub struct PdeEngine {
    pub generators: Vec<Box<dyn CandidateGenerator<PdeState, Candidate<FundamentalSolutionState>>>>,
}

impl SearchEngine<PdeState, Candidate<FundamentalSolutionState>> for PdeEngine {
    fn expand(&self, state: &PdeState) -> Vec<Candidate<FundamentalSolutionState>> {
        let mut c = Vec::new();
        for g in &self.generators {
            c.extend(g.generate(state));
        }
        c
    }
}
