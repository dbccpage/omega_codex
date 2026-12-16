use crate::obstruction_engine::generators::candidate::CandidateGenerator;
use crate::obstruction_engine::generators::gen_l001_power_series::{
    Candidate, Metadata, SearchEngine,
};

#[derive(Debug, Clone)]
pub struct DifferentialEquationState {
    pub equation_repr: String,
    pub initial_conditions: Vec<f64>,
}

#[derive(Debug, Clone)]
pub struct IntegrationStepState {
    pub origin_state: DifferentialEquationState,
    pub next_value: Vec<f64>,
    pub step_taken: f64,
}

// 1. SingleStepRKProposalGenerator
#[derive(Debug, Clone)]
pub struct SingleStepRKProposalGenerator {
    pub proposed_step_size: f64,
}

impl CandidateGenerator<DifferentialEquationState, Candidate<IntegrationStepState>>
    for SingleStepRKProposalGenerator
{
    fn generate(&self, state: &DifferentialEquationState) -> Vec<Candidate<IntegrationStepState>> {
        // Output proposed forward vector safely without evaluating bounds algorithms
        vec![Candidate::new(
            IntegrationStepState {
                origin_state: state.clone(),
                next_value: state.initial_conditions.clone(),
                step_taken: self.proposed_step_size,
            },
            Metadata::from_semantic("discretization_scheme.runge_kutta")
                .with("method", "rk45_single_step_proposal")
                .with_f64("estimated_error", f64::MAX) // Estimates without pruning
                .with_f64("step_size", self.proposed_step_size)
                .with("stability_flag", "stable"),
        )]
    }
}

// 2. DiscretizationTransformGenerator
#[derive(Debug, Clone)]
pub struct DiscretizationTransformGenerator;

impl CandidateGenerator<DifferentialEquationState, Candidate<IntegrationStepState>>
    for DiscretizationTransformGenerator
{
    fn generate(&self, state: &DifferentialEquationState) -> Vec<Candidate<IntegrationStepState>> {
        vec![Candidate::new(
            IntegrationStepState {
                origin_state: state.clone(),
                next_value: vec![],
                step_taken: 0.0,
            },
            Metadata::from_semantic("discretization_scheme.finite_element_method")
                .with("method", "mesh_transform_operator"),
        )]
    }
}

pub struct NumericalMethodsEngine {
    pub generators: Vec<
        Box<dyn CandidateGenerator<DifferentialEquationState, Candidate<IntegrationStepState>>>,
    >,
}

impl SearchEngine<DifferentialEquationState, Candidate<IntegrationStepState>>
    for NumericalMethodsEngine
{
    fn expand(&self, state: &DifferentialEquationState) -> Vec<Candidate<IntegrationStepState>> {
        let mut c = Vec::new();
        for g in &self.generators {
            c.extend(g.generate(state));
        }
        c
    }
}
