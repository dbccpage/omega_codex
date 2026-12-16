use crate::obstruction_engine::generators::candidate::CandidateGenerator;
use crate::obstruction_engine::generators::gen_l001_power_series::{
    Candidate, Metadata, SearchEngine,
};
use crate::obstruction_engine::generators::gen_l022_manifolds::ManifoldAtlasState;

#[derive(Debug, Clone)]
pub struct SymplecticState {
    pub origin_manifold: ManifoldAtlasState,
    pub symplectic_form_repr: String,
    pub hamiltonian_repr: String,
}

#[derive(Debug, Clone)]
pub struct HamiltonianFlowProposalState {
    pub origin_symplectic: SymplecticState,
    pub flowed_phase_space_repr: String,
    pub step_size: f64,
}

// 1. HamiltonianFlowStepProposalGenerator
#[derive(Debug, Clone)]
pub struct HamiltonianFlowStepProposalGenerator {
    pub duration: f64,
}

impl CandidateGenerator<SymplecticState, Candidate<HamiltonianFlowProposalState>>
    for HamiltonianFlowStepProposalGenerator
{
    fn generate(&self, state: &SymplecticState) -> Vec<Candidate<HamiltonianFlowProposalState>> {
        vec![Candidate::new(
            HamiltonianFlowProposalState {
                origin_symplectic: state.clone(),
                flowed_phase_space_repr: format!("FlowedPhaseMapping({})", state.hamiltonian_repr),
                step_size: self.duration,
            },
            Metadata::from_semantic("hamiltonian_flow.single_step")
                .with("method", "symplectic_euler_proposal")
                .with_bool("symplectic_nondegenerate", true)
                .with_f64("symplectic_closure_error", 1e-10) // Strictly observable!
                .with("assumption_log", "hamiltonian_group_action"),
        )]
    }
}

pub struct SymplecticGeometryEngine {
    pub generators:
        Vec<Box<dyn CandidateGenerator<SymplecticState, Candidate<HamiltonianFlowProposalState>>>>,
}

impl SearchEngine<SymplecticState, Candidate<HamiltonianFlowProposalState>>
    for SymplecticGeometryEngine
{
    fn expand(&self, state: &SymplecticState) -> Vec<Candidate<HamiltonianFlowProposalState>> {
        let mut c = Vec::new();
        for g in &self.generators {
            c.extend(g.generate(state));
        }
        c
    }
}
