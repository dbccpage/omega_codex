use crate::obstruction_engine::generators::candidate::CandidateGenerator;
use crate::obstruction_engine::generators::gen_l001_power_series::{
    Candidate, Metadata, SearchEngine,
};
use crate::obstruction_engine::generators::gen_l024_riemannian_geometry::MetricGeometryState;

#[derive(Debug, Clone)]
pub struct PhysicsEquationState {
    pub origin_metric: MetricGeometryState,
    pub equation_repr: String,
}

// 1. EinsteinTensorConstructionGenerator
#[derive(Debug, Clone)]
pub struct EinsteinTensorConstructionGenerator;

impl CandidateGenerator<MetricGeometryState, Candidate<PhysicsEquationState>>
    for EinsteinTensorConstructionGenerator
{
    fn generate(&self, state: &MetricGeometryState) -> Vec<Candidate<PhysicsEquationState>> {
        vec![Candidate::new(
            PhysicsEquationState {
                origin_metric: state.clone(),
                equation_repr: "EinsteinFieldEquation(G_uv = 8pi T_uv)".to_string(),
            },
            Metadata::from_semantic("field_equation_proposal.einstein_tensor")
                .with("method", "equation_form_ansatz")
                .with("assumption", "lorentzian_metric")
                .with_bool("assumption_satisfied", false), // Allows the engine downstream logic to enforce realities cleanly
        )]
    }
}

// 2. SchwarzschildAnsatzGenerator
#[derive(Debug, Clone)]
pub struct SchwarzschildAnsatzGenerator;

impl CandidateGenerator<MetricGeometryState, Candidate<PhysicsEquationState>>
    for SchwarzschildAnsatzGenerator
{
    fn generate(&self, state: &MetricGeometryState) -> Vec<Candidate<PhysicsEquationState>> {
        vec![Candidate::new(
            PhysicsEquationState {
                origin_metric: state.clone(),
                equation_repr: "SchwarzschildMetricAnsatz".to_string(),
            },
            Metadata::from_semantic("field_equation_proposal.schwarzschild")
                .with("method", "solution_ansatz_generator")
                .with_bool("event_horizon_warning", true),
        )]
    }
}

// 3. CausalStructureGenerator
#[derive(Debug, Clone)]
pub struct CausalStructureGenerator;

impl CandidateGenerator<MetricGeometryState, Candidate<PhysicsEquationState>>
    for CausalStructureGenerator
{
    fn generate(&self, state: &MetricGeometryState) -> Vec<Candidate<PhysicsEquationState>> {
        vec![Candidate::new(
            PhysicsEquationState {
                origin_metric: state.clone(),
                equation_repr: "PenroseDiagramMapping".to_string(),
            },
            Metadata::from_semantic("field_equation_proposal.penrose_diagram")
                .with("method", "causal_structure_transform")
                .with("annotates_causal_structure", "asymptotic_flatness"),
        )]
    }
}

pub struct GeneralRelativityEngine {
    pub generators:
        Vec<Box<dyn CandidateGenerator<MetricGeometryState, Candidate<PhysicsEquationState>>>>,
}

impl SearchEngine<MetricGeometryState, Candidate<PhysicsEquationState>>
    for GeneralRelativityEngine
{
    fn expand(&self, state: &MetricGeometryState) -> Vec<Candidate<PhysicsEquationState>> {
        let mut c = Vec::new();
        for g in &self.generators {
            c.extend(g.generate(state));
        }
        c
    }
}
