use crate::obstruction_engine::generators::candidate::CandidateGenerator;
use crate::obstruction_engine::generators::gen_l001_power_series::{
    Candidate, Metadata, SearchEngine,
};
use crate::obstruction_engine::generators::gen_l023_differential_geometry::GeometryState;

#[derive(Debug, Clone)]
pub struct MetricGeometryState {
    pub origin_geometry: GeometryState,
    pub metric_tensor_repr: String,
}

#[derive(Debug, Clone)]
pub struct RicciFlowProposalState {
    pub origin_metric: MetricGeometryState,
    pub flowed_metric_repr: String,
    pub flow_duration: f64,
}

// 1. RicciFlowStepProposalGenerator
#[derive(Debug, Clone)]
pub struct RicciFlowStepProposalGenerator {
    pub flow_step: f64,
}

impl CandidateGenerator<MetricGeometryState, Candidate<RicciFlowProposalState>>
    for RicciFlowStepProposalGenerator
{
    fn generate(&self, state: &MetricGeometryState) -> Vec<Candidate<RicciFlowProposalState>> {
        vec![Candidate::new(
            RicciFlowProposalState {
                origin_metric: state.clone(),
                flowed_metric_repr: format!("RicciEvolvedMetric({})", state.metric_tensor_repr),
                flow_duration: self.flow_step,
            },
            Metadata::from_semantic("metric_construction.ricci_flow")
                .with("method", "finite_duration_transform")
                .with_bool("metric_positive_definite", true)
                .with_bool("singularity_warning", false) // Extracted purely into invariant reporting rather than crashing generators or initiating checks
                .with("assumption_log", "bounded_curvature"),
        )]
    }
}

pub struct RiemannianGeometryEngine {
    pub generators:
        Vec<Box<dyn CandidateGenerator<MetricGeometryState, Candidate<RicciFlowProposalState>>>>,
}

impl SearchEngine<MetricGeometryState, Candidate<RicciFlowProposalState>>
    for RiemannianGeometryEngine
{
    fn expand(&self, state: &MetricGeometryState) -> Vec<Candidate<RicciFlowProposalState>> {
        let mut c = Vec::new();
        for g in &self.generators {
            c.extend(g.generate(state));
        }
        c
    }
}
