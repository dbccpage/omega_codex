use crate::obstruction_engine::generators::candidate::CandidateGenerator;
use crate::obstruction_engine::generators::gen_l001_power_series::{
    Candidate, Metadata, SearchEngine,
};
use crate::obstruction_engine::generators::gen_l022_manifolds::ManifoldAtlasState;

#[derive(Debug, Clone)]
pub struct GeometryState {
    pub origin_manifold: ManifoldAtlasState,
    pub connection_repr: String,
}

#[derive(Debug, Clone)]
pub struct GeodesicProposalState {
    pub origin_geometry: GeometryState,
    pub endpoint_repr: String,
    pub single_step_discretization: f64,
}

// 1. GeodesicStepProposalGenerator
#[derive(Debug, Clone)]
pub struct GeodesicStepProposalGenerator {
    pub step_size: f64,
}

impl CandidateGenerator<GeometryState, Candidate<GeodesicProposalState>>
    for GeodesicStepProposalGenerator
{
    fn generate(&self, state: &GeometryState) -> Vec<Candidate<GeodesicProposalState>> {
        vec![Candidate::new(
            GeodesicProposalState {
                origin_geometry: state.clone(),
                endpoint_repr: format!("GeodesicDeltaEndpoint({})", state.connection_repr),
                single_step_discretization: self.step_size,
            },
            Metadata::from_semantic("connection_operator.geodesic_equation")
                .with("method", "single_step_geodesic_proposal")
                .with_f64("geodesic_residual", f64::MAX) // Safely reported purely as a diagnostic observer metric
                .with("assumption_log", "connection_is_symmetric"),
        )]
    }
}

pub struct DifferentialGeometryEngine {
    pub generators:
        Vec<Box<dyn CandidateGenerator<GeometryState, Candidate<GeodesicProposalState>>>>,
}

impl SearchEngine<GeometryState, Candidate<GeodesicProposalState>> for DifferentialGeometryEngine {
    fn expand(&self, state: &GeometryState) -> Vec<Candidate<GeodesicProposalState>> {
        let mut c = Vec::new();
        for g in &self.generators {
            c.extend(g.generate(state));
        }
        c
    }
}
