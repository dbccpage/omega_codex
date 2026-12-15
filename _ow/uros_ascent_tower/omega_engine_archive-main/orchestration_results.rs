use serde::{Deserialize, Serialize};
use crate::obstruction_engine::types::sign_graph_types::SignFreeDomain;

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq)]
pub struct GaugeOptimization {
    pub tv_initial: f64,
    pub tv_best: f64,
    pub reduction_fraction: f64,
    pub diagnostic: String,
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq)]
pub enum Ring2Recommendation {
    RunQmc,
    RunQmcOptimized,
    Escalate,
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq)]
pub struct Ring2Result {
    pub recommendation: Ring2Recommendation,
    pub optimization: GaugeOptimization,
    pub optimized_signs: Vec<bool>,
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq)]
pub struct DomainDecomposition {
    pub sign_free_domains: Vec<SignFreeDomain>,
    pub sign_free_fraction: f64,
    pub n_boundary_vertices: usize,
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq)]
pub struct FrustratedRegion {
    pub vertices: Vec<usize>,
    pub edge_indices: Vec<usize>,
    pub volume_fraction: f64,
    pub n_frustrated_cycles: usize,
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq)]
pub struct TransportSummary {
    pub defect_density_before: f64,
    pub defect_density_after: f64,
    pub transport_cost: f64,
    pub n_moves: usize,
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq)]
pub struct Ring3Result {
    pub frustrated_region: FrustratedRegion,
    pub decomposition: DomainDecomposition,
    pub transport: TransportSummary,
    pub boundary_sign_estimate: f64,
    pub diagnostic: String,
}
