use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq)]
pub enum Filling {
    HalfFilled,
    Custom(String),
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq)]
pub struct HamiltonianDescriptor {
    pub n_sites: usize,
    pub adjacency: Vec<(usize, usize)>,
    pub edge_signs: Option<Vec<u8>>,
    pub filling: Filling,
    pub hopping: Option<Vec<f64>>,
    pub interaction_u: f64,
    pub has_spin_orbit: bool,
    pub name: String,
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq)]
pub struct SignFreeVerdict {
    pub is_sign_free: bool,
    pub explanation: String,
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq)]
pub struct SignedGraph {
    pub n_vertices: usize,
    pub edges: Vec<(usize, usize)>,
    pub signs: Vec<bool>,
    pub weights: Option<Vec<f64>>,
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq)]
pub struct SignFreeDomain {
    pub vertices: Vec<usize>,
}
