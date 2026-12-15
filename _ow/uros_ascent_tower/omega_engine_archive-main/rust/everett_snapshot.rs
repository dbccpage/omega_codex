use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq, Hash)]
pub struct ForgeId(pub String);

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq, Hash)]
pub struct BranchId(pub String);

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ForgeSnapshot {
    pub forge_id: ForgeId,
    pub purity: f64,
    pub entropy: f64,
    pub coboundary_tension: f64,
    pub sign_field: Vec<i8>,
    pub fragment_importances: Vec<f64>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct AmplificationResult {
    pub branches_explored: usize,
    pub coherent_branches: usize,
    pub best_branch: BranchCandidate,
    pub fully_coherent: bool,
    pub total_coherent_amplitude: f64,
    pub fallback_to_root: bool,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct BranchCandidate {
    pub branch_id: BranchId,
    pub amplitude: f64,
    pub h1_defect: usize,
    pub sign_field: Vec<i8>,
}
