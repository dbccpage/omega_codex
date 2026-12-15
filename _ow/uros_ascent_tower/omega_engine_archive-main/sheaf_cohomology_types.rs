use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SheafCohomologyResult {
    pub c0_dim: usize,
    pub c1_dim: usize,
    pub h0_dim: usize,
    pub has_obstruction: bool,
    pub singular_values: Vec<f64>,
}
