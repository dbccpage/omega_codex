use serde::{Deserialize, Serialize};

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct HodgeResult {
    pub harmonic: Vec<f64>,
    pub vertex_potential: Vec<f64>,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct HodgeDecomposition {
    pub exact: Vec<f64>,
    pub harmonic: Vec<f64>,
    pub vertex_potential: Vec<f64>,
}
