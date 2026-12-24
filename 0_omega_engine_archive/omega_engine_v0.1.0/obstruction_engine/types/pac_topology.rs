use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct EpsilonCoveringNet {
    pub covering_radius_epsilon: f64,
    pub space_dimension: usize,
    pub max_diameter: f64,
}

impl EpsilonCoveringNet {
    pub fn new(epsilon: f64, dim: usize, diam: f64) -> Self {
        Self {
            covering_radius_epsilon: epsilon,
            space_dimension: dim,
            max_diameter: diam,
        }
    }
}
