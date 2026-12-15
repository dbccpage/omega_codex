
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct GrassmannianPoint {
    pub k: usize,
    pub n: usize,
    pub volume: u64,
}

impl GrassmannianPoint {
    pub fn new(k: usize, n: usize) -> Self {
        Self { k, n, volume: 1 } // Base projective volume
    }

    pub fn compute_positive_geometry(&self) -> f64 {
        (self.k * self.n) as f64 * 3.14159
    }
}

pub trait PositiveGeometry {
    fn extract_volume(&self) -> f64;
}

impl PositiveGeometry for GrassmannianPoint {
    fn extract_volume(&self) -> f64 {
        self.compute_positive_geometry()
    }
}
