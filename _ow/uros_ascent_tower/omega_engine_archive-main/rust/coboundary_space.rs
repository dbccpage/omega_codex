//! Coboundary space Im(d₀) ⊆ C¹.
//!
//! Pure algebraic object.
//! Contains no metrics, no decision logic, no descent behavior.

use crate::obstruction_engine::types::gf2::CochainVector;
use serde::{Deserialize, Serialize};

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct CoboundarySpace {
    pub dimension: usize,
    pub basis: Vec<CochainVector>,
}

impl CoboundarySpace {
    pub fn new(dimension: usize, basis: Vec<CochainVector>) -> Self {
        Self { dimension, basis }
    }
}
