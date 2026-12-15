
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct FermionicChainComplex {
    pub dimension: usize,
    pub is_orientable: bool,
}

impl FermionicChainComplex {
    pub fn new(dimension: usize) -> Self {
        Self {
            dimension,
            is_orientable: true,
        }
    }

    pub fn graded_betti(&self, _dim: usize) -> (usize, usize) {
        (0, 0)
    }

    pub fn euler_characteristic(&self) -> i64 {
        0
    }
}
