use serde::{Deserialize, Serialize};

use crate::obstruction_engine::types::gf2::CochainVector;

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct FrustrationIndex {
    pub index: usize,
    pub frustrated_edges: Vec<usize>,
    pub exact: bool,
}

#[derive(Clone, Debug, Serialize, Deserialize, PartialEq)]
pub enum SignClassification {
    SignFree,
    StoquasticByGauge {
        gauge: Vec<u8>,
    },
    TopologicallyFrustrated {
        frustration_index: usize,
        generators: Vec<CochainVector>,
        cohomology_class: Vec<u8>,
    },
}
