use serde::{Deserialize, Serialize};
use std::hash::{Hash, Hasher};

pub use crate::obstruction_engine::types::node_id::NodeId;

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct CoinductiveSignature {
    pub dependency_graph_hash: u64,
    pub categorical_markers: Vec<String>,
    pub q_compression_ratio: u64,
    pub q_coboundary_norm: u64,
}

impl CoinductiveSignature {
    pub fn compute_hash(&self) -> u64 {
        let mut hasher = std::collections::hash_map::DefaultHasher::new();
        self.dependency_graph_hash.hash(&mut hasher);
        for marker in &self.categorical_markers {
            marker.hash(&mut hasher);
        }
        self.q_compression_ratio.hash(&mut hasher);
        self.q_coboundary_norm.hash(&mut hasher);
        hasher.finish()
    }
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct InertAmplitude(pub f64);

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct TowerState {
    pub state_id: String,
    pub signature: CoinductiveSignature,
    pub observable_behavior_hash: u64,
    pub depth: u32,
    pub amplitude_diagnostic: InertAmplitude,
}

impl TowerState {
    pub fn new(
        state_id: String,
        signature: CoinductiveSignature,
        depth: u32,
        amplitude_f64: f64,
    ) -> Self {
        let observable_behavior_hash = signature.compute_hash();
        Self {
            state_id,
            signature,
            observable_behavior_hash,
            depth,
            amplitude_diagnostic: InertAmplitude(amplitude_f64),
        }
    }

    pub fn compute_coinductive_hash(&self, futures: &[TowerState]) -> u64 {
        let mut hasher = std::collections::hash_map::DefaultHasher::new();
        self.state_id.hash(&mut hasher);
        self.signature.compute_hash().hash(&mut hasher);
        self.depth.hash(&mut hasher);
        self.observable_behavior_hash.hash(&mut hasher);
        for future in futures {
            future.observable_behavior_hash.hash(&mut hasher);
            future.signature.compute_hash().hash(&mut hasher);
        }
        hasher.finish()
    }
}

impl Hash for TowerState {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.observable_behavior_hash.hash(state);
    }
}
