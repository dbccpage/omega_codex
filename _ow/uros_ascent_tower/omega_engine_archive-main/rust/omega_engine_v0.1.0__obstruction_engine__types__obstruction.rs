use std::sync::Arc;

// Removed unused imports
use crate::obstruction_engine::contracts::base_contracts::kinds::BaseType;
use crate::obstruction_engine::contracts::base_contracts::sealed::Sealed;
use crate::obstruction_engine::types::Topology;

#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
pub enum ObstructionError {
    #[error("{0}")]
    DimensionMismatch(String),
    #[error("{0}")]
    NonFinite(String),
    #[error("{0}")]
    TopologyMismatch(String),
}

#[derive(Debug, Clone, PartialEq)]
pub struct Obstruction {
    topology: Arc<Topology>,
    delta: Vec<f64>,
}

impl Sealed for Obstruction {}
impl BaseType for Obstruction {
    fn schema() -> &'static crate::obstruction_engine::contracts::base_contracts::kinds::SchemaRef {
        static STUB_SCHEMA: crate::obstruction_engine::contracts::base_contracts::kinds::SchemaRef = crate::obstruction_engine::contracts::base_contracts::kinds::SchemaRef("STUB_SCHEMA");
        &STUB_SCHEMA
    }
    fn validate(&self) -> Result<crate::obstruction_engine::contracts::base_contracts::kinds::ValidationWitness, crate::obstruction_engine::contracts::base_contracts::kinds::ValidationViolation> {
        Ok(crate::obstruction_engine::contracts::base_contracts::kinds::ValidationWitness { validation_id: "default_stub" })
    }
}

impl Obstruction {
    pub fn new(topology: Topology, delta: Vec<f64>) -> Result<Self, ObstructionError> {
        if let Some((idx, _)) = delta
            .iter()
            .enumerate()
            .find(|(_, value)| !value.is_finite())
        {
            return Err(ObstructionError::NonFinite(format!(
                "delta[{idx}] must be finite"
            )));
        }

        let expected_dim = topology.edge_count();
        if delta.len() != expected_dim {
            return Err(ObstructionError::DimensionMismatch(format!(
                "obstruction dimension must match topology edge count: expected {expected_dim}, got {}",
                delta.len()
            )));
        }

        Ok(Self {
            topology: Arc::new(topology),
            delta,
        })
    }

    pub fn with_topology(
        graph: crate::obstruction_engine::types::FinitePosetGraph,
        delta: Vec<f64>,
    ) -> Result<Self, ObstructionError> {
        Self::new(Topology::Graph(graph), delta)
    }

    pub fn topology(&self) -> &Topology {
        &self.topology
    }

    pub fn delta(&self) -> &[f64] {
        &self.delta
    }

    pub fn with_delta(&self, delta: Vec<f64>) -> Result<Self, ObstructionError> {
        Self::new((*self.topology).clone(), delta)
    }

    pub fn dimension(&self) -> usize {
        self.delta.len()
    }
}
