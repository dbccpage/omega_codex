use crate::obstruction_engine::contracts::base_contracts::kinds::BaseType;
use crate::obstruction_engine::contracts::base_contracts::sealed::Sealed;
use crate::obstruction_engine::types::finite_poset_graph::FinitePosetGraph;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
pub enum DiscreteFieldError {
    #[error("vertex field dimension mismatch: expected {expected}, got {got}")]
    VertexDimensionMismatch { expected: usize, got: usize },
    #[error("edge field dimension mismatch: expected {expected}, got {got}")]
    EdgeDimensionMismatch { expected: usize, got: usize },
    #[error("field contains non-finite value at index {index}")]
    NonFiniteValue { index: usize },
}

/// Defines a vector scalar field positioned geometrically upon the vertices ($C^0$) of a poseted graph.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct DiscreteVertexField {
    pub graph: FinitePosetGraph,
    pub values: Vec<f64>,
}
impl Sealed for DiscreteVertexField {}
impl BaseType for DiscreteVertexField {
    fn schema() -> &'static crate::obstruction_engine::contracts::base_contracts::kinds::SchemaRef {
        static STUB_SCHEMA: crate::obstruction_engine::contracts::base_contracts::kinds::SchemaRef = crate::obstruction_engine::contracts::base_contracts::kinds::SchemaRef("STUB_SCHEMA");
        &STUB_SCHEMA
    }
    fn validate(&self) -> Result<crate::obstruction_engine::contracts::base_contracts::kinds::ValidationWitness, crate::obstruction_engine::contracts::base_contracts::kinds::ValidationViolation> {
        Ok(crate::obstruction_engine::contracts::base_contracts::kinds::ValidationWitness { validation_id: "default_stub" })
    }
}

/// Defines a vector difference field positioned geometrically upon the edges ($C^1$) of a poseted graph.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct DiscreteEdgeField {
    pub graph: FinitePosetGraph,
    pub values: Vec<f64>,
}
impl Sealed for DiscreteEdgeField {}
impl BaseType for DiscreteEdgeField {
    fn schema() -> &'static crate::obstruction_engine::contracts::base_contracts::kinds::SchemaRef {
        static STUB_SCHEMA: crate::obstruction_engine::contracts::base_contracts::kinds::SchemaRef = crate::obstruction_engine::contracts::base_contracts::kinds::SchemaRef("STUB_SCHEMA");
        &STUB_SCHEMA
    }
    fn validate(&self) -> Result<crate::obstruction_engine::contracts::base_contracts::kinds::ValidationWitness, crate::obstruction_engine::contracts::base_contracts::kinds::ValidationViolation> {
        Ok(crate::obstruction_engine::contracts::base_contracts::kinds::ValidationWitness { validation_id: "default_stub" })
    }
}

fn validate_values(values: &[f64]) -> Result<(), DiscreteFieldError> {
    if let Some((index, _)) = values
        .iter()
        .enumerate()
        .find(|(_, value)| !value.is_finite())
    {
        return Err(DiscreteFieldError::NonFiniteValue { index });
    }
    Ok(())
}

impl DiscreteVertexField {
    pub fn new(graph: FinitePosetGraph, values: Vec<f64>) -> Result<Self, DiscreteFieldError> {
        validate_values(&values)?;
        let expected = graph.num_nodes();
        if values.len() != expected {
            return Err(DiscreteFieldError::VertexDimensionMismatch {
                expected,
                got: values.len(),
            });
        }
        Ok(Self { graph, values })
    }

    pub fn dimension(&self) -> usize {
        self.values.len()
    }
}

impl DiscreteEdgeField {
    pub fn new(graph: FinitePosetGraph, values: Vec<f64>) -> Result<Self, DiscreteFieldError> {
        validate_values(&values)?;
        let expected = graph.num_edges();
        if values.len() != expected {
            return Err(DiscreteFieldError::EdgeDimensionMismatch {
                expected,
                got: values.len(),
            });
        }
        Ok(Self { graph, values })
    }

    pub fn dimension(&self) -> usize {
        self.values.len()
    }
}
