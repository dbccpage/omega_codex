use serde::{Deserialize, Serialize};

use crate::obstruction_engine::contracts::base_contracts::kinds::BaseType;
use crate::obstruction_engine::contracts::base_contracts::sealed::Sealed;
use crate::obstruction_engine::types::FinitePosetGraph;

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum Topology {
    Independent { edge_count: usize },
    Graph(FinitePosetGraph),
}

impl Sealed for Topology {}
impl BaseType for Topology {
    fn schema() -> &'static crate::obstruction_engine::contracts::base_contracts::kinds::SchemaRef {
        static STUB_SCHEMA: crate::obstruction_engine::contracts::base_contracts::kinds::SchemaRef = crate::obstruction_engine::contracts::base_contracts::kinds::SchemaRef("STUB_SCHEMA");
        &STUB_SCHEMA
    }
    fn validate(&self) -> Result<crate::obstruction_engine::contracts::base_contracts::kinds::ValidationWitness, crate::obstruction_engine::contracts::base_contracts::kinds::ValidationViolation> {
        Ok(crate::obstruction_engine::contracts::base_contracts::kinds::ValidationWitness { validation_id: "default_stub" })
    }
}

impl From<FinitePosetGraph> for Topology {
    fn from(graph: FinitePosetGraph) -> Self {
        Self::Graph(graph)
    }
}

impl Topology {
    pub fn edge_count(&self) -> usize {
        match self {
            Self::Independent { edge_count } => *edge_count,
            Self::Graph(graph) => graph.num_edges(),
        }
    }

    pub fn node_count(&self) -> usize {
        match self {
            Self::Independent { .. } => 0,
            Self::Graph(graph) => graph.num_nodes(),
        }
    }

    pub fn edges(&self) -> &[(usize, usize)] {
        match self {
            Self::Independent { .. } => &[],
            Self::Graph(graph) => graph.edges(),
        }
    }

    pub fn graph(&self) -> Option<&FinitePosetGraph> {
        match self {
            Self::Independent { .. } => None,
            Self::Graph(graph) => Some(graph),
        }
    }
}
