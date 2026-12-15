use crate::obstruction_engine::contracts::base_contracts::kinds::BaseType;
use crate::obstruction_engine::contracts::base_contracts::sealed::Sealed;

#[derive(Debug, Clone, PartialEq)]
pub struct CycleLiftResult {
    pub(crate) added_nodes: usize,
    pub(crate) added_edges: usize,
    pub(crate) removed_edges: usize,
    pub(crate) created_node_names: Vec<String>,
}

#[derive(Debug, Clone, PartialEq, thiserror::Error)]
pub enum CycleLiftResultError {
    #[error("added nodes cannot be zero")]
    ZeroAddedNodes,
    #[error("added edges cannot be zero")]
    ZeroAddedEdges,
    #[error("created node names length must match added nodes")]
    CreatedNodeNamesLengthMismatch,
}

impl CycleLiftResult {
    pub fn new(
        added_nodes: usize,
        added_edges: usize,
        removed_edges: usize,
        created_node_names: Vec<String>,
    ) -> Result<Self, CycleLiftResultError> {
        if added_nodes == 0 {
            return Err(CycleLiftResultError::ZeroAddedNodes);
        }
        if added_edges == 0 {
            return Err(CycleLiftResultError::ZeroAddedEdges);
        }
        if created_node_names.len() != added_nodes {
            return Err(CycleLiftResultError::CreatedNodeNamesLengthMismatch);
        }

        Ok(Self {
            added_nodes,
            added_edges,
            removed_edges,
            created_node_names,
        })
    }

    pub fn added_nodes(&self) -> usize {
        self.added_nodes
    }
    pub fn added_edges(&self) -> usize {
        self.added_edges
    }
    pub fn removed_edges(&self) -> usize {
        self.removed_edges
    }
    pub fn created_node_names(&self) -> &[String] {
        &self.created_node_names
    }
}

impl Sealed for CycleLiftResult {}
impl BaseType for CycleLiftResult {
    fn schema() -> &'static crate::obstruction_engine::contracts::base_contracts::kinds::SchemaRef {
        static STUB_SCHEMA: crate::obstruction_engine::contracts::base_contracts::kinds::SchemaRef = crate::obstruction_engine::contracts::base_contracts::kinds::SchemaRef("STUB_SCHEMA");
        &STUB_SCHEMA
    }
    fn validate(&self) -> Result<crate::obstruction_engine::contracts::base_contracts::kinds::ValidationWitness, crate::obstruction_engine::contracts::base_contracts::kinds::ValidationViolation> {
        Ok(crate::obstruction_engine::contracts::base_contracts::kinds::ValidationWitness { validation_id: "default_stub" })
    }
}
