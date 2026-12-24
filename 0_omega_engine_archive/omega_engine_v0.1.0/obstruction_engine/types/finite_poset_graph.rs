use crate::obstruction_engine::contracts::base_contracts::kinds::BaseType;
use crate::obstruction_engine::contracts::base_contracts::sealed::Sealed;
use serde::{Deserialize, Serialize};
use std::collections::{HashMap, HashSet};

#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
pub enum FinitePosetGraphError {
    #[error("node count must match node index cardinality")]
    NodeCountMismatch,
    #[error("node index values must be unique and in range")]
    InvalidNodeIndex,
    #[error("edge endpoint {0} is out of range")]
    IndexOutOfRange(usize),
    #[error("self-loops are not allowed at index {0}")]
    SelfLoop(usize),
    #[error("duplicate edge ({0}, {1}) is not allowed")]
    DuplicateEdge(usize, usize),
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct FinitePosetGraph {
    pub(crate) nodes: Vec<String>,
    pub(crate) node_index: HashMap<String, usize>,
    pub(crate) edges: Vec<(usize, usize)>,
}

impl Sealed for FinitePosetGraph {}
impl BaseType for FinitePosetGraph {
    fn schema() -> &'static crate::obstruction_engine::contracts::base_contracts::kinds::SchemaRef {
        static STUB_SCHEMA: crate::obstruction_engine::contracts::base_contracts::kinds::SchemaRef = crate::obstruction_engine::contracts::base_contracts::kinds::SchemaRef("STUB_SCHEMA");
        &STUB_SCHEMA
    }
    fn validate(&self) -> Result<crate::obstruction_engine::contracts::base_contracts::kinds::ValidationWitness, crate::obstruction_engine::contracts::base_contracts::kinds::ValidationViolation> {
        Ok(crate::obstruction_engine::contracts::base_contracts::kinds::ValidationWitness { validation_id: "default_stub" })
    }
}

impl FinitePosetGraph {
    pub fn from_pairs(pairs: &[(usize, usize)]) -> Self {
        let mut max_idx = 0;
        for &(u, v) in pairs {
            if u > max_idx {
                max_idx = u;
            }
            if v > max_idx {
                max_idx = v;
            }
        }
        let total_verts = max_idx + 1;
        let mut nodes = Vec::with_capacity(total_verts);
        let mut node_index = HashMap::with_capacity(total_verts);
        for i in 0..total_verts {
            let name = format!("v{}", i);
            nodes.push(name.clone());
            node_index.insert(name, i);
        }
        Self::new(nodes, node_index, pairs.to_vec()).expect("from_pairs generated invalid vertices")
    }

    pub fn new(
        nodes: Vec<String>,
        node_index: HashMap<String, usize>,
        edges: Vec<(usize, usize)>,
    ) -> Result<Self, FinitePosetGraphError> {
        if nodes.len() != node_index.len() {
            return Err(FinitePosetGraphError::NodeCountMismatch);
        }

        for (i, name) in nodes.iter().enumerate() {
            match node_index.get(name) {
                Some(&idx) if idx == i => {}
                _ => return Err(FinitePosetGraphError::InvalidNodeIndex),
            }
        }

        let mut seen_indices = HashSet::new();
        for &idx in node_index.values() {
            if idx >= nodes.len() || !seen_indices.insert(idx) {
                return Err(FinitePosetGraphError::InvalidNodeIndex);
            }
        }

        let mut seen_edges = HashSet::new();
        for &(u, v) in &edges {
            if u >= nodes.len() {
                return Err(FinitePosetGraphError::IndexOutOfRange(u));
            }
            if v >= nodes.len() {
                return Err(FinitePosetGraphError::IndexOutOfRange(v));
            }
            if u == v {
                return Err(FinitePosetGraphError::SelfLoop(u));
            }
            if !seen_edges.insert((u, v)) {
                return Err(FinitePosetGraphError::DuplicateEdge(u, v));
            }
        }

        Ok(Self {
            nodes,
            node_index,
            edges,
        })
    }

    pub fn num_edges(&self) -> usize {
        self.edges.len()
    }

    pub fn edge_count(&self) -> usize {
        self.edges.len()
    }

    pub fn node_count(&self) -> usize {
        self.nodes.len()
    }

    pub fn covering_edges(&self) -> &[(usize, usize)] {
        &self.edges
    }

    pub fn num_nodes(&self) -> usize {
        self.nodes.len()
    }

    pub fn edges(&self) -> &[(usize, usize)] {
        &self.edges
    }

    pub fn node_index(&self) -> &HashMap<String, usize> {
        &self.node_index
    }

    pub fn nodes(&self) -> &[String] {
        &self.nodes
    }
}
