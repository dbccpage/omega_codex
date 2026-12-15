// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l092_1_1__commitment_graph.rs bytes=3773 sha256=bc322633c890bea67c1fc6b523c0a65cd40bdccdfb927506773aa1576e26d398
use serde::{Deserialize, Serialize};
use std::collections::{HashMap, HashSet};

use crate::ascent::algebra::lambdas::l028::coboundary::{FinitePoset, Section};

/// A commitment value (hash output).
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct Commitment(pub Vec<u8>);

impl Commitment {
    pub fn from_bytes(bytes: &[u8]) -> Self {
        Self(bytes.to_vec())
    }

    /// Hex representation for display.
    pub fn to_hex(&self) -> String {
        self.0.iter().map(|b| format!("{:02x}", b)).collect()
    }
}

/// A message-randomness pair (m, r) that produces a commitment.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct OpenedCommitment {
    pub message: Vec<u8>,
    pub randomness: Vec<u8>,
    pub commitment: Commitment,
}

/// The commitment collision graph.
///
/// Vertices = messages
/// Edges = pairs (m1, m2) where a commitment collision exists
#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct CommitmentGraph {
    /// Map from message hash to vertex index
    pub vertex_map: HashMap<Vec<u8>, usize>,
    /// All vertices (messages)
    pub vertices: Vec<Vec<u8>>,
    /// Collision edges: (vertex_idx_1, vertex_idx_2)
    pub edges: Vec<(usize, usize)>,
    /// Commitments observed (for collision detection)
    pub commitment_to_messages: HashMap<Vec<u8>, HashSet<Vec<u8>>>,
}

impl CommitmentGraph {
    pub fn new() -> Self {
        Self::default()
    }

    /// Pure functional builder: adds an opened commitment functionally
    /// without procedural for-loops.
    pub fn add_commitment(&mut self, opened: OpenedCommitment) {
        let v_idx = *self
            .vertex_map
            .entry(opened.message.clone())
            .or_insert_with(|| {
                let idx = self.vertices.len();
                self.vertices.push(opened.message.clone());
                idx
            });

        let colliders = self
            .commitment_to_messages
            .entry(opened.commitment.0.clone())
            .or_insert_with(HashSet::new);

        // Add edges using iterator combinators (no procedural loops)
        let new_edges: Vec<(usize, usize)> = colliders
            .iter()
            .filter(|&existing_msg| existing_msg != &opened.message)
            .filter_map(|existing_msg| self.vertex_map.get(existing_msg))
            .map(|&other_idx| {
                if v_idx < other_idx {
                    (v_idx, other_idx)
                } else {
                    (other_idx, v_idx)
                }
            })
            .filter(|edge| !self.edges.contains(edge))
            .collect();

        self.edges.extend(new_edges);
        colliders.insert(opened.message);
    }

    /// Convert to FinitePoset for L028 integration.
    pub fn to_poset(&self) -> FinitePoset {
        let nodes: Vec<String> = self
            .vertices
            .iter()
            .enumerate()
            .map(|(i, _)| format!("m{}", i))
            .collect();

        let covering_edges: Vec<(String, String)> = self
            .edges
            .iter()
            .map(|(a, b)| (format!("m{}", a), format!("m{}", b)))
            .collect();

        FinitePoset {
            nodes,
            covering_edges,
        }
    }

    /// Assign a section value to each message vertex.
    /// Default: uniform 1.0 for all vertices.
    pub fn uniform_section(&self) -> Section {
        let values: HashMap<String, f64> = self
            .vertices
            .iter()
            .enumerate()
            .map(|(i, _)| (format!("m{}", i), 1.0))
            .collect();
        Section { values }
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l092_1_1__commitment_graph.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__commitment_graph.rs bytes=2964 sha256=0bdf24e61dce69ca6b430f238be6b01cea6c89b762fb9884ecbde1d54c769afe
use serde::{Deserialize, Serialize};
use std::collections::{HashMap, HashSet};

use crate::ascent::algebra::lambdas::l028::coboundary::{FinitePoset, Section};

#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct Commitment(pub Vec<u8>);

impl Commitment {
    pub fn from_bytes(bytes: &[u8]) -> Self {
        Self(bytes.to_vec())
    }

    pub fn to_hex(&self) -> String {
        self.0.iter().map(|b| format!("{:02x}", b)).collect()
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct OpenedCommitment {
    pub message: Vec<u8>,
    pub randomness: Vec<u8>,
    pub commitment: Commitment,
}

#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct CommitmentGraph {
    pub vertex_map: HashMap<Vec<u8>, usize>,
    pub vertices: Vec<Vec<u8>>,
    pub edges: Vec<(usize, usize)>,
    pub commitment_to_messages: HashMap<Vec<u8>, HashSet<Vec<u8>>>,
}

impl CommitmentGraph {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn add_commitment(&mut self, opened: OpenedCommitment) {
        let v_idx = *self
            .vertex_map
            .entry(opened.message.clone())
            .or_insert_with(|| {
                let idx = self.vertices.len();
                self.vertices.push(opened.message.clone());
                idx
            });

        let colliders = self
            .commitment_to_messages
            .entry(opened.commitment.0.clone())
            .or_insert_with(HashSet::new);

        let new_edges: Vec<(usize, usize)> = colliders
            .iter()
            .filter(|&existing_msg| existing_msg != &opened.message)
            .filter_map(|existing_msg| self.vertex_map.get(existing_msg))
            .map(|&other_idx| {
                if v_idx < other_idx {
                    (v_idx, other_idx)
                } else {
                    (other_idx, v_idx)
                }
            })
            .filter(|edge| !self.edges.contains(edge))
            .collect();

        self.edges.extend(new_edges);
        colliders.insert(opened.message);
    }

    pub fn to_poset(&self) -> FinitePoset {
        let nodes: Vec<String> = self
            .vertices
            .iter()
            .enumerate()
            .map(|(i, _)| format!("m{}", i))
            .collect();

        let covering_edges: Vec<(String, String)> = self
            .edges
            .iter()
            .map(|(a, b)| (format!("m{}", a), format!("m{}", b)))
            .collect();

        FinitePoset {
            nodes,
            covering_edges,
        }
    }

    pub fn uniform_section(&self) -> Section {
        let values: HashMap<String, f64> = self
            .vertices
            .iter()
            .enumerate()
            .map(|(i, _)| (format!("m{}", i), 1.0))
            .collect();
        Section { values }
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__commitment_graph.rs
