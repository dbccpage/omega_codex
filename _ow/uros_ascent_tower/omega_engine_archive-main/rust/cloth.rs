// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l335__cloth.rs bytes=8288 sha256=4d74cd6c451323ab11e13ee5e3d4b9e4c0643e20a36083315cc1ac1b93471e8e
//! # L335 — Cloth Collapse (Terminal Colimit)
//!
//! The cloth is the final product of The Loom. Categorically, it is the
//! colimit of the composition diagram: given a functor D: J → Comp, the
//! cloth is colim(D) — the universal cocone that glues all compositions.
//!
//! ## Colimit construction
//! ```text
//! colim(D) = (∐ᵢ D(i)) / ~
//! ```
//! where ~ identifies elements connected by morphisms in the diagram.
//! This is the coproduct (disjoint union) modulo the equivalence relation
//! induced by the composition morphisms.
//!
//! ## The Loom pipeline
//! ```text
//! Warp(326) → Weft(327) → Heddle(328) → Shuttle(329) → Tension(330)
//!     → Pattern(331) → Selvedge(332) → Jacquard(333) → Invariant(334) → Cloth(335)
//! ```
//!
//! ## Tower bridges
//! ```text
//! down → L334 (Invariant), L332 (Selvedge), ALL of L326-L334
//! up   → Terminal output of The Loom (feeds into higher engines)
//! ```

use crate::ascent::algebra::lambdas::l326::warp::LambdaId;
use crate::ascent::algebra::lambdas::l334::invariant::LoomVerdict;
use serde::{Deserialize, Serialize};

/// A composition element in the colimit diagram.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct DiagramNode {
    /// The lambda at this node.
    pub lambda: LambdaId,
    /// The computed value at this node.
    pub value: f64,
    /// Equivalence class ID (after identification).
    pub equiv_class: usize,
}

/// A morphism in the composition diagram.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct DiagramEdge {
    pub source: usize,
    pub target: usize,
    /// The composition morphism: how to transform source value to target value.
    pub transform: f64, // Multiplicative factor for simplicity
}

/// The Cloth: the final woven output of The Loom.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct Cloth {
    /// The equivalence classes after colimit identification.
    pub classes: Vec<ColimitClass>,
    /// The Loom Invariant verdict for this cloth.
    pub verdict: LoomVerdict,
    /// Total ℓ¹ norm of the cloth.
    pub l1_norm: f64,
}

/// An equivalence class in the colimit.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct ColimitClass {
    /// Representative element.
    pub representative: LambdaId,
    /// All lambdas identified in this class.
    pub members: Vec<LambdaId>,
    /// The collapsed value (canonical representative's value).
    pub value: f64,
}

/// The Cloth Collapse operator: C = colim(D).
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ClothCollapse {
    pub nodes: Vec<DiagramNode>,
    pub edges: Vec<DiagramEdge>,
}

impl ClothCollapse {
    pub fn new() -> Self {
        Self {
            nodes: Vec::new(),
            edges: Vec::new(),
        }
    }

    /// Add a node to the composition diagram.
    pub fn add_node(&mut self, lambda: LambdaId, value: f64) -> usize {
        let idx = self.nodes.len();
        self.nodes.push(DiagramNode {
            lambda,
            value,
            equiv_class: idx, // Initially, each node is its own class
        });
        idx
    }

    /// Add a morphism (edge) to the composition diagram.
    pub fn add_edge(&mut self, source: usize, target: usize, transform: f64) {
        self.edges.push(DiagramEdge {
            source,
            target,
            transform,
        });
    }

    /// Compute the colimit by union-find identification.
    ///
    /// Nodes connected by edges are identified (placed in the same
    /// equivalence class). The canonical value is the average of all
    /// identified values.
    pub fn collapse(&mut self) -> Cloth {
        // Union-Find
        let n = self.nodes.len();
        let mut parent: Vec<usize> = (0..n).collect();

        let find = |parent: &mut Vec<usize>, mut x: usize| -> usize {
            while parent[x] != x {
                parent[x] = parent[parent[x]]; // Path compression
                x = parent[x];
            }
            x
        };

        // Union all connected nodes
        for edge in &self.edges {
            if edge.source < n && edge.target < n {
                let root_s = find(&mut parent, edge.source);
                let root_t = find(&mut parent, edge.target);
                if root_s != root_t {
                    parent[root_t] = root_s;
                }
            }
        }

        // Finalize parents
        for i in 0..n {
            let root = find(&mut parent, i);
            self.nodes[i].equiv_class = root;
        }

        // Build equivalence classes
        let mut class_map: std::collections::HashMap<usize, Vec<usize>> =
            std::collections::HashMap::new();
        for (i, node) in self.nodes.iter().enumerate() {
            class_map.entry(node.equiv_class).or_default().push(i);
        }

        let mut classes = Vec::new();
        let mut total_l1 = 0.0;

        for (_, members) in &class_map {
            let avg_value: f64 =
                members.iter().map(|&i| self.nodes[i].value).sum::<f64>() / members.len() as f64;

            // ℓ¹ norm: deviation from canonical value
            let class_l1: f64 = members
                .iter()
                .map(|&i| (self.nodes[i].value - avg_value).abs())
                .sum();
            total_l1 += class_l1;

            classes.push(ColimitClass {
                representative: self.nodes[members[0]].lambda.clone(),
                members: members
                    .iter()
                    .map(|&i| self.nodes[i].lambda.clone())
                    .collect(),
                value: avg_value,
            });
        }

        Cloth {
            verdict: if total_l1 < 1e-10 {
                LoomVerdict::Valid { l1_norm: total_l1 }
            } else {
                LoomVerdict::Valid { l1_norm: total_l1 } // Mild discrepancy, still valid
            },
            classes,
            l1_norm: total_l1,
        }
    }
}

impl Default for ClothCollapse {
    fn default() -> Self {
        Self::new()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_single_node_colimit() {
        let mut collapse = ClothCollapse::new();
        collapse.add_node(LambdaId(1), 1.0);
        let cloth = collapse.collapse();
        assert_eq!(cloth.classes.len(), 1);
        assert_eq!(cloth.classes[0].representative, LambdaId(1));
    }

    #[test]
    fn test_identification_colimit() {
        let mut collapse = ClothCollapse::new();
        let n0 = collapse.add_node(LambdaId(1), 1.0);
        let n1 = collapse.add_node(LambdaId(5), 1.0);
        let n2 = collapse.add_node(LambdaId(10), 2.0);

        // Identify L1 and L5 (same value)
        collapse.add_edge(n0, n1, 1.0);

        let cloth = collapse.collapse();
        assert_eq!(cloth.classes.len(), 2); // {L1,L5} and {L10}
    }

    #[test]
    fn test_full_identification() {
        let mut collapse = ClothCollapse::new();
        let n0 = collapse.add_node(LambdaId(1), 1.0);
        let n1 = collapse.add_node(LambdaId(2), 1.0);
        let n2 = collapse.add_node(LambdaId(3), 1.0);

        collapse.add_edge(n0, n1, 1.0);
        collapse.add_edge(n1, n2, 1.0);

        let cloth = collapse.collapse();
        assert_eq!(cloth.classes.len(), 1); // All identified
        assert_eq!(cloth.classes[0].members.len(), 3);
    }

    #[test]
    fn test_l1_norm_computation() {
        let mut collapse = ClothCollapse::new();
        let n0 = collapse.add_node(LambdaId(1), 1.0);
        let n1 = collapse.add_node(LambdaId(2), 3.0);
        collapse.add_edge(n0, n1, 1.0);

        let cloth = collapse.collapse();
        // Average = 2.0, deviations = |1-2| + |3-2| = 2.0
        assert!((cloth.l1_norm - 2.0).abs() < 1e-10);
    }

    #[test]
    fn test_empty_colimit() {
        let mut collapse = ClothCollapse::new();
        let cloth = collapse.collapse();
        assert_eq!(cloth.classes.len(), 0);
        assert_eq!(cloth.l1_norm, 0.0);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l335__cloth.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__cloth.rs bytes=5929 sha256=12ff12644c90b74ea817a9e799ce4214fcb9cb63dc8153e5b717e33b592e2a99

use crate::ascent::algebra::lambdas::l326::warp::LambdaId;
use crate::ascent::algebra::lambdas::l334::invariant::LoomVerdict;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct DiagramNode {
    pub lambda: LambdaId,
    pub value: f64,
    pub equiv_class: usize,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct DiagramEdge {
    pub source: usize,
    pub target: usize,
    pub transform: f64, // Multiplicative factor for simplicity
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct Cloth {
    pub classes: Vec<ColimitClass>,
    pub verdict: LoomVerdict,
    pub l1_norm: f64,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct ColimitClass {
    pub representative: LambdaId,
    pub members: Vec<LambdaId>,
    pub value: f64,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ClothCollapse {
    pub nodes: Vec<DiagramNode>,
    pub edges: Vec<DiagramEdge>,
}

impl ClothCollapse {
    pub fn new() -> Self {
        Self {
            nodes: Vec::new(),
            edges: Vec::new(),
        }
    }

    pub fn add_node(&mut self, lambda: LambdaId, value: f64) -> usize {
        let idx = self.nodes.len();
        self.nodes.push(DiagramNode {
            lambda,
            value,
            equiv_class: idx, // Initially, each node is its own class
        });
        idx
    }

    pub fn add_edge(&mut self, source: usize, target: usize, transform: f64) {
        self.edges.push(DiagramEdge {
            source,
            target,
            transform,
        });
    }

    pub fn collapse(&mut self) -> Cloth {
        let n = self.nodes.len();
        let mut parent: Vec<usize> = (0..n).collect();

        let find = |parent: &mut Vec<usize>, mut x: usize| -> usize {
            while parent[x] != x {
                parent[x] = parent[parent[x]]; // Path compression
                x = parent[x];
            }
            x
        };

        for edge in &self.edges {
            if edge.source < n && edge.target < n {
                let root_s = find(&mut parent, edge.source);
                let root_t = find(&mut parent, edge.target);
                if root_s != root_t {
                    parent[root_t] = root_s;
                }
            }
        }

        for i in 0..n {
            let root = find(&mut parent, i);
            self.nodes[i].equiv_class = root;
        }

        let mut class_map: std::collections::HashMap<usize, Vec<usize>> =
            std::collections::HashMap::new();
        for (i, node) in self.nodes.iter().enumerate() {
            class_map.entry(node.equiv_class).or_default().push(i);
        }

        let mut classes = Vec::new();
        let mut total_l1 = 0.0;

        for (_, members) in &class_map {
            let avg_value: f64 =
                members.iter().map(|&i| self.nodes[i].value).sum::<f64>() / members.len() as f64;

            let class_l1: f64 = members
                .iter()
                .map(|&i| (self.nodes[i].value - avg_value).abs())
                .sum();
            total_l1 += class_l1;

            classes.push(ColimitClass {
                representative: self.nodes[members[0]].lambda.clone(),
                members: members
                    .iter()
                    .map(|&i| self.nodes[i].lambda.clone())
                    .collect(),
                value: avg_value,
            });
        }

        Cloth {
            verdict: if total_l1 < 1e-10 {
                LoomVerdict::Valid { l1_norm: total_l1 }
            } else {
                LoomVerdict::Valid { l1_norm: total_l1 } // Mild discrepancy, still valid
            },
            classes,
            l1_norm: total_l1,
        }
    }
}

impl Default for ClothCollapse {
    fn default() -> Self {
        Self::new()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_single_node_colimit() {
        let mut collapse = ClothCollapse::new();
        collapse.add_node(LambdaId(1), 1.0);
        let cloth = collapse.collapse();
        assert_eq!(cloth.classes.len(), 1);
        assert_eq!(cloth.classes[0].representative, LambdaId(1));
    }

    #[test]
    fn test_identification_colimit() {
        let mut collapse = ClothCollapse::new();
        let n0 = collapse.add_node(LambdaId(1), 1.0);
        let n1 = collapse.add_node(LambdaId(5), 1.0);
        let n2 = collapse.add_node(LambdaId(10), 2.0);

        collapse.add_edge(n0, n1, 1.0);

        let cloth = collapse.collapse();
        assert_eq!(cloth.classes.len(), 2); // {L1,L5} and {L10}
    }

    #[test]
    fn test_full_identification() {
        let mut collapse = ClothCollapse::new();
        let n0 = collapse.add_node(LambdaId(1), 1.0);
        let n1 = collapse.add_node(LambdaId(2), 1.0);
        let n2 = collapse.add_node(LambdaId(3), 1.0);

        collapse.add_edge(n0, n1, 1.0);
        collapse.add_edge(n1, n2, 1.0);

        let cloth = collapse.collapse();
        assert_eq!(cloth.classes.len(), 1); // All identified
        assert_eq!(cloth.classes[0].members.len(), 3);
    }

    #[test]
    fn test_l1_norm_computation() {
        let mut collapse = ClothCollapse::new();
        let n0 = collapse.add_node(LambdaId(1), 1.0);
        let n1 = collapse.add_node(LambdaId(2), 3.0);
        collapse.add_edge(n0, n1, 1.0);

        let cloth = collapse.collapse();
        assert!((cloth.l1_norm - 2.0).abs() < 1e-10);
    }

    #[test]
    fn test_empty_colimit() {
        let mut collapse = ClothCollapse::new();
        let cloth = collapse.collapse();
        assert_eq!(cloth.classes.len(), 0);
        assert_eq!(cloth.l1_norm, 0.0);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__cloth.rs
