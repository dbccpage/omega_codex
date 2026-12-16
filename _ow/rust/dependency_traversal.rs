// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l123__dependency_traversal.rs bytes=1727 sha256=4b85b4e961239f4954b157645c98f63e2d046d375e06c3bc1e187f47c8595f73
//! L123 — Dependency Traversal (Transitive Closure)
//!
//! **Operator:** Computes the transitive closure of a dependency relation
//! represented as a directed graph.
//!
//! ```text
//! transitive_closure: (V, E) → E^+
//! ```

use serde::{Deserialize, Serialize};
use std::collections::{HashMap, HashSet};

/// A directed graph representing dependencies.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct DependencyGraph {
    pub nodes: HashSet<u32>,
    /// Predecessors -> Successors
    pub edges: HashMap<u32, HashSet<u32>>,
}

/// Compute the transitive closure (all reachable nodes) from a starting set.
pub fn reachable_set(graph: &DependencyGraph, starts: &[u32]) -> HashSet<u32> {
    let mut visited = HashSet::new();
    let mut stack: Vec<u32> = starts.to_vec();

    while let Some(node) = stack.pop() {
        if visited.insert(node) {
            if let Some(neighbors) = graph.edges.get(&node) {
                for &neighbor in neighbors {
                    if !visited.contains(&neighbor) {
                        stack.push(neighbor);
                    }
                }
            }
        }
    }

    visited
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_transitive_closure() {
        let mut edges = HashMap::new();
        edges.insert(1, vec![2, 3].into_iter().collect());
        edges.insert(2, vec![4].into_iter().collect());

        let graph = DependencyGraph {
            nodes: vec![1, 2, 3, 4].into_iter().collect(),
            edges,
        };

        let reach = reachable_set(&graph, &[1]);
        assert_eq!(reach.len(), 4);
        assert!(reach.contains(&4));
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l123__dependency_traversal.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__dependency_traversal.rs bytes=1321 sha256=bbb37574edd75160fbf55126a1cc068d15be064af96e5fc62f389586fc4a6af5

use serde::{Deserialize, Serialize};
use std::collections::{HashMap, HashSet};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct DependencyGraph {
    pub nodes: HashSet<u32>,
    pub edges: HashMap<u32, HashSet<u32>>,
}

pub fn reachable_set(graph: &DependencyGraph, starts: &[u32]) -> HashSet<u32> {
    let mut visited = HashSet::new();
    let mut stack: Vec<u32> = starts.to_vec();

    while let Some(node) = stack.pop() {
        if visited.insert(node) {
            if let Some(neighbors) = graph.edges.get(&node) {
                for &neighbor in neighbors {
                    if !visited.contains(&neighbor) {
                        stack.push(neighbor);
                    }
                }
            }
        }
    }

    visited
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_transitive_closure() {
        let mut edges = HashMap::new();
        edges.insert(1, vec![2, 3].into_iter().collect());
        edges.insert(2, vec![4].into_iter().collect());

        let graph = DependencyGraph {
            nodes: vec![1, 2, 3, 4].into_iter().collect(),
            edges,
        };

        let reach = reachable_set(&graph, &[1]);
        assert_eq!(reach.len(), 4);
        assert!(reach.contains(&4));
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__dependency_traversal.rs
