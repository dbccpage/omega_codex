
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
