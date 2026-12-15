// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l124__pattern_matcher.rs bytes=4024 sha256=36890d53ca8968deb260ac3f3a40a9d1d8e6d3b42f00cbbef80333ea41f9bbdb
//! L124 — Pattern Matcher (Subgraph Isomorphism Search)
//!
//! **Operator:** Identifies occurrences of a small pattern graph within a
//! larger target graph via subgraph matching (simplified).
//!
//! ```text
//! match_pattern: (Pattern, Graph) → Vec<Mapping>
//! ```

use serde::{Deserialize, Serialize};
use std::collections::{HashMap, HashSet};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct PatternGraph {
    // pattern nodes with some simple tag/role requirements
    pub target_roles: HashMap<u32, String>,
    pub edges: HashMap<u32, HashSet<u32>>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct TargetGraph {
    pub node_roles: HashMap<u32, String>,
    pub edges: HashMap<u32, HashSet<u32>>,
}

/// Identifies valid matches mapping Pattern Nodes -> Target Nodes
pub fn match_pattern(pattern: &PatternGraph, target: &TargetGraph) -> Vec<HashMap<u32, u32>> {
    let mut results = Vec::new();
    let pat_nodes: Vec<u32> = pattern.target_roles.keys().copied().collect();
    let mut current_map = HashMap::new();
    let mut used_target = HashSet::new();

    backtrack(
        0,
        &pat_nodes,
        pattern,
        target,
        &mut current_map,
        &mut used_target,
        &mut results,
    );

    results
}

fn backtrack(
    pat_idx: usize,
    pat_nodes: &[u32],
    pattern: &PatternGraph,
    target: &TargetGraph,
    current_map: &mut HashMap<u32, u32>,
    used_target: &mut HashSet<u32>,
    results: &mut Vec<HashMap<u32, u32>>,
) {
    if pat_idx == pat_nodes.len() {
        // Verify edges
        for (&u, neighbors) in &pattern.edges {
            let mapped_u = current_map[&u];
            for &v in neighbors {
                let mapped_v = current_map[&v];
                if let Some(target_edges) = target.edges.get(&mapped_u) {
                    if !target_edges.contains(&mapped_v) {
                        return; // edge not preserved
                    }
                } else {
                    return; // target node has no edges
                }
            }
        }
        results.push(current_map.clone());
        return;
    }

    let u = pat_nodes[pat_idx];
    let required_role = &pattern.target_roles[&u];

    for (&v, role) in &target.node_roles {
        if !used_target.contains(&v) && role == required_role {
            used_target.insert(v);
            current_map.insert(u, v);

            backtrack(
                pat_idx + 1,
                pat_nodes,
                pattern,
                target,
                current_map,
                used_target,
                results,
            );

            current_map.remove(&u);
            used_target.remove(&v);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_single_triangle_match() {
        let mut pat_roles = HashMap::new();
        pat_roles.insert(1, "x".into());
        pat_roles.insert(2, "x".into());
        pat_roles.insert(3, "x".into());
        let mut pat_edges = HashMap::new();
        pat_edges.insert(1, vec![2].into_iter().collect());
        pat_edges.insert(2, vec![3].into_iter().collect());
        pat_edges.insert(3, vec![1].into_iter().collect());
        let pattern = PatternGraph {
            target_roles: pat_roles,
            edges: pat_edges,
        };

        let mut tgt_roles = HashMap::new();
        for i in 1..=4 {
            tgt_roles.insert(i, "x".into());
        }
        let mut tgt_edges = HashMap::new();
        tgt_edges.insert(1, vec![2].into_iter().collect());
        tgt_edges.insert(2, vec![3, 4].into_iter().collect());
        tgt_edges.insert(3, vec![1].into_iter().collect());
        let target = TargetGraph {
            node_roles: tgt_roles,
            edges: tgt_edges,
        };

        let matches = match_pattern(&pattern, &target);
        assert!(!matches.is_empty());
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l124__pattern_matcher.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__pattern_matcher.rs bytes=3587 sha256=db24698e3b7a1fb7e8c9f0007e01b55b4456ef2c910b8c784da41f815390d928

use serde::{Deserialize, Serialize};
use std::collections::{HashMap, HashSet};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct PatternGraph {
    pub target_roles: HashMap<u32, String>,
    pub edges: HashMap<u32, HashSet<u32>>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct TargetGraph {
    pub node_roles: HashMap<u32, String>,
    pub edges: HashMap<u32, HashSet<u32>>,
}

pub fn match_pattern(pattern: &PatternGraph, target: &TargetGraph) -> Vec<HashMap<u32, u32>> {
    let mut results = Vec::new();
    let pat_nodes: Vec<u32> = pattern.target_roles.keys().copied().collect();
    let mut current_map = HashMap::new();
    let mut used_target = HashSet::new();

    backtrack(
        0,
        &pat_nodes,
        pattern,
        target,
        &mut current_map,
        &mut used_target,
        &mut results,
    );

    results
}

fn backtrack(
    pat_idx: usize,
    pat_nodes: &[u32],
    pattern: &PatternGraph,
    target: &TargetGraph,
    current_map: &mut HashMap<u32, u32>,
    used_target: &mut HashSet<u32>,
    results: &mut Vec<HashMap<u32, u32>>,
) {
    if pat_idx == pat_nodes.len() {
        for (&u, neighbors) in &pattern.edges {
            let mapped_u = current_map[&u];
            for &v in neighbors {
                let mapped_v = current_map[&v];
                if let Some(target_edges) = target.edges.get(&mapped_u) {
                    if !target_edges.contains(&mapped_v) {
                        return; // edge not preserved
                    }
                } else {
                    return; // target node has no edges
                }
            }
        }
        results.push(current_map.clone());
        return;
    }

    let u = pat_nodes[pat_idx];
    let required_role = &pattern.target_roles[&u];

    for (&v, role) in &target.node_roles {
        if !used_target.contains(&v) && role == required_role {
            used_target.insert(v);
            current_map.insert(u, v);

            backtrack(
                pat_idx + 1,
                pat_nodes,
                pattern,
                target,
                current_map,
                used_target,
                results,
            );

            current_map.remove(&u);
            used_target.remove(&v);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_single_triangle_match() {
        let mut pat_roles = HashMap::new();
        pat_roles.insert(1, "x".into());
        pat_roles.insert(2, "x".into());
        pat_roles.insert(3, "x".into());
        let mut pat_edges = HashMap::new();
        pat_edges.insert(1, vec![2].into_iter().collect());
        pat_edges.insert(2, vec![3].into_iter().collect());
        pat_edges.insert(3, vec![1].into_iter().collect());
        let pattern = PatternGraph {
            target_roles: pat_roles,
            edges: pat_edges,
        };

        let mut tgt_roles = HashMap::new();
        for i in 1..=4 {
            tgt_roles.insert(i, "x".into());
        }
        let mut tgt_edges = HashMap::new();
        tgt_edges.insert(1, vec![2].into_iter().collect());
        tgt_edges.insert(2, vec![3, 4].into_iter().collect());
        tgt_edges.insert(3, vec![1].into_iter().collect());
        let target = TargetGraph {
            node_roles: tgt_roles,
            edges: tgt_edges,
        };

        let matches = match_pattern(&pattern, &target);
        assert!(!matches.is_empty());
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__pattern_matcher.rs
