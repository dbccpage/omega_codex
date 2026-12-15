//! DAG Validation — Cycle detection and enforcement.
//!
//! Provides pure graph validation for directed acyclic graph (DAG)
//! constraints. Two independent methods:
//!
//! - **Reachability check** (`would_create_cycle`): O(V+E) BFS to test
//!   whether adding a single edge creates a cycle.
//! - **Tarjan SCC** (`find_cycles`): O(V+E) strongly connected component
//!   detection to find all cycles in a graph.
//!
//! Also provides `validate_proposals` which filters a set of proposed
//! edge additions, accepting only those that preserve the DAG invariant.
//!
//! This is VALIDATION. It does not propose, decide, orchestrate, or
//! score. It answers: "does this edge break the DAG?"

use std::collections::HashSet;

/// Result of validating a set of proposed edge additions against the DAG invariant.
#[derive(Debug, Clone)]
pub struct DagValidation {
    /// Proposed edges that were accepted (do not create cycles).
    pub accepted: Vec<(usize, usize)>,
    /// Proposed edges that were rejected (would create cycles).
    pub rejected: Vec<(usize, usize)>,
}

/// Check whether adding edge (new_src → new_tgt) to the graph would create a cycle.
///
/// Uses BFS from new_tgt to see if new_src is reachable in the existing graph.
/// If so, adding new_src → new_tgt would close a cycle.
pub fn would_create_cycle(
    n_vertices: usize,
    edges: &[(usize, usize)],
    new_src: usize,
    new_tgt: usize,
) -> bool {
    // If tgt can already reach src, adding src→tgt creates a cycle.
    let mut adj: Vec<Vec<usize>> = vec![Vec::new(); n_vertices];
    for &(u, v) in edges {
        adj[u].push(v);
    }

    // BFS/DFS from new_tgt to see if new_src is reachable.
    let mut visited = vec![false; n_vertices];
    let mut stack = vec![new_tgt];
    while let Some(node) = stack.pop() {
        if node == new_src {
            return true;
        }
        if visited[node] {
            continue;
        }
        visited[node] = true;
        for &next in &adj[node] {
            stack.push(next);
        }
    }
    false
}

/// Tarjan SCC: find all strongly connected components with size > 1 (true cycles).
pub fn find_cycles(n_vertices: usize, edges: &[(usize, usize)]) -> Vec<Vec<usize>> {
    struct TarjanState {
        index_counter: usize,
        stack: Vec<usize>,
        on_stack: Vec<bool>,
        index: Vec<Option<usize>>,
        lowlink: Vec<usize>,
        sccs: Vec<Vec<usize>>,
    }

    fn strongconnect(v: usize, adj: &[Vec<usize>], state: &mut TarjanState) {
        state.index[v] = Some(state.index_counter);
        state.lowlink[v] = state.index_counter;
        state.index_counter += 1;
        state.stack.push(v);
        state.on_stack[v] = true;

        for &w in &adj[v] {
            if state.index[w].is_none() {
                strongconnect(w, adj, state);
                state.lowlink[v] = state.lowlink[v].min(state.lowlink[w]);
            } else if state.on_stack[w] {
                state.lowlink[v] = state.lowlink[v].min(state.index[w].unwrap());
            }
        }

        if state.lowlink[v] == state.index[v].unwrap() {
            let mut scc = Vec::new();
            loop {
                let w = state.stack.pop().unwrap();
                state.on_stack[w] = false;
                scc.push(w);
                if w == v {
                    break;
                }
            }
            if scc.len() > 1 {
                state.sccs.push(scc);
            }
        }
    }

    let mut adj: Vec<Vec<usize>> = vec![Vec::new(); n_vertices];
    for &(u, v) in edges {
        adj[u].push(v);
    }

    let mut state = TarjanState {
        index_counter: 0,
        stack: Vec::new(),
        on_stack: vec![false; n_vertices],
        index: vec![None; n_vertices],
        lowlink: vec![0; n_vertices],
        sccs: Vec::new(),
    };

    for v in 0..n_vertices {
        if state.index[v].is_none() {
            strongconnect(v, &adj, &mut state);
        }
    }

    state.sccs
}

/// Validate a set of proposed edge additions against the DAG invariant.
///
/// Processes proposals sequentially: each accepted edge becomes part of the
/// graph for subsequent cycle checks. Returns which were accepted and rejected.
pub fn validate_proposals(
    n_vertices: usize,
    existing_edges: &[(usize, usize)],
    proposals: &[(usize, usize)],
) -> DagValidation {
    let mut current_edges = existing_edges.to_vec();
    let mut accepted = Vec::new();
    let mut rejected = Vec::new();

    for &(u, v) in proposals {
        if would_create_cycle(n_vertices, &current_edges, u, v) {
            rejected.push((u, v));
        } else {
            current_edges.push((u, v));
            accepted.push((u, v));
        }
    }

    DagValidation { accepted, rejected }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn cycle_detection_rejects_back_edges() {
        let edges = vec![(0, 1), (1, 2)];
        assert!(
            would_create_cycle(3, &edges, 2, 0),
            "Adding 2→0 to 0→1→2 must be detected as a cycle"
        );
        assert!(
            !would_create_cycle(3, &edges, 0, 2),
            "Adding 0→2 to 0→1→2 must NOT be a cycle"
        );
    }

    #[test]
    fn tarjan_finds_no_cycles_in_dag() {
        let edges = vec![(0, 1), (0, 2), (1, 3), (2, 3)];
        let cycles = find_cycles(4, &edges);
        assert!(cycles.is_empty(), "Diamond DAG must have no cycles");
    }

    #[test]
    fn tarjan_detects_cycle() {
        let edges = vec![(0, 1), (1, 2), (2, 0)];
        let cycles = find_cycles(3, &edges);
        assert_eq!(cycles.len(), 1, "Triangle must have exactly one SCC cycle");
        assert_eq!(cycles[0].len(), 3);
    }

    #[test]
    fn validate_proposals_accepts_safe_edges() {
        let edges = vec![(0, 1), (1, 2)];
        let proposals = vec![(0, 2), (2, 0)]; // first is safe, second creates cycle
        let result = validate_proposals(3, &edges, &proposals);
        assert_eq!(result.accepted, vec![(0, 2)]);
        assert_eq!(result.rejected, vec![(2, 0)]);
    }
}
