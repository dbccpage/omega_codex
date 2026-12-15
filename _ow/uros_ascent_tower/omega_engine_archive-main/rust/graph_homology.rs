// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l023_1__graph_homology.rs bytes=10061 sha256=99307706feee037dd6231f91fc5ca7d8e814bcb9b3e6b01fba37840336c500d1
//! Graph homology and directed cycle analysis.
//!
//! Computes topological invariants of reasoning dependency graphs:
//!
//! | Invariant | Formula | Meaning |
//! |-----------|---------|---------|
//! | β₀ | connected components | disconnected reasoning |
//! | β₁ | E − V + β₀ (cycle rank) | independent logical cycles |
//! | χ | V − E (Euler char) | structural complexity |
//! | SCC count | Tarjan | directed circular reasoning |
//!
//! # Simplicial complex interpretation
//!
//! The reasoning graph defines a 1-dimensional simplicial complex:
//! - Vertices → C₀ (0-chains)
//! - Edges → C₁ (1-chains)
//!
//! The boundary operator ∂₁: C₁ → C₀ gives homology groups H₀, H₁.
//! For 1-complexes, simplicial homology = Čech cohomology, so the
//! naming is not wrong, just informal.
//!
//! # Directed vs undirected
//!
//! Betti numbers (β₀, β₁) use the **undirected** skeleton — they detect
//! topological loops regardless of edge direction.
//!
//! Strongly connected components (SCCs) detect **directed** cycles —
//! circular reasoning where A proves B proves C proves A.
//! An SCC of size > 1 is a directed obstruction.

// ============================================================================
// Graph Homology (undirected Betti numbers)
// ============================================================================

/// Homology of a reasoning graph (1-dimensional simplicial complex).
///
/// Computed from the undirected skeleton in O(V + E).
#[derive(Clone, Debug)]
pub struct GraphHomology {
    /// β₀: number of connected components.
    pub betti_0: usize,
    /// β₁: cycle rank = E − V + β₀ (independent loops).
    pub betti_1: usize,
    /// Euler characteristic χ = V − E.
    pub euler_characteristic: isize,
    /// True iff the graph is a tree (β₀ = 1, β₁ = 0): contractible.
    pub exact: bool,
}

impl GraphHomology {
    /// Compute graph homology from a directed edge list.
    ///
    /// Topology is computed on the **undirected skeleton** — edge
    /// direction does not affect β₀ or β₁.
    pub fn compute(nodes: usize, edges: &[(usize, usize)]) -> Self {
        if nodes == 0 {
            return Self {
                betti_0: 0,
                betti_1: 0,
                euler_characteristic: 0,
                exact: true,
            };
        }

        // Build undirected adjacency for component search
        let mut adj = vec![vec![]; nodes];
        for &(u, v) in edges {
            if u < nodes && v < nodes {
                adj[u].push(v);
                adj[v].push(u);
            }
        }

        // β₀: connected components via DFS
        let mut visited = vec![false; nodes];
        let mut components = 0;
        for i in 0..nodes {
            if !visited[i] {
                components += 1;
                let mut stack = vec![i];
                while let Some(curr) = stack.pop() {
                    if !visited[curr] {
                        visited[curr] = true;
                        for &neighbor in &adj[curr] {
                            if !visited[neighbor] {
                                stack.push(neighbor);
                            }
                        }
                    }
                }
            }
        }

        let b0 = components;
        let v = nodes as isize;
        let e = edges.len() as isize;
        let chi = v - e;

        // β₁ = E − V + β₀ (cycle rank / cyclomatic number)
        let b1 = (b0 as isize - chi).max(0) as usize;

        // Contractible iff tree: single component, no cycles
        let exact = (b0 == 1) && (b1 == 0);

        Self {
            betti_0: b0,
            betti_1: b1,
            euler_characteristic: chi,
            exact,
        }
    }
}

// Backward-compatible alias
pub type CechCohomology = GraphHomology;

// ============================================================================
// Directed Cycle Analysis (Tarjan's SCC)
// ============================================================================

/// Result of directed cycle analysis via Tarjan's SCC algorithm.
#[derive(Clone, Debug)]
pub struct DirectedCycleAnalysis {
    /// Number of strongly connected components.
    pub scc_count: usize,
    /// Sizes of SCCs with size > 1 (directed cycles).
    pub cyclic_scc_sizes: Vec<usize>,
    /// Number of SCCs with size > 1.
    pub n_cyclic: usize,
    /// True iff the directed graph is a DAG (all SCCs are singletons).
    pub is_dag: bool,
    /// Size of the largest SCC.
    pub max_scc_size: usize,
}

impl DirectedCycleAnalysis {
    /// Detect directed cycles using Tarjan's SCC algorithm. O(V + E).
    pub fn compute(nodes: usize, edges: &[(usize, usize)]) -> Self {
        if nodes == 0 {
            return Self {
                scc_count: 0,
                cyclic_scc_sizes: vec![],
                n_cyclic: 0,
                is_dag: true,
                max_scc_size: 0,
            };
        }

        // Build directed adjacency
        let mut adj = vec![vec![]; nodes];
        for &(u, v) in edges {
            if u < nodes && v < nodes {
                adj[u].push(v);
            }
        }

        // Tarjan's algorithm
        let mut index_counter: usize = 0;
        let mut stack: Vec<usize> = Vec::new();
        let mut on_stack = vec![false; nodes];
        let mut indices = vec![usize::MAX; nodes]; // usize::MAX = undefined
        let mut lowlinks = vec![0usize; nodes];
        let mut sccs: Vec<Vec<usize>> = Vec::new();

        // Iterative Tarjan (avoids stack overflow on large graphs)
        for start in 0..nodes {
            if indices[start] != usize::MAX {
                continue;
            }

            // DFS stack: (node, neighbor_index)
            let mut dfs: Vec<(usize, usize)> = vec![(start, 0)];
            indices[start] = index_counter;
            lowlinks[start] = index_counter;
            index_counter += 1;
            stack.push(start);
            on_stack[start] = true;

            while let Some((v, ni)) = dfs.last_mut() {
                let v = *v;
                if *ni < adj[v].len() {
                    let w = adj[v][*ni];
                    *ni += 1;

                    if indices[w] == usize::MAX {
                        // Tree edge: push w
                        indices[w] = index_counter;
                        lowlinks[w] = index_counter;
                        index_counter += 1;
                        stack.push(w);
                        on_stack[w] = true;
                        dfs.push((w, 0));
                    } else if on_stack[w] {
                        // Back edge: update lowlink
                        lowlinks[v] = lowlinks[v].min(indices[w]);
                    }
                } else {
                    // All neighbors processed — check if root of SCC
                    if lowlinks[v] == indices[v] {
                        let mut scc = Vec::new();
                        loop {
                            let w = stack.pop().unwrap();
                            on_stack[w] = false;
                            scc.push(w);
                            if w == v {
                                break;
                            }
                        }
                        sccs.push(scc);
                    }

                    // Propagate lowlink to parent
                    let lv = lowlinks[v];
                    dfs.pop();
                    if let Some((parent, _)) = dfs.last() {
                        lowlinks[*parent] = lowlinks[*parent].min(lv);
                    }
                }
            }
        }

        let scc_count = sccs.len();
        let cyclic: Vec<usize> = sccs
            .iter()
            .filter(|scc| scc.len() > 1)
            .map(|scc| scc.len())
            .collect();
        let max_scc = sccs.iter().map(|s| s.len()).max().unwrap_or(0);

        DirectedCycleAnalysis {
            scc_count,
            n_cyclic: cyclic.len(),
            cyclic_scc_sizes: cyclic,
            is_dag: max_scc <= 1,
            max_scc_size: max_scc,
        }
    }
}

// ============================================================================
// Combined analysis
// ============================================================================

/// Full topological analysis of a reasoning graph: undirected + directed.
#[derive(Clone, Debug)]
pub struct ReasoningTopology {
    pub homology: GraphHomology,
    pub directed: DirectedCycleAnalysis,
}

impl ReasoningTopology {
    /// Compute both undirected homology and directed cycle analysis.
    pub fn compute(nodes: usize, edges: &[(usize, usize)]) -> Self {
        ReasoningTopology {
            homology: GraphHomology::compute(nodes, edges),
            directed: DirectedCycleAnalysis::compute(nodes, edges),
        }
    }

    /// True if the reasoning graph has no topological obstructions:
    /// - Connected (β₀ = 1)
    /// - Acyclic undirected (β₁ = 0)
    /// - DAG (no directed cycles)
    pub fn is_sound(&self) -> bool {
        self.homology.exact && self.directed.is_dag
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_graph_homology() {
        // Tree: 0-1, 1-2 (β₀ = 1, β₁ = 0)
        let tree_edges = vec![(0, 1), (1, 2)];
        let h_tree = GraphHomology::compute(3, &tree_edges);
        assert_eq!(h_tree.betti_0, 1);
        assert_eq!(h_tree.betti_1, 0);

        // Cycle: 0-1, 1-2, 2-0 (β₀ = 1, β₁ = 1)
        let cycle_edges = vec![(0, 1), (1, 2), (2, 0)];
        let h_cycle = GraphHomology::compute(3, &cycle_edges);
        assert_eq!(h_cycle.betti_0, 1);
        assert_eq!(h_cycle.betti_1, 1);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l023_1__graph_homology.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__graph_homology.rs bytes=6186 sha256=b6e048471da6aab3fc9b1c44c6025a2f7530d48ea8979f9faeac8274b1f917ff


#[derive(Clone, Debug)]
pub struct GraphHomology {
    pub betti_0: usize,
    pub betti_1: usize,
    pub euler_characteristic: isize,
    pub exact: bool,
}

impl GraphHomology {
    pub fn compute(nodes: usize, edges: &[(usize, usize)]) -> Self {
        if nodes == 0 {
            return Self {
                betti_0: 0,
                betti_1: 0,
                euler_characteristic: 0,
                exact: true,
            };
        }

        let mut adj = vec![vec![]; nodes];
        for &(u, v) in edges {
            if u < nodes && v < nodes {
                adj[u].push(v);
                adj[v].push(u);
            }
        }

        let mut visited = vec![false; nodes];
        let mut components = 0;
        for i in 0..nodes {
            if !visited[i] {
                components += 1;
                let mut stack = vec![i];
                while let Some(curr) = stack.pop() {
                    if !visited[curr] {
                        visited[curr] = true;
                        for &neighbor in &adj[curr] {
                            if !visited[neighbor] {
                                stack.push(neighbor);
                            }
                        }
                    }
                }
            }
        }

        let b0 = components;
        let v = nodes as isize;
        let e = edges.len() as isize;
        let chi = v - e;

        let b1 = (b0 as isize - chi).max(0) as usize;

        let exact = (b0 == 1) && (b1 == 0);

        Self {
            betti_0: b0,
            betti_1: b1,
            euler_characteristic: chi,
            exact,
        }
    }
}

pub type CechCohomology = GraphHomology;

#[derive(Clone, Debug)]
pub struct DirectedCycleAnalysis {
    pub scc_count: usize,
    pub cyclic_scc_sizes: Vec<usize>,
    pub n_cyclic: usize,
    pub is_dag: bool,
    pub max_scc_size: usize,
}

impl DirectedCycleAnalysis {
    pub fn compute(nodes: usize, edges: &[(usize, usize)]) -> Self {
        if nodes == 0 {
            return Self {
                scc_count: 0,
                cyclic_scc_sizes: vec![],
                n_cyclic: 0,
                is_dag: true,
                max_scc_size: 0,
            };
        }

        let mut adj = vec![vec![]; nodes];
        for &(u, v) in edges {
            if u < nodes && v < nodes {
                adj[u].push(v);
            }
        }

        let mut index_counter: usize = 0;
        let mut stack: Vec<usize> = Vec::new();
        let mut on_stack = vec![false; nodes];
        let mut indices = vec![usize::MAX; nodes]; // usize::MAX = undefined
        let mut lowlinks = vec![0usize; nodes];
        let mut sccs: Vec<Vec<usize>> = Vec::new();

        for start in 0..nodes {
            if indices[start] != usize::MAX {
                continue;
            }

            let mut dfs: Vec<(usize, usize)> = vec![(start, 0)];
            indices[start] = index_counter;
            lowlinks[start] = index_counter;
            index_counter += 1;
            stack.push(start);
            on_stack[start] = true;

            while let Some((v, ni)) = dfs.last_mut() {
                let v = *v;
                if *ni < adj[v].len() {
                    let w = adj[v][*ni];
                    *ni += 1;

                    if indices[w] == usize::MAX {
                        indices[w] = index_counter;
                        lowlinks[w] = index_counter;
                        index_counter += 1;
                        stack.push(w);
                        on_stack[w] = true;
                        dfs.push((w, 0));
                    } else if on_stack[w] {
                        lowlinks[v] = lowlinks[v].min(indices[w]);
                    }
                } else {
                    if lowlinks[v] == indices[v] {
                        let mut scc = Vec::new();
                        loop {
                            let w = stack.pop().unwrap();
                            on_stack[w] = false;
                            scc.push(w);
                            if w == v {
                                break;
                            }
                        }
                        sccs.push(scc);
                    }

                    let lv = lowlinks[v];
                    dfs.pop();
                    if let Some((parent, _)) = dfs.last() {
                        lowlinks[*parent] = lowlinks[*parent].min(lv);
                    }
                }
            }
        }

        let scc_count = sccs.len();
        let cyclic: Vec<usize> = sccs
            .iter()
            .filter(|scc| scc.len() > 1)
            .map(|scc| scc.len())
            .collect();
        let max_scc = sccs.iter().map(|s| s.len()).max().unwrap_or(0);

        DirectedCycleAnalysis {
            scc_count,
            n_cyclic: cyclic.len(),
            cyclic_scc_sizes: cyclic,
            is_dag: max_scc <= 1,
            max_scc_size: max_scc,
        }
    }
}

#[derive(Clone, Debug)]
pub struct ReasoningTopology {
    pub homology: GraphHomology,
    pub directed: DirectedCycleAnalysis,
}

impl ReasoningTopology {
    pub fn compute(nodes: usize, edges: &[(usize, usize)]) -> Self {
        ReasoningTopology {
            homology: GraphHomology::compute(nodes, edges),
            directed: DirectedCycleAnalysis::compute(nodes, edges),
        }
    }

    pub fn is_sound(&self) -> bool {
        self.homology.exact && self.directed.is_dag
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_graph_homology() {
        let tree_edges = vec![(0, 1), (1, 2)];
        let h_tree = GraphHomology::compute(3, &tree_edges);
        assert_eq!(h_tree.betti_0, 1);
        assert_eq!(h_tree.betti_1, 0);

        let cycle_edges = vec![(0, 1), (1, 2), (2, 0)];
        let h_cycle = GraphHomology::compute(3, &cycle_edges);
        assert_eq!(h_cycle.betti_0, 1);
        assert_eq!(h_cycle.betti_1, 1);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__graph_homology.rs
