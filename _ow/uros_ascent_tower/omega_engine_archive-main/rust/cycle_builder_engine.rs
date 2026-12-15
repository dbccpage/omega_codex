use crate::obstruction_engine::engines::chain_builder_engine::{ChainBuildError, ChainBuilder};
use crate::obstruction_engine::types::{Chain1, Cycle1, CycleError, FinitePosetGraph};

/// Builder utility for constructing Cycle1 over a FinitePosetGraph.
///
/// A 1-cycle is a Chain1 in ker ∂₁ (zero boundary / zero divergence).
/// Z₁(G; ℝ) = ker ∂₁ ⊂ C₁(G; ℝ).
pub struct CycleBuilder;

const CYCLE_ZERO_TOL: f64 = 1e-12;

impl CycleBuilder {
    /// Validate a Chain1 as a Cycle1.
    /// Checks that ∂₁c = 0 (boundary has zero ℓ¹ norm within tolerance).
    pub fn cycle1_from_chain(
        graph: &FinitePosetGraph,
        chain: Chain1,
    ) -> Result<Cycle1, CycleError> {
        let boundary = ChainBuilder::boundary(graph, &chain);
        let boundary_norm = boundary.coefficients().iter().map(|c| c.abs()).sum::<f64>();
        if boundary_norm >= CYCLE_ZERO_TOL {
            return Err(CycleError::NonZeroBoundary { boundary_norm });
        }
        Ok(Cycle1::from_verified(chain))
    }

    /// Build a Cycle1 directly from edge coefficients, validating both
    /// dimension compatibility and the cycle condition ∂c = 0.
    pub fn cycle1_from_coefficients(
        graph: &FinitePosetGraph,
        coefficients: Vec<f64>,
    ) -> Result<Cycle1, CycleBuildError> {
        let chain = ChainBuilder::chain1(graph, coefficients)?;
        Ok(Self::cycle1_from_chain(graph, chain)?)
    }

    /// Extract the fundamental cycle basis of a graph.
    ///
    /// Uses a spanning tree: for each non-tree edge, the unique path
    /// in the tree plus that edge forms a fundamental cycle.
    /// Returns β₁ = |E| - |V| + components independent cycles.
    pub fn cycle_basis(graph: &FinitePosetGraph) -> Vec<Cycle1> {
        let n = graph.num_nodes();
        let m = graph.num_edges();
        if n == 0 || m == 0 {
            return Vec::new();
        }

        // Build adjacency with edge indices for BFS spanning tree
        let mut adj: Vec<Vec<(usize, usize)>> = vec![vec![]; n];
        graph
            .edges()
            .iter()
            .enumerate()
            .for_each(|(e_idx, &(u, v))| {
                adj[u].push((v, e_idx));
                adj[v].push((u, e_idx));
            });

        // BFS spanning tree
        let mut parent: Vec<Option<(usize, usize)>> = vec![None; n]; // (parent_node, edge_idx)
        let mut visited = vec![false; n];
        let mut tree_edges = vec![false; m];
        let mut queue = std::collections::VecDeque::new();

        // Multi-component BFS
        (0..n).for_each(|start| {
            if visited[start] {
                return;
            }
            visited[start] = true;
            queue.push_back(start);
            while let Some(v) = queue.pop_front() {
                adj[v].iter().for_each(|&(w, e_idx)| {
                    if !visited[w] {
                        visited[w] = true;
                        parent[w] = Some((v, e_idx));
                        tree_edges[e_idx] = true;
                        queue.push_back(w);
                    }
                });
            }
        });

        // For each non-tree edge, trace the fundamental cycle
        (0..m)
            .filter(|&e_idx| !tree_edges[e_idx])
            .filter_map(|e_idx| {
                let (u, v) = graph.edges()[e_idx];
                let mut coefficients = vec![0.0; m];

                // The non-tree edge itself
                coefficients[e_idx] = 1.0;

                // Trace paths from u and v to their LCA in the tree
                let path_u = Self::path_to_root(u, &parent);
                let path_v = Self::path_to_root(v, &parent);

                // Find LCA
                let set_u: std::collections::HashSet<usize> =
                    path_u.iter().map(|&(node, _)| node).collect();
                let lca = path_v
                    .iter()
                    .find(|&&(node, _)| set_u.contains(&node))
                    .map(|&(node, _)| node)
                    .unwrap_or(u);

                // Add tree edges from u to LCA (forward direction)
                path_u
                    .iter()
                    .take_while(|&&(node, _)| node != lca)
                    .for_each(|&(_, edge_opt)| {
                        if let Some(edge) = edge_opt {
                            coefficients[edge] = 1.0;
                        }
                    });

                // Add tree edges from v to LCA (reverse direction)
                path_v
                    .iter()
                    .take_while(|&&(node, _)| node != lca)
                    .for_each(|&(_, edge_opt)| {
                        if let Some(edge) = edge_opt {
                            coefficients[edge] = -1.0;
                        }
                    });

                ChainBuilder::chain1(graph, coefficients)
                    .ok()
                    .map(|chain| Cycle1::from_verified(chain))
            })
            .collect()
    }

    /// Trace the path from a node to the tree root, returning (node, edge_to_parent).
    fn path_to_root(
        start: usize,
        parent: &[Option<(usize, usize)>],
    ) -> Vec<(usize, Option<usize>)> {
        let mut path = Vec::new();
        let mut current = start;
        loop {
            match parent[current] {
                Some((p, e)) => {
                    path.push((current, Some(e)));
                    current = p;
                }
                None => {
                    path.push((current, None));
                    break;
                }
            }
        }
        path
    }
}

/// Combined error for cycle construction from raw coefficients.
#[derive(Debug, Clone, PartialEq, thiserror::Error)]
pub enum CycleBuildError {
    #[error(transparent)]
    ChainBuildError(#[from] ChainBuildError),
    #[error(transparent)]
    CycleError(#[from] CycleError),
}
