use std::collections::HashMap;

use crate::obstruction_engine::types::finite_poset_graph::{FinitePosetGraph, FinitePosetGraphError};

// ============================================================================
// Error types for named-edge resolution
// ============================================================================

#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
pub enum NamedEdgeResolutionError {
    #[error("missing node name in edge endpoint: {0}")]
    MissingNodeName(String),
    #[error("duplicate node name: {0}")]
    DuplicateNode(String),
    #[error("self-loop at named node: {0}")]
    SelfLoop(String),
    #[error("graph construction error: {0}")]
    GraphError(#[from] FinitePosetGraphError),
}

// ============================================================================
// Canonical Builder
// ============================================================================

pub struct FinitePosetGraphBuilder;

impl FinitePosetGraphBuilder {
    /// Canonical constructor: pre-indexed nodes, name map, and indexed edges.
    /// Delegates directly to `FinitePosetGraph::new()`.
    pub fn build(
        nodes: Vec<String>,
        node_index: HashMap<String, usize>,
        edges: Vec<(usize, usize)>,
    ) -> Result<FinitePosetGraph, FinitePosetGraphError> {
        FinitePosetGraph::new(nodes, node_index, edges)
    }

    /// Construct from named nodes and named edge pairs.
    /// Resolves string names to indices, then delegates to canonical constructor.
    pub fn from_named(
        nodes: Vec<String>,
        named_edges: &[(String, String)],
    ) -> Result<FinitePosetGraph, NamedEdgeResolutionError> {
        let mut node_index = HashMap::with_capacity(nodes.len());
        for (idx, name) in nodes.iter().enumerate() {
            if node_index.insert(name.clone(), idx).is_some() {
                return Err(NamedEdgeResolutionError::DuplicateNode(name.clone()));
            }
        }

        let mut edges = Vec::with_capacity(named_edges.len());
        for (src, dst) in named_edges {
            if src == dst {
                return Err(NamedEdgeResolutionError::SelfLoop(src.clone()));
            }
            let u = *node_index
                .get(src)
                .ok_or_else(|| NamedEdgeResolutionError::MissingNodeName(src.clone()))?;
            let v = *node_index
                .get(dst)
                .ok_or_else(|| NamedEdgeResolutionError::MissingNodeName(dst.clone()))?;
            edges.push((u, v));
        }

        Ok(FinitePosetGraph::new(nodes, node_index, edges)?)
    }

    /// Construct from anonymous indexed edges.
    /// Generates synthetic node names ("n0", "n1", ...).
    pub fn from_anonymous(
        num_nodes: usize,
        edges: Vec<(usize, usize)>,
    ) -> Result<FinitePosetGraph, FinitePosetGraphError> {
        let nodes: Vec<String> = (0..num_nodes).map(|i| format!("n{}", i)).collect();
        let node_index: HashMap<String, usize> = nodes
            .iter()
            .enumerate()
            .map(|(i, name)| (name.clone(), i))
            .collect();
        FinitePosetGraph::new(nodes, node_index, edges)
    }

    // ========================================================================
    // Shape Constructors
    // ========================================================================

    /// Build an N-node cycle (ring graph).
    /// Nodes: "v0", "v1", ..., "v{N-1}"
    /// Edges: v0→v1, v1→v2, ..., v{N-1}→v0
    pub fn ring(n: usize) -> Result<FinitePosetGraph, NamedEdgeResolutionError> {
        let nodes: Vec<String> = (0..n).map(|i| format!("v{}", i)).collect();
        let named_edges: Vec<(String, String)> = (0..n)
            .map(|i| (format!("v{}", i), format!("v{}", (i + 1) % n)))
            .collect();
        Self::from_named(nodes, &named_edges)
    }

    /// Build a linear chain (path graph).
    /// Nodes: "v0", "v1", ..., "v{N-1}"
    /// Edges: v0→v1, v1→v2, ..., v{N-2}→v{N-1}
    pub fn chain(n: usize) -> Result<FinitePosetGraph, NamedEdgeResolutionError> {
        let nodes: Vec<String> = (0..n).map(|i| format!("v{}", i)).collect();
        let named_edges: Vec<(String, String)> = (0..n.saturating_sub(1))
            .map(|i| (format!("v{}", i), format!("v{}", i + 1)))
            .collect();
        Self::from_named(nodes, &named_edges)
    }

    /// Build a cycle graph from indexed edges (anonymous nodes).
    pub fn cycle_graph(n: usize) -> Result<FinitePosetGraph, FinitePosetGraphError> {
        if n < 2 {
            return Err(FinitePosetGraphError::SelfLoop(0));
        }
        let edges: Vec<(usize, usize)> = (0..n).map(|i| (i, (i + 1) % n)).collect();
        Self::from_anonymous(n, edges)
    }

    /// Build a triangulated torus.
    /// Grid of (rows x cols) with periodic boundary conditions, triangulated.
    pub fn torus(rows: usize, cols: usize) -> Result<FinitePosetGraph, NamedEdgeResolutionError> {
        let name = |r: usize, c: usize| format!("v{}_{}", r, c);

        let nodes: Vec<String> = (0..rows)
            .flat_map(|r| (0..cols).map(move |c| name(r, c)))
            .collect();

        let named_edges: Vec<(String, String)> = (0..rows)
            .flat_map(|r| {
                (0..cols).flat_map(move |c| {
                    vec![
                        (name(r, c), name(r, (c + 1) % cols)),
                        (name(r, c), name((r + 1) % rows, c)),
                        (name(r, c), name((r + 1) % rows, (c + 1) % cols)),
                    ]
                })
            })
            .collect();

        Self::from_named(nodes, &named_edges)
    }

    /// Build a graph with planted frustration: a bipartite ladder with an
    /// embedded odd cycle of length `cycle_len`.
    pub fn planted_frustration(
        n: usize,
        cycle_len: usize,
    ) -> Result<FinitePosetGraph, NamedEdgeResolutionError> {
        assert!(
            cycle_len >= 3 && cycle_len % 2 == 1,
            "cycle_len must be odd and >= 3"
        );
        assert!(n >= 2, "chain must have at least 2 nodes");

        let chain_nodes: Vec<String> = (0..n).map(|i| format!("v{}", i)).collect();
        let cycle_nodes: Vec<String> = (0..cycle_len).map(|i| format!("c{}", i)).collect();
        let nodes: Vec<String> = chain_nodes.into_iter().chain(cycle_nodes).collect();

        let chain_edges: Vec<(String, String)> = (0..n.saturating_sub(1))
            .map(|i| (format!("v{}", i), format!("v{}", i + 1)))
            .collect();

        let cycle_edges: Vec<(String, String)> =
            std::iter::once(("v0".to_string(), "c0".to_string()))
                .chain(
                    (0..cycle_len.saturating_sub(1))
                        .map(|i| (format!("c{}", i), format!("c{}", i + 1))),
                )
                .chain(std::iter::once((
                    format!("c{}", cycle_len - 1),
                    "v0".to_string(),
                )))
                .collect();

        let named_edges: Vec<(String, String)> =
            chain_edges.into_iter().chain(cycle_edges).collect();
        Self::from_named(nodes, &named_edges)
    }
}
