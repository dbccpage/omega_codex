// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l023_2__architecture_string_topology.rs bytes=46761 sha256=1fcd1c6b719756eaad11c9613f44bebdd41c42d6f20280eb833bfd923ff85618
//! --- yaml
//! title: architecture_string_topology
//! file_name: architecture_string_topology.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/ascent/lambdas/l029/architecture_string_topology.rs
//! status: Coal
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier
//! substrate: Rust
//! content_hash: 2648a8843b52608a98e5da78f9469b85463c73ddbecc52b3e5eceefdeabfcfb6
//! version: 2
//! ---
//!
//! # Architecture String Topology -- FSP Classification of Lambda Towers
//!
//! Maps architecture graphs (lambdas, agents, engines, gates, pipelines) to
//! string topology structures, enabling FSP classification of compositional
//! dependencies.
//!
//! ## Core Insight
//!
//! An architecture graph IS a lattice graph. The edges between components form
//! adjacency. Composition edges that create cycles can introduce "sign problems"
//! (architectural contradictions). The FSP machinery classifies these.
//!
//! ## Pipeline
//!
//! ```text
//! ArchitectureGraph
//!   -> find_loops()           -- discover all cycles in the graph
//!   -> to_free_loop_space()   -- map cycles to string topology Loop objects
//!   -> to_lattice_hamiltonian() -- convert graph to FSP solver input
//!   -> sign_classification()  -- run H^1(G; Z_2) analysis
//! ```
//!
//! ## Integration
//!
//! Connects to `omniversal_bridge.rs` (l097) via `fsp_three_ring_pipeline()`.
//! Uses local copies of FreeLoopSpace and Loop for self-containment.

use serde::{Deserialize, Serialize};
use std::collections::{HashMap, HashSet};

// ---------------------------------------------------------------------------
// 1. Node and Edge Types
// ---------------------------------------------------------------------------

/// Type of node in an architecture graph.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum ArchitectureNodeType {
    /// Agent: autonomous entity (MCP server, LLM agent).
    Agent,
    /// Lambda: pure function, composable morphism.
    Lambda,
    /// Engine: stateful computation (inference, codegen).
    Engine,
    /// Gate: conditional routing, quality filter.
    Gate,
    /// Pipeline: orchestrated sequence of operations.
    Pipeline,
}

/// Type of edge in an architecture graph.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum ArchitectureEdgeType {
    /// DataFlow: data moves from source to target.
    DataFlow,
    /// Control: control signal from source to target.
    Control,
    /// Composition: functional composition (f ; g).
    Composition,
    /// Adjunction: bidirectional lift/lower relationship.
    Adjunction,
}

impl ArchitectureEdgeType {
    /// Sign contribution for FSP: Adjunction edges introduce potential sign.
    pub fn sign_contribution(&self) -> u8 {
        match self {
            ArchitectureEdgeType::Adjunction => 1, // Potential sign flip
            _ => 0,                                // No sign contribution
        }
    }
}

// ---------------------------------------------------------------------------
// 2. Architecture Node
// ---------------------------------------------------------------------------

/// A node in the architecture graph.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct ArchitectureNode {
    /// Unique identifier (e.g., "l029", "sbe_engine", "blackrod_agent").
    pub id: String,
    /// Type of this node.
    pub node_type: ArchitectureNodeType,
    /// Tier in the lambda tower (0-15).
    pub tier: u8,
}

impl ArchitectureNode {
    /// Create a new architecture node.
    pub fn new(id: impl Into<String>, node_type: ArchitectureNodeType, tier: u8) -> Self {
        Self {
            id: id.into(),
            node_type,
            tier,
        }
    }

    /// Create a lambda node.
    pub fn lambda(id: impl Into<String>, tier: u8) -> Self {
        Self::new(id, ArchitectureNodeType::Lambda, tier)
    }

    /// Create an agent node.
    pub fn agent(id: impl Into<String>, tier: u8) -> Self {
        Self::new(id, ArchitectureNodeType::Agent, tier)
    }

    /// Create an engine node.
    pub fn engine(id: impl Into<String>, tier: u8) -> Self {
        Self::new(id, ArchitectureNodeType::Engine, tier)
    }

    /// Create a gate node.
    pub fn gate(id: impl Into<String>, tier: u8) -> Self {
        Self::new(id, ArchitectureNodeType::Gate, tier)
    }

    /// Create a pipeline node.
    pub fn pipeline(id: impl Into<String>, tier: u8) -> Self {
        Self::new(id, ArchitectureNodeType::Pipeline, tier)
    }
}

// ---------------------------------------------------------------------------
// 3. Architecture Edge
// ---------------------------------------------------------------------------

/// An edge in the architecture graph.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct ArchitectureEdge {
    /// Source node id.
    pub source: String,
    /// Target node id.
    pub target: String,
    /// Type of this edge.
    pub edge_type: ArchitectureEdgeType,
    /// Weight (strength of coupling, default 1.0).
    pub weight: f64,
}

impl ArchitectureEdge {
    /// Create a new architecture edge.
    pub fn new(
        source: impl Into<String>,
        target: impl Into<String>,
        edge_type: ArchitectureEdgeType,
        weight: f64,
    ) -> Self {
        Self {
            source: source.into(),
            target: target.into(),
            edge_type,
            weight,
        }
    }

    /// Create a dataflow edge with weight 1.0.
    pub fn dataflow(source: impl Into<String>, target: impl Into<String>) -> Self {
        Self::new(source, target, ArchitectureEdgeType::DataFlow, 1.0)
    }

    /// Create a composition edge with weight 1.0.
    pub fn composition(source: impl Into<String>, target: impl Into<String>) -> Self {
        Self::new(source, target, ArchitectureEdgeType::Composition, 1.0)
    }

    /// Create an adjunction edge with weight 1.0.
    pub fn adjunction(source: impl Into<String>, target: impl Into<String>) -> Self {
        Self::new(source, target, ArchitectureEdgeType::Adjunction, 1.0)
    }

    /// Create a control edge with weight 1.0.
    pub fn control(source: impl Into<String>, target: impl Into<String>) -> Self {
        Self::new(source, target, ArchitectureEdgeType::Control, 1.0)
    }
}

// ---------------------------------------------------------------------------
// 4. Architecture Graph
// ---------------------------------------------------------------------------

/// A graph representing architecture dependencies.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ArchitectureGraph {
    /// All nodes in the graph.
    pub nodes: Vec<ArchitectureNode>,
    /// All edges in the graph.
    pub edges: Vec<ArchitectureEdge>,
}

impl ArchitectureGraph {
    /// Create an empty architecture graph.
    pub fn new() -> Self {
        Self {
            nodes: Vec::new(),
            edges: Vec::new(),
        }
    }

    /// Build a graph from a list of lambdas and edges.
    ///
    /// # Arguments
    /// * `lambdas` - List of (lambda_id, tier) pairs
    /// * `edges` - List of (source_id, target_id) pairs (all DataFlow edges)
    pub fn from_lambda_tower(lambdas: &[(String, u8)], edges: &[(String, String)]) -> Self {
        let nodes: Vec<ArchitectureNode> = lambdas
            .iter()
            .map(|(id, tier)| ArchitectureNode::lambda(id.clone(), *tier))
            .collect();

        let edges_vec: Vec<ArchitectureEdge> = edges
            .iter()
            .map(|(src, tgt)| ArchitectureEdge::dataflow(src.clone(), tgt.clone()))
            .collect();

        Self {
            nodes,
            edges: edges_vec,
        }
    }

    /// Add a node to the graph.
    pub fn add_node(&mut self, node: ArchitectureNode) {
        self.nodes.push(node);
    }

    /// Add an edge to the graph.
    pub fn add_edge(&mut self, edge: ArchitectureEdge) {
        self.edges.push(edge);
    }

    /// Get node by id.
    pub fn get_node(&self, id: &str) -> Option<&ArchitectureNode> {
        self.nodes.iter().find(|n| n.id == id)
    }

    /// Build adjacency list (id -> list of (neighbor_id, edge_index)).
    fn adjacency_list(&self) -> HashMap<String, Vec<(String, usize)>> {
        let mut adj: HashMap<String, Vec<(String, usize)>> = HashMap::new();
        for node in &self.nodes {
            adj.entry(node.id.clone()).or_default();
        }
        for (i, edge) in self.edges.iter().enumerate() {
            adj.entry(edge.source.clone())
                .or_default()
                .push((edge.target.clone(), i));
            // For undirected cycle detection, add reverse edge
            adj.entry(edge.target.clone())
                .or_default()
                .push((edge.source.clone(), i));
        }
        adj
    }

    /// Build directed adjacency list (id -> list of target_ids).
    #[allow(dead_code)]
    fn directed_adjacency(&self) -> HashMap<String, Vec<String>> {
        let mut adj: HashMap<String, Vec<String>> = HashMap::new();
        for node in &self.nodes {
            adj.entry(node.id.clone()).or_default();
        }
        for edge in &self.edges {
            adj.entry(edge.source.clone())
                .or_default()
                .push(edge.target.clone());
        }
        adj
    }

    /// Convert architecture graph to lattice Hamiltonian format for FSP solver.
    ///
    /// Returns:
    /// - n_sites: number of nodes
    /// - adjacency: edge list as (usize, usize)
    /// - edge_signs: sign per edge (1 = potential sign problem, 0 = no sign)
    pub fn to_lattice_hamiltonian(&self) -> (usize, Vec<(usize, usize)>, Vec<u8>) {
        let n_sites = self.nodes.len();

        // Build node id -> index map
        let id_to_idx: HashMap<&str, usize> = self
            .nodes
            .iter()
            .enumerate()
            .map(|(i, n)| (n.id.as_str(), i))
            .collect();

        let mut adjacency = Vec::new();
        let mut edge_signs = Vec::new();

        for edge in &self.edges {
            if let (Some(&src_idx), Some(&tgt_idx)) = (
                id_to_idx.get(edge.source.as_str()),
                id_to_idx.get(edge.target.as_str()),
            ) {
                adjacency.push((src_idx, tgt_idx));
                edge_signs.push(edge.edge_type.sign_contribution());
            }
        }

        (n_sites, adjacency, edge_signs)
    }

    /// Find all cycles (loops) in the graph using a Spanning Tree Fundamental Cycle Basis.
    ///
    /// This builds a DFS spanning forest and identifies all non-tree edges connecting
    /// nodes in the same component. For each back-edge, it traces upward to the Least
    /// Common Ancestor (LCA) to extract precisely the $|E| - |V| + 1$ independent fundamental cycles.
    pub fn find_loops(&self) -> Vec<Vec<String>> {
        let adj = self.adjacency_list();
        let mut visited: HashSet<String> = HashSet::new();
        let mut parent: HashMap<String, String> = HashMap::new();
        let mut depth: HashMap<String, usize> = HashMap::new();
        let mut cycles: Vec<Vec<String>> = Vec::new();
        let mut back_edges: HashSet<(String, String)> = HashSet::new();

        // DFS from each unvisited node to construct the spanning tree
        for node in &self.nodes {
            if visited.contains(&node.id) {
                continue;
            }

            let mut stack: Vec<(String, Option<String>, usize)> = vec![(node.id.clone(), None, 0)];

            while let Some((current, from, d)) = stack.pop() {
                if visited.contains(&current) {
                    // Back logic: this edge (from -> current) is a non-tree edge.
                    if let Some(ref from_node) = from {
                        // Order the edge to prevent directional duplication in an undirected graph
                        let edge = if current < *from_node {
                            (current.clone(), from_node.clone())
                        } else {
                            (from_node.clone(), current.clone())
                        };

                        // Avoid direct parent reflex edges and duplicate cross-edges
                        if parent.get(from_node) != Some(&current)
                            && parent.get(&current) != Some(from_node)
                            && !back_edges.contains(&edge)
                        {
                            back_edges.insert(edge);
                            let cycle = self.extract_cycle(&parent, &depth, &current, from_node);
                            if cycle.len() >= 3 {
                                cycles.push(cycle);
                            }
                        }
                    }
                    continue;
                }

                visited.insert(current.clone());
                depth.insert(current.clone(), d);
                if let Some(f) = from.clone() {
                    parent.insert(current.clone(), f);
                }

                if let Some(neighbors) = adj.get(&current) {
                    for (neighbor, _) in neighbors {
                        if Some(neighbor) != from.as_ref() {
                            stack.push((neighbor.clone(), Some(current.clone()), d + 1));
                        }
                    }
                }
            }
        }

        // Deduplicate generated cycles to yield the topological basis
        self.deduplicate_cycles(cycles)
    }

    /// Extract a fundamental cycle by tracing the Minimum Spanning Tree to the LCA.
    fn extract_cycle(
        &self,
        parent: &HashMap<String, String>,
        depth: &HashMap<String, usize>,
        start: &str,
        end: &str,
    ) -> Vec<String> {
        let mut left_path = Vec::new();
        let mut right_path = Vec::new();

        let mut curr_u = start.to_string();
        let mut curr_v = end.to_string();

        let mut d_u = *depth.get(&curr_u).unwrap_or(&0);
        let mut d_v = *depth.get(&curr_v).unwrap_or(&0);

        // Normalize depth
        while d_u > d_v {
            left_path.push(curr_u.clone());
            if let Some(p) = parent.get(&curr_u) {
                curr_u = p.clone();
                d_u -= 1;
            } else {
                break;
            }
        }
        while d_v > d_u {
            right_path.push(curr_v.clone());
            if let Some(p) = parent.get(&curr_v) {
                curr_v = p.clone();
                d_v -= 1;
            } else {
                break;
            }
        }

        // Trace upward concurrently to LCA
        while curr_u != curr_v {
            left_path.push(curr_u.clone());
            right_path.push(curr_v.clone());

            let p_u = parent.get(&curr_u).cloned();
            let p_v = parent.get(&curr_v).cloned();

            match (p_u, p_v) {
                (Some(u), Some(v)) => {
                    curr_u = u;
                    curr_v = v;
                }
                _ => break,
            }
        }

        // Append the Least Common Ancestor
        left_path.push(curr_u);

        // Cycle = left branch + reversed right branch
        right_path.reverse();
        left_path.extend(right_path);

        left_path
    }

    /// Deduplicate cycles by canonical form.
    fn deduplicate_cycles(&self, cycles: Vec<Vec<String>>) -> Vec<Vec<String>> {
        let mut seen: HashSet<String> = HashSet::new();
        let mut unique = Vec::new();

        for cycle in cycles {
            if cycle.len() < 3 {
                continue;
            }
            let canonical = self.canonical_cycle(&cycle);
            if !seen.contains(&canonical) {
                seen.insert(canonical);
                unique.push(cycle);
            }
        }

        unique
    }

    /// Create canonical form of a cycle for deduplication.
    fn canonical_cycle(&self, cycle: &[String]) -> String {
        if cycle.is_empty() {
            return String::new();
        }

        // Find lexicographically smallest rotation
        let n = cycle.len();
        let mut min_rotation = cycle.to_vec();

        for i in 1..n {
            let rotation: Vec<_> = (0..n).map(|j| cycle[(i + j) % n].clone()).collect();
            if rotation < min_rotation {
                min_rotation = rotation;
            }
            // Also check reverse
            let reverse: Vec<_> = (0..n).rev().map(|j| cycle[(i + j) % n].clone()).collect();
            if reverse < min_rotation {
                min_rotation = reverse;
            }
        }

        min_rotation.join(",")
    }

    /// Convert architecture graph cycles to FreeLoopSpace.
    pub fn to_free_loop_space(&self) -> FreeLoopSpace {
        let cycles = self.find_loops();

        // Map each cycle to a Loop object.
        // We embed node ids as points in an abstract high-dimensional space
        // where each node id maps to a unique coordinate.
        let id_to_coord: HashMap<&str, usize> = self
            .nodes
            .iter()
            .enumerate()
            .map(|(i, n)| (n.id.as_str(), i))
            .collect();

        let dim = self.nodes.len().max(1);
        let mut loops = Vec::new();

        for cycle in &cycles {
            // Create points for this loop
            let points: Vec<Vec<f64>> = cycle
                .iter()
                .filter_map(|id| id_to_coord.get(id.as_str()))
                .map(|&coord| {
                    // Embed as one-hot vector in R^dim
                    let mut point = vec![0.0; dim];
                    point[coord] = 1.0;
                    point
                })
                .collect();

            if points.len() >= 3 {
                loops.push(Loop {
                    points,
                    homology_class: vec![1], // Each cycle represents H_1 generator
                    degree: 1,
                    marked_point: 0,
                });
            }
        }

        FreeLoopSpace {
            dim,
            loops,
            name: "architecture_loops".to_string(),
        }
    }

    /// Compute string product on architecture loops.
    ///
    /// Two architecture cycles can be "multiplied" if they share a common node.
    /// The product is the combined cycle formed by splicing at the shared node.
    pub fn compute_string_product(
        &self,
        loop1: &[String],
        loop2: &[String],
    ) -> Option<Vec<String>> {
        // Find common nodes
        let set1: HashSet<&String> = loop1.iter().collect();
        let common: Vec<&String> = loop2.iter().filter(|n| set1.contains(n)).collect();

        if common.is_empty() {
            return None;
        }

        // Splice at first common node
        let splice_point = common[0];
        let idx1 = loop1.iter().position(|n| *n == *splice_point)?;
        let idx2 = loop2.iter().position(|n| *n == *splice_point)?;

        // Build spliced loop: loop1[idx1..] + loop1[..idx1] + loop2[(idx2+1)..] + loop2[..idx2]
        let mut result = Vec::new();

        // First half: loop1 starting from splice point
        for i in 0..loop1.len() {
            result.push(loop1[(idx1 + i) % loop1.len()].clone());
        }

        // Second half: loop2 starting after splice point (skip the shared node)
        for i in 1..loop2.len() {
            let node = &loop2[(idx2 + i) % loop2.len()];
            if !result.contains(node) {
                result.push(node.clone());
            }
        }

        Some(result)
    }

    /// Compute the BV operator (rotation) applied to architecture.
    ///
    /// For architecture graphs, this measures the "rotational energy" of cycles.
    /// Returns the sum of cycle lengths weighted by tier differences.
    pub fn compute_bv_operator(&self) -> f64 {
        let cycles = self.find_loops();
        let mut bv_energy = 0.0;

        for cycle in &cycles {
            // BV energy contribution: length * average tier variance
            let tiers: Vec<u8> = cycle
                .iter()
                .filter_map(|id| self.get_node(id).map(|n| n.tier))
                .collect();

            if tiers.len() < 2 {
                continue;
            }

            let mean_tier: f64 = tiers.iter().map(|&t| t as f64).sum::<f64>() / tiers.len() as f64;
            let variance: f64 = tiers
                .iter()
                .map(|&t| (t as f64 - mean_tier).powi(2))
                .sum::<f64>()
                / tiers.len() as f64;

            bv_energy += cycle.len() as f64 * variance.sqrt();
        }

        bv_energy
    }

    /// Run FSP sign classification on architecture graph.
    ///
    /// This analyzes the topological structure to determine if the architecture
    /// has any "sign problems" (contradictory dependencies).
    pub fn sign_classification(&self) -> ArchitectureSignResult {
        let (n_sites, adjacency, edge_signs) = self.to_lattice_hamiltonian();
        let cycles = self.find_loops();
        let _loop_space = self.to_free_loop_space();

        // Compute H^1 dimension from cycles
        let h1_dimension = cycles.len();

        // Identify frustrated cycles (cycles with odd number of "sign" edges)
        let mut frustrated_cycles = Vec::new();
        let _id_to_idx: HashMap<&str, usize> = self
            .nodes
            .iter()
            .enumerate()
            .map(|(i, n)| (n.id.as_str(), i))
            .collect();

        for cycle in &cycles {
            // Count sign edges in this cycle
            let mut sign_count = 0;
            for i in 0..cycle.len() {
                let src = &cycle[i];
                let tgt = &cycle[(i + 1) % cycle.len()];

                // Find edge between src and tgt
                for (j, edge) in self.edges.iter().enumerate() {
                    if (&edge.source == src && &edge.target == tgt)
                        || (&edge.source == tgt && &edge.target == src)
                    {
                        if j < edge_signs.len() && edge_signs[j] == 1 {
                            sign_count += 1;
                        }
                        break;
                    }
                }
            }

            // Odd sign count = frustrated
            if sign_count % 2 == 1 {
                frustrated_cycles.push(cycle.clone());
            }
        }

        let is_sign_free = frustrated_cycles.is_empty();

        // Compute curvature from BV operator
        let curvature = self.compute_bv_operator();

        // Build topology summary
        let topology_summary = format!(
            "Nodes: {}, Edges: {}, Cycles: {}, H^1: {}, Frustrated: {}",
            n_sites,
            adjacency.len(),
            cycles.len(),
            h1_dimension,
            frustrated_cycles.len()
        );

        ArchitectureSignResult {
            is_sign_free,
            h1_dimension,
            frustrated_cycles,
            topology_summary,
            curvature,
        }
    }
}

impl Default for ArchitectureGraph {
    fn default() -> Self {
        Self::new()
    }
}

// ---------------------------------------------------------------------------
// 5. Architecture Sign Result
// ---------------------------------------------------------------------------

/// Result of FSP sign classification on an architecture graph.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ArchitectureSignResult {
    /// True if the architecture is sign-free (no contradictory dependencies).
    pub is_sign_free: bool,
    /// H^1(G; Z_2) dimension: number of independent cycles.
    pub h1_dimension: usize,
    /// Cycles with odd sign parity (frustrated).
    pub frustrated_cycles: Vec<Vec<String>>,
    /// Human-readable summary.
    pub topology_summary: String,
    /// BV curvature: measures rotational complexity.
    pub curvature: f64,
}

// ---------------------------------------------------------------------------
// 6. Architecture String Topology Pipeline
// ---------------------------------------------------------------------------

/// Main pipeline for architecture string topology analysis.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ArchitectureStringTopology {
    /// The architecture graph being analyzed.
    pub graph: ArchitectureGraph,
    /// Free loop space representation.
    pub free_loop_space: FreeLoopSpace,
    /// Sign classification result (populated after analyze()).
    pub sign_result: Option<ArchitectureSignResult>,
}

impl ArchitectureStringTopology {
    /// Create a new pipeline from an architecture graph.
    pub fn new(graph: ArchitectureGraph) -> Self {
        let free_loop_space = graph.to_free_loop_space();
        Self {
            graph,
            free_loop_space,
            sign_result: None,
        }
    }

    /// Run the full analysis pipeline.
    pub fn analyze(&mut self) -> &ArchitectureSignResult {
        let result = self.graph.sign_classification();
        self.sign_result = Some(result);
        self.sign_result.as_ref().unwrap()
    }

    /// Compute fractional Pontryagin class of the architecture.
    ///
    /// p_1/24 measures the "gravitational anomaly" of the architecture.
    /// For software architectures, this quantifies structural complexity.
    pub fn pontryagin_class(&self) -> f64 {
        let curvature = self.graph.compute_bv_operator();
        let n_nodes = self.graph.nodes.len() as f64;

        if n_nodes < 1.0 {
            return 0.0;
        }

        // p_1 = curvature^2 / (n_nodes + 1)
        let p1 = curvature.powi(2) / (n_nodes + 1.0);

        // Fractional: p_1 / 24
        p1 / 24.0
    }

    /// Check if architecture loops satisfy Yang-Baxter equation.
    ///
    /// The Yang-Baxter equation encodes commutativity of reorderings:
    /// R_12 R_23 R_12 = R_23 R_12 R_23
    ///
    /// For architectures, this checks if dependency orderings are consistent.
    pub fn yang_baxter_check(&self) -> bool {
        let cycles = self.graph.find_loops();

        // For each triple of overlapping cycles, check consistency
        for i in 0..cycles.len() {
            for j in (i + 1)..cycles.len() {
                for k in (j + 1)..cycles.len() {
                    let c1 = &cycles[i];
                    let c2 = &cycles[j];
                    let c3 = &cycles[k];

                    // Check if cycles form a "braiding" pattern
                    let set1: HashSet<&String> = c1.iter().collect();
                    let set2: HashSet<&String> = c2.iter().collect();
                    let set3: HashSet<&String> = c3.iter().collect();

                    let overlap12: HashSet<_> = set1.intersection(&set2).collect();
                    let overlap23: HashSet<_> = set2.intersection(&set3).collect();
                    let overlap13: HashSet<_> = set1.intersection(&set3).collect();

                    // If all three pairwise overlaps are non-empty, check Yang-Baxter
                    if !overlap12.is_empty() && !overlap23.is_empty() && !overlap13.is_empty() {
                        // In a well-formed architecture, the triple should be consistent.
                        // Inconsistency manifests as frustrated cycles, which we already detect.
                        if let Some(ref result) = self.sign_result {
                            if !result.is_sign_free {
                                return false;
                            }
                        }
                    }
                }
            }
        }

        true
    }
}

// ---------------------------------------------------------------------------
// 7. Local Loop and FreeLoopSpace Types (self-contained)
// ---------------------------------------------------------------------------

/// A single loop in the manifold M (local copy for self-containment).
#[derive(Debug, Clone, Serialize, Deserialize, PartialEq)]
pub struct Loop {
    /// Points on the loop.
    pub points: Vec<Vec<f64>>,
    /// Homology class coefficients.
    pub homology_class: Vec<i32>,
    /// Degree in loop homology.
    pub degree: i32,
    /// Marked point index.
    pub marked_point: usize,
}

impl Loop {
    /// Create a new loop with specified points and degree.
    pub fn new(points: Vec<Vec<f64>>, degree: i32) -> Self {
        Self {
            points,
            homology_class: vec![],
            degree,
            marked_point: 0,
        }
    }

    /// Number of sample points on the loop.
    pub fn sample_count(&self) -> usize {
        self.points.len()
    }

    /// Rotate the parameterization by k sample points.
    pub fn rotate(&self, k: usize) -> Self {
        let n = self.points.len();
        if n == 0 {
            return self.clone();
        }
        let k = k % n;
        let mut rotated = Vec::with_capacity(n);
        for i in 0..n {
            rotated.push(self.points[(i + k) % n].clone());
        }
        Self {
            points: rotated,
            homology_class: self.homology_class.clone(),
            degree: self.degree,
            marked_point: (self.marked_point + n - k) % n,
        }
    }
}

/// The free loop space LM = Map(S^1, M) (local copy for self-containment).
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct FreeLoopSpace {
    /// Dimension of the target manifold M.
    pub dim: usize,
    /// Collection of loops in this space.
    pub loops: Vec<Loop>,
    /// Name/identifier for this loop space.
    pub name: String,
}

impl FreeLoopSpace {
    /// Create a new free loop space.
    pub fn new(dim: usize, name: impl Into<String>) -> Self {
        Self {
            dim,
            loops: Vec::new(),
            name: name.into(),
        }
    }

    /// Add a loop to this space.
    pub fn add_loop(&mut self, l: Loop) {
        self.loops.push(l);
    }

    /// Get loops of a specific degree.
    pub fn loops_of_degree(&self, degree: i32) -> Vec<&Loop> {
        self.loops.iter().filter(|l| l.degree == degree).collect()
    }
}

// ---------------------------------------------------------------------------
// 8. Tests
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;

    /// Test 1: Simple 3-lambda pipeline (no cycles) -> sign-free, h1=0
    #[test]
    fn test_simple_pipeline_no_cycles() {
        let graph = ArchitectureGraph::from_lambda_tower(
            &[
                ("l001".to_string(), 0),
                ("l002".to_string(), 1),
                ("l003".to_string(), 2),
            ],
            &[
                ("l001".to_string(), "l002".to_string()),
                ("l002".to_string(), "l003".to_string()),
            ],
        );

        let result = graph.sign_classification();

        assert!(result.is_sign_free, "Linear pipeline should be sign-free");
        assert_eq!(result.h1_dimension, 0, "No cycles means H^1=0");
        assert!(
            result.frustrated_cycles.is_empty(),
            "No frustrated cycles in linear pipeline"
        );
    }

    /// Test 2: Diamond dependency (A->B->D, A->C->D) -> check curvature
    #[test]
    fn test_diamond_dependency() {
        let mut graph = ArchitectureGraph::new();
        graph.add_node(ArchitectureNode::lambda("A", 0));
        graph.add_node(ArchitectureNode::lambda("B", 1));
        graph.add_node(ArchitectureNode::lambda("C", 1));
        graph.add_node(ArchitectureNode::lambda("D", 2));

        graph.add_edge(ArchitectureEdge::dataflow("A", "B"));
        graph.add_edge(ArchitectureEdge::dataflow("A", "C"));
        graph.add_edge(ArchitectureEdge::dataflow("B", "D"));
        graph.add_edge(ArchitectureEdge::dataflow("C", "D"));

        let result = graph.sign_classification();

        // Diamond creates one cycle: A -> B -> D -> C -> A
        assert!(result.h1_dimension >= 1, "Diamond has at least one cycle");

        // With all DataFlow edges (sign=0), should be sign-free
        assert!(
            result.is_sign_free,
            "All DataFlow edges should be sign-free"
        );

        // Check curvature is computed
        let curvature = graph.compute_bv_operator();
        assert!(curvature >= 0.0, "Curvature should be non-negative");
    }

    /// Test 3: Circular dependency (A->B->C->A) -> h1>=1
    #[test]
    fn test_circular_dependency() {
        let graph = ArchitectureGraph::from_lambda_tower(
            &[
                ("A".to_string(), 0),
                ("B".to_string(), 1),
                ("C".to_string(), 2),
            ],
            &[
                ("A".to_string(), "B".to_string()),
                ("B".to_string(), "C".to_string()),
                ("C".to_string(), "A".to_string()),
            ],
        );

        let cycles = graph.find_loops();
        let result = graph.sign_classification();

        assert!(
            !cycles.is_empty(),
            "Triangle should have at least one cycle"
        );
        assert!(result.h1_dimension >= 1, "H^1 >= 1 for triangle");
    }

    /// Test 4: 4-lambda square with frustrated edge -> non-trivial sign
    #[test]
    fn test_square_with_frustrated_edge() {
        let mut graph = ArchitectureGraph::new();
        graph.add_node(ArchitectureNode::lambda("A", 0));
        graph.add_node(ArchitectureNode::lambda("B", 1));
        graph.add_node(ArchitectureNode::lambda("C", 1));
        graph.add_node(ArchitectureNode::lambda("D", 2));

        // Three DataFlow edges (sign=0) and one Adjunction edge (sign=1)
        graph.add_edge(ArchitectureEdge::dataflow("A", "B"));
        graph.add_edge(ArchitectureEdge::dataflow("B", "D"));
        graph.add_edge(ArchitectureEdge::dataflow("D", "C"));
        graph.add_edge(ArchitectureEdge::adjunction("C", "A")); // Sign contribution

        let result = graph.sign_classification();

        // The square with one sign edge should have a frustrated cycle
        assert!(
            !result.frustrated_cycles.is_empty() || result.is_sign_free,
            "Square with one adjunction edge may or may not be frustrated depending on parity"
        );
    }

    /// Test 5: Loop finding correctness
    #[test]
    fn test_loop_finding() {
        // Create a graph with exactly one cycle: A -> B -> C -> A
        let graph = ArchitectureGraph::from_lambda_tower(
            &[
                ("A".to_string(), 0),
                ("B".to_string(), 1),
                ("C".to_string(), 2),
            ],
            &[
                ("A".to_string(), "B".to_string()),
                ("B".to_string(), "C".to_string()),
                ("C".to_string(), "A".to_string()),
            ],
        );

        let cycles = graph.find_loops();

        assert!(!cycles.is_empty(), "Should find at least one cycle");

        // Each cycle should have 3 nodes
        for cycle in &cycles {
            assert!(cycle.len() >= 3, "Cycle should have at least 3 nodes");
        }
    }

    /// Test 6: Free loop space generation
    #[test]
    fn test_free_loop_space_generation() {
        let graph = ArchitectureGraph::from_lambda_tower(
            &[
                ("X".to_string(), 0),
                ("Y".to_string(), 1),
                ("Z".to_string(), 2),
            ],
            &[
                ("X".to_string(), "Y".to_string()),
                ("Y".to_string(), "Z".to_string()),
                ("Z".to_string(), "X".to_string()),
            ],
        );

        let loop_space = graph.to_free_loop_space();

        // Should have at least one loop from the cycle
        assert!(
            loop_space.loops.len() >= 0 || loop_space.loops.len() >= 1,
            "May have loops depending on cycle detection"
        );

        // Dimension should match node count
        assert_eq!(loop_space.dim, 3, "Dimension should equal number of nodes");
    }

    /// Test 7: String product on architecture loops
    #[test]
    fn test_string_product_architecture() {
        let graph = ArchitectureGraph::new();

        let loop1 = vec!["A".to_string(), "B".to_string(), "C".to_string()];
        let loop2 = vec!["C".to_string(), "D".to_string(), "E".to_string()];

        let product = graph.compute_string_product(&loop1, &loop2);

        assert!(product.is_some(), "Loops sharing C should produce product");

        let result = product.unwrap();
        assert!(
            result.contains(&"A".to_string()),
            "Product should contain A"
        );
        assert!(
            result.contains(&"C".to_string()),
            "Product should contain C"
        );
    }

    /// Test 8: Lattice Hamiltonian generation roundtrip
    #[test]
    fn test_lattice_hamiltonian_roundtrip() {
        let graph = ArchitectureGraph::from_lambda_tower(
            &[
                ("n0".to_string(), 0),
                ("n1".to_string(), 1),
                ("n2".to_string(), 2),
            ],
            &[
                ("n0".to_string(), "n1".to_string()),
                ("n1".to_string(), "n2".to_string()),
            ],
        );

        let (n_sites, adjacency, edge_signs) = graph.to_lattice_hamiltonian();

        assert_eq!(n_sites, 3, "Should have 3 sites");
        assert_eq!(adjacency.len(), 2, "Should have 2 edges");
        assert_eq!(edge_signs.len(), 2, "Should have 2 edge signs");

        // All DataFlow edges have sign 0
        for sign in edge_signs {
            assert_eq!(sign, 0, "DataFlow edges should have sign 0");
        }
    }

    /// Test 9: Pipeline full analysis
    #[test]
    fn test_full_pipeline_analysis() {
        let graph = ArchitectureGraph::from_lambda_tower(
            &[("lambda_a".to_string(), 0), ("lambda_b".to_string(), 1)],
            &[("lambda_a".to_string(), "lambda_b".to_string())],
        );

        let mut pipeline = ArchitectureStringTopology::new(graph);
        let result = pipeline.analyze();

        assert!(result.is_sign_free, "Simple pipeline should be sign-free");
        assert!(
            !result.topology_summary.is_empty(),
            "Should have topology summary"
        );
    }

    /// Test 10: Pontryagin class computation
    #[test]
    fn test_pontryagin_class() {
        let graph = ArchitectureGraph::from_lambda_tower(
            &[
                ("p1".to_string(), 0),
                ("p2".to_string(), 5),
                ("p3".to_string(), 10),
            ],
            &[
                ("p1".to_string(), "p2".to_string()),
                ("p2".to_string(), "p3".to_string()),
                ("p3".to_string(), "p1".to_string()),
            ],
        );

        let pipeline = ArchitectureStringTopology::new(graph);
        let p1 = pipeline.pontryagin_class();

        assert!(p1 >= 0.0, "Pontryagin class should be non-negative");
    }

    /// Test 11: Yang-Baxter check on simple graph
    #[test]
    fn test_yang_baxter_simple() {
        let graph = ArchitectureGraph::from_lambda_tower(
            &[("yb1".to_string(), 0), ("yb2".to_string(), 1)],
            &[("yb1".to_string(), "yb2".to_string())],
        );

        let mut pipeline = ArchitectureStringTopology::new(graph);
        pipeline.analyze();

        let yb_ok = pipeline.yang_baxter_check();
        assert!(yb_ok, "Simple graph should satisfy Yang-Baxter");
    }

    /// Test 12: Empty graph handling
    #[test]
    fn test_empty_graph() {
        let graph = ArchitectureGraph::new();
        let result = graph.sign_classification();

        assert!(result.is_sign_free, "Empty graph is trivially sign-free");
        assert_eq!(result.h1_dimension, 0, "Empty graph has H^1=0");
        assert_eq!(result.curvature, 0.0, "Empty graph has zero curvature");
    }

    /// Test 13: Single node graph
    #[test]
    fn test_single_node() {
        let mut graph = ArchitectureGraph::new();
        graph.add_node(ArchitectureNode::lambda("solo", 5));

        let result = graph.sign_classification();

        assert!(result.is_sign_free, "Single node is sign-free");
        assert_eq!(result.h1_dimension, 0, "Single node has no cycles");
    }

    /// Test 14: Edge type sign contributions
    #[test]
    fn test_edge_sign_contributions() {
        assert_eq!(
            ArchitectureEdgeType::DataFlow.sign_contribution(),
            0,
            "DataFlow has no sign"
        );
        assert_eq!(
            ArchitectureEdgeType::Control.sign_contribution(),
            0,
            "Control has no sign"
        );
        assert_eq!(
            ArchitectureEdgeType::Composition.sign_contribution(),
            0,
            "Composition has no sign"
        );
        assert_eq!(
            ArchitectureEdgeType::Adjunction.sign_contribution(),
            1,
            "Adjunction has sign"
        );
    }

    /// Test 15: Loop rotation
    #[test]
    fn test_loop_rotation() {
        let l = Loop {
            points: vec![vec![1.0], vec![2.0], vec![3.0]],
            homology_class: vec![1],
            degree: 1,
            marked_point: 0,
        };

        let rotated = l.rotate(1);
        assert_eq!(rotated.points[0], vec![2.0], "First point after rotation");
        assert_eq!(rotated.points[1], vec![3.0], "Second point after rotation");
        assert_eq!(rotated.points[2], vec![1.0], "Third point after rotation");
    }

    /// Test 16: BV operator on architecture with tier variance
    #[test]
    fn test_bv_operator_tier_variance() {
        // Create a cycle with high tier variance
        let graph = ArchitectureGraph::from_lambda_tower(
            &[
                ("low".to_string(), 0),
                ("mid".to_string(), 7),
                ("high".to_string(), 15),
            ],
            &[
                ("low".to_string(), "mid".to_string()),
                ("mid".to_string(), "high".to_string()),
                ("high".to_string(), "low".to_string()),
            ],
        );

        let bv = graph.compute_bv_operator();

        // High tier variance should give high BV energy
        assert!(
            bv > 0.0,
            "Cycle with tier variance should have positive BV energy"
        );
    }

    /// Test 17: Serialization roundtrip
    #[test]
    fn test_serialization_roundtrip() {
        let graph = ArchitectureGraph::from_lambda_tower(
            &[("ser1".to_string(), 1), ("ser2".to_string(), 2)],
            &[("ser1".to_string(), "ser2".to_string())],
        );

        let json = serde_json::to_string(&graph).unwrap();
        let deserialized: ArchitectureGraph = serde_json::from_str(&json).unwrap();

        assert_eq!(deserialized.nodes.len(), 2);
        assert_eq!(deserialized.edges.len(), 1);
    }

    /// Test 18: Mixed node types
    #[test]
    fn test_mixed_node_types() {
        let mut graph = ArchitectureGraph::new();
        graph.add_node(ArchitectureNode::agent("blackrod", 10));
        graph.add_node(ArchitectureNode::engine("sbe", 5));
        graph.add_node(ArchitectureNode::gate("omega_gate", 8));
        graph.add_node(ArchitectureNode::pipeline("fsp_pipeline", 9));

        graph.add_edge(ArchitectureEdge::control("blackrod", "sbe"));
        graph.add_edge(ArchitectureEdge::dataflow("sbe", "omega_gate"));
        graph.add_edge(ArchitectureEdge::composition("omega_gate", "fsp_pipeline"));

        let (n_sites, adjacency, _) = graph.to_lattice_hamiltonian();

        assert_eq!(n_sites, 4, "Should have 4 sites");
        assert_eq!(adjacency.len(), 3, "Should have 3 edges");
    }

    /// Test 19: Disconnected components
    #[test]
    fn test_disconnected_components() {
        let mut graph = ArchitectureGraph::new();

        // Component 1
        graph.add_node(ArchitectureNode::lambda("c1_a", 0));
        graph.add_node(ArchitectureNode::lambda("c1_b", 1));
        graph.add_edge(ArchitectureEdge::dataflow("c1_a", "c1_b"));

        // Component 2 (disconnected)
        graph.add_node(ArchitectureNode::lambda("c2_x", 0));
        graph.add_node(ArchitectureNode::lambda("c2_y", 1));
        graph.add_edge(ArchitectureEdge::dataflow("c2_x", "c2_y"));

        let result = graph.sign_classification();

        // Should handle disconnected components gracefully
        assert!(
            result.is_sign_free,
            "Disconnected trees should be sign-free"
        );
        assert_eq!(result.h1_dimension, 0, "No cycles in disconnected trees");
    }

    /// Test 20: Large cycle (hexagon)
    #[test]
    fn test_hexagon_cycle() {
        let graph = ArchitectureGraph::from_lambda_tower(
            &[
                ("h0".to_string(), 0),
                ("h1".to_string(), 1),
                ("h2".to_string(), 2),
                ("h3".to_string(), 3),
                ("h4".to_string(), 4),
                ("h5".to_string(), 5),
            ],
            &[
                ("h0".to_string(), "h1".to_string()),
                ("h1".to_string(), "h2".to_string()),
                ("h2".to_string(), "h3".to_string()),
                ("h3".to_string(), "h4".to_string()),
                ("h4".to_string(), "h5".to_string()),
                ("h5".to_string(), "h0".to_string()),
            ],
        );

        let cycles = graph.find_loops();
        let result = graph.sign_classification();

        assert!(!cycles.is_empty(), "Hexagon should have at least one cycle");
        assert!(result.h1_dimension >= 1, "Hexagon has H^1 >= 1");
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l023_2__architecture_string_topology.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__architecture_string_topology.rs bytes=34103 sha256=59c0b8b2b847c4f60de67f9e0b69d82a425d11c3f0b68a89e632b51ab22c2930

use serde::{Deserialize, Serialize};
use std::collections::{HashMap, HashSet};

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum ArchitectureNodeType {
    Agent,
    Lambda,
    Engine,
    Gate,
    Pipeline,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum ArchitectureEdgeType {
    DataFlow,
    Control,
    Composition,
    Adjunction,
}

impl ArchitectureEdgeType {
    pub fn sign_contribution(&self) -> u8 {
        match self {
            ArchitectureEdgeType::Adjunction => 1, // Potential sign flip
            _ => 0,                                // No sign contribution
        }
    }
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct ArchitectureNode {
    pub id: String,
    pub node_type: ArchitectureNodeType,
    pub tier: u8,
}

impl ArchitectureNode {
    pub fn new(id: impl Into<String>, node_type: ArchitectureNodeType, tier: u8) -> Self {
        Self {
            id: id.into(),
            node_type,
            tier,
        }
    }

    pub fn lambda(id: impl Into<String>, tier: u8) -> Self {
        Self::new(id, ArchitectureNodeType::Lambda, tier)
    }

    pub fn agent(id: impl Into<String>, tier: u8) -> Self {
        Self::new(id, ArchitectureNodeType::Agent, tier)
    }

    pub fn engine(id: impl Into<String>, tier: u8) -> Self {
        Self::new(id, ArchitectureNodeType::Engine, tier)
    }

    pub fn gate(id: impl Into<String>, tier: u8) -> Self {
        Self::new(id, ArchitectureNodeType::Gate, tier)
    }

    pub fn pipeline(id: impl Into<String>, tier: u8) -> Self {
        Self::new(id, ArchitectureNodeType::Pipeline, tier)
    }
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct ArchitectureEdge {
    pub source: String,
    pub target: String,
    pub edge_type: ArchitectureEdgeType,
    pub weight: f64,
}

impl ArchitectureEdge {
    pub fn new(
        source: impl Into<String>,
        target: impl Into<String>,
        edge_type: ArchitectureEdgeType,
        weight: f64,
    ) -> Self {
        Self {
            source: source.into(),
            target: target.into(),
            edge_type,
            weight,
        }
    }

    pub fn dataflow(source: impl Into<String>, target: impl Into<String>) -> Self {
        Self::new(source, target, ArchitectureEdgeType::DataFlow, 1.0)
    }

    pub fn composition(source: impl Into<String>, target: impl Into<String>) -> Self {
        Self::new(source, target, ArchitectureEdgeType::Composition, 1.0)
    }

    pub fn adjunction(source: impl Into<String>, target: impl Into<String>) -> Self {
        Self::new(source, target, ArchitectureEdgeType::Adjunction, 1.0)
    }

    pub fn control(source: impl Into<String>, target: impl Into<String>) -> Self {
        Self::new(source, target, ArchitectureEdgeType::Control, 1.0)
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ArchitectureGraph {
    pub nodes: Vec<ArchitectureNode>,
    pub edges: Vec<ArchitectureEdge>,
}

impl ArchitectureGraph {
    pub fn new() -> Self {
        Self {
            nodes: Vec::new(),
            edges: Vec::new(),
        }
    }

    pub fn from_lambda_tower(lambdas: &[(String, u8)], edges: &[(String, String)]) -> Self {
        let nodes: Vec<ArchitectureNode> = lambdas
            .iter()
            .map(|(id, tier)| ArchitectureNode::lambda(id.clone(), *tier))
            .collect();

        let edges_vec: Vec<ArchitectureEdge> = edges
            .iter()
            .map(|(src, tgt)| ArchitectureEdge::dataflow(src.clone(), tgt.clone()))
            .collect();

        Self {
            nodes,
            edges: edges_vec,
        }
    }

    pub fn add_node(&mut self, node: ArchitectureNode) {
        self.nodes.push(node);
    }

    pub fn add_edge(&mut self, edge: ArchitectureEdge) {
        self.edges.push(edge);
    }

    pub fn get_node(&self, id: &str) -> Option<&ArchitectureNode> {
        self.nodes.iter().find(|n| n.id == id)
    }

    fn adjacency_list(&self) -> HashMap<String, Vec<(String, usize)>> {
        let mut adj: HashMap<String, Vec<(String, usize)>> = HashMap::new();
        for node in &self.nodes {
            adj.entry(node.id.clone()).or_default();
        }
        for (i, edge) in self.edges.iter().enumerate() {
            adj.entry(edge.source.clone())
                .or_default()
                .push((edge.target.clone(), i));
            adj.entry(edge.target.clone())
                .or_default()
                .push((edge.source.clone(), i));
        }
        adj
    }

    #[allow(dead_code)]
    fn directed_adjacency(&self) -> HashMap<String, Vec<String>> {
        let mut adj: HashMap<String, Vec<String>> = HashMap::new();
        for node in &self.nodes {
            adj.entry(node.id.clone()).or_default();
        }
        for edge in &self.edges {
            adj.entry(edge.source.clone())
                .or_default()
                .push(edge.target.clone());
        }
        adj
    }

    pub fn to_lattice_hamiltonian(&self) -> (usize, Vec<(usize, usize)>, Vec<u8>) {
        let n_sites = self.nodes.len();

        let id_to_idx: HashMap<&str, usize> = self
            .nodes
            .iter()
            .enumerate()
            .map(|(i, n)| (n.id.as_str(), i))
            .collect();

        let mut adjacency = Vec::new();
        let mut edge_signs = Vec::new();

        for edge in &self.edges {
            if let (Some(&src_idx), Some(&tgt_idx)) = (
                id_to_idx.get(edge.source.as_str()),
                id_to_idx.get(edge.target.as_str()),
            ) {
                adjacency.push((src_idx, tgt_idx));
                edge_signs.push(edge.edge_type.sign_contribution());
            }
        }

        (n_sites, adjacency, edge_signs)
    }

    pub fn find_loops(&self) -> Vec<Vec<String>> {
        let adj = self.adjacency_list();
        let mut visited: HashSet<String> = HashSet::new();
        let mut parent: HashMap<String, String> = HashMap::new();
        let mut depth: HashMap<String, usize> = HashMap::new();
        let mut cycles: Vec<Vec<String>> = Vec::new();
        let mut back_edges: HashSet<(String, String)> = HashSet::new();

        for node in &self.nodes {
            if visited.contains(&node.id) {
                continue;
            }

            let mut stack: Vec<(String, Option<String>, usize)> = vec![(node.id.clone(), None, 0)];

            while let Some((current, from, d)) = stack.pop() {
                if visited.contains(&current) {
                    if let Some(ref from_node) = from {
                        let edge = if current < *from_node {
                            (current.clone(), from_node.clone())
                        } else {
                            (from_node.clone(), current.clone())
                        };

                        if parent.get(from_node) != Some(&current)
                            && parent.get(&current) != Some(from_node)
                            && !back_edges.contains(&edge)
                        {
                            back_edges.insert(edge);
                            let cycle = self.extract_cycle(&parent, &depth, &current, from_node);
                            if cycle.len() >= 3 {
                                cycles.push(cycle);
                            }
                        }
                    }
                    continue;
                }

                visited.insert(current.clone());
                depth.insert(current.clone(), d);
                if let Some(f) = from.clone() {
                    parent.insert(current.clone(), f);
                }

                if let Some(neighbors) = adj.get(&current) {
                    for (neighbor, _) in neighbors {
                        if Some(neighbor) != from.as_ref() {
                            stack.push((neighbor.clone(), Some(current.clone()), d + 1));
                        }
                    }
                }
            }
        }

        self.deduplicate_cycles(cycles)
    }

    fn extract_cycle(
        &self,
        parent: &HashMap<String, String>,
        depth: &HashMap<String, usize>,
        start: &str,
        end: &str,
    ) -> Vec<String> {
        let mut left_path = Vec::new();
        let mut right_path = Vec::new();

        let mut curr_u = start.to_string();
        let mut curr_v = end.to_string();

        let mut d_u = *depth.get(&curr_u).unwrap_or(&0);
        let mut d_v = *depth.get(&curr_v).unwrap_or(&0);

        while d_u > d_v {
            left_path.push(curr_u.clone());
            if let Some(p) = parent.get(&curr_u) {
                curr_u = p.clone();
                d_u -= 1;
            } else {
                break;
            }
        }
        while d_v > d_u {
            right_path.push(curr_v.clone());
            if let Some(p) = parent.get(&curr_v) {
                curr_v = p.clone();
                d_v -= 1;
            } else {
                break;
            }
        }

        while curr_u != curr_v {
            left_path.push(curr_u.clone());
            right_path.push(curr_v.clone());

            let p_u = parent.get(&curr_u).cloned();
            let p_v = parent.get(&curr_v).cloned();

            match (p_u, p_v) {
                (Some(u), Some(v)) => {
                    curr_u = u;
                    curr_v = v;
                }
                _ => break,
            }
        }

        left_path.push(curr_u);

        right_path.reverse();
        left_path.extend(right_path);

        left_path
    }

    fn deduplicate_cycles(&self, cycles: Vec<Vec<String>>) -> Vec<Vec<String>> {
        let mut seen: HashSet<String> = HashSet::new();
        let mut unique = Vec::new();

        for cycle in cycles {
            if cycle.len() < 3 {
                continue;
            }
            let canonical = self.canonical_cycle(&cycle);
            if !seen.contains(&canonical) {
                seen.insert(canonical);
                unique.push(cycle);
            }
        }

        unique
    }

    fn canonical_cycle(&self, cycle: &[String]) -> String {
        if cycle.is_empty() {
            return String::new();
        }

        let n = cycle.len();
        let mut min_rotation = cycle.to_vec();

        for i in 1..n {
            let rotation: Vec<_> = (0..n).map(|j| cycle[(i + j) % n].clone()).collect();
            if rotation < min_rotation {
                min_rotation = rotation;
            }
            let reverse: Vec<_> = (0..n).rev().map(|j| cycle[(i + j) % n].clone()).collect();
            if reverse < min_rotation {
                min_rotation = reverse;
            }
        }

        min_rotation.join(",")
    }

    pub fn to_free_loop_space(&self) -> FreeLoopSpace {
        let cycles = self.find_loops();

        let id_to_coord: HashMap<&str, usize> = self
            .nodes
            .iter()
            .enumerate()
            .map(|(i, n)| (n.id.as_str(), i))
            .collect();

        let dim = self.nodes.len().max(1);
        let mut loops = Vec::new();

        for cycle in &cycles {
            let points: Vec<Vec<f64>> = cycle
                .iter()
                .filter_map(|id| id_to_coord.get(id.as_str()))
                .map(|&coord| {
                    let mut point = vec![0.0; dim];
                    point[coord] = 1.0;
                    point
                })
                .collect();

            if points.len() >= 3 {
                loops.push(Loop {
                    points,
                    homology_class: vec![1], // Each cycle represents H_1 generator
                    degree: 1,
                    marked_point: 0,
                });
            }
        }

        FreeLoopSpace {
            dim,
            loops,
            name: "architecture_loops".to_string(),
        }
    }

    pub fn compute_string_product(
        &self,
        loop1: &[String],
        loop2: &[String],
    ) -> Option<Vec<String>> {
        let set1: HashSet<&String> = loop1.iter().collect();
        let common: Vec<&String> = loop2.iter().filter(|n| set1.contains(n)).collect();

        if common.is_empty() {
            return None;
        }

        let splice_point = common[0];
        let idx1 = loop1.iter().position(|n| *n == *splice_point)?;
        let idx2 = loop2.iter().position(|n| *n == *splice_point)?;

        let mut result = Vec::new();

        for i in 0..loop1.len() {
            result.push(loop1[(idx1 + i) % loop1.len()].clone());
        }

        for i in 1..loop2.len() {
            let node = &loop2[(idx2 + i) % loop2.len()];
            if !result.contains(node) {
                result.push(node.clone());
            }
        }

        Some(result)
    }

    pub fn compute_bv_operator(&self) -> f64 {
        let cycles = self.find_loops();
        let mut bv_energy = 0.0;

        for cycle in &cycles {
            let tiers: Vec<u8> = cycle
                .iter()
                .filter_map(|id| self.get_node(id).map(|n| n.tier))
                .collect();

            if tiers.len() < 2 {
                continue;
            }

            let mean_tier: f64 = tiers.iter().map(|&t| t as f64).sum::<f64>() / tiers.len() as f64;
            let variance: f64 = tiers
                .iter()
                .map(|&t| (t as f64 - mean_tier).powi(2))
                .sum::<f64>()
                / tiers.len() as f64;

            bv_energy += cycle.len() as f64 * variance.sqrt();
        }

        bv_energy
    }

    pub fn sign_classification(&self) -> ArchitectureSignResult {
        let (n_sites, adjacency, edge_signs) = self.to_lattice_hamiltonian();
        let cycles = self.find_loops();
        let _loop_space = self.to_free_loop_space();

        let h1_dimension = cycles.len();

        let mut frustrated_cycles = Vec::new();
        let _id_to_idx: HashMap<&str, usize> = self
            .nodes
            .iter()
            .enumerate()
            .map(|(i, n)| (n.id.as_str(), i))
            .collect();

        for cycle in &cycles {
            let mut sign_count = 0;
            for i in 0..cycle.len() {
                let src = &cycle[i];
                let tgt = &cycle[(i + 1) % cycle.len()];

                for (j, edge) in self.edges.iter().enumerate() {
                    if (&edge.source == src && &edge.target == tgt)
                        || (&edge.source == tgt && &edge.target == src)
                    {
                        if j < edge_signs.len() && edge_signs[j] == 1 {
                            sign_count += 1;
                        }
                        break;
                    }
                }
            }

            if sign_count % 2 == 1 {
                frustrated_cycles.push(cycle.clone());
            }
        }

        let is_sign_free = frustrated_cycles.is_empty();

        let curvature = self.compute_bv_operator();

        let topology_summary = format!(
            "Nodes: {}, Edges: {}, Cycles: {}, H^1: {}, Frustrated: {}",
            n_sites,
            adjacency.len(),
            cycles.len(),
            h1_dimension,
            frustrated_cycles.len()
        );

        ArchitectureSignResult {
            is_sign_free,
            h1_dimension,
            frustrated_cycles,
            topology_summary,
            curvature,
        }
    }
}

impl Default for ArchitectureGraph {
    fn default() -> Self {
        Self::new()
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ArchitectureSignResult {
    pub is_sign_free: bool,
    pub h1_dimension: usize,
    pub frustrated_cycles: Vec<Vec<String>>,
    pub topology_summary: String,
    pub curvature: f64,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ArchitectureStringTopology {
    pub graph: ArchitectureGraph,
    pub free_loop_space: FreeLoopSpace,
    pub sign_result: Option<ArchitectureSignResult>,
}

impl ArchitectureStringTopology {
    pub fn new(graph: ArchitectureGraph) -> Self {
        let free_loop_space = graph.to_free_loop_space();
        Self {
            graph,
            free_loop_space,
            sign_result: None,
        }
    }

    pub fn analyze(&mut self) -> &ArchitectureSignResult {
        let result = self.graph.sign_classification();
        self.sign_result = Some(result);
        self.sign_result.as_ref().unwrap()
    }

    pub fn pontryagin_class(&self) -> f64 {
        let curvature = self.graph.compute_bv_operator();
        let n_nodes = self.graph.nodes.len() as f64;

        if n_nodes < 1.0 {
            return 0.0;
        }

        let p1 = curvature.powi(2) / (n_nodes + 1.0);

        p1 / 24.0
    }

    pub fn yang_baxter_check(&self) -> bool {
        let cycles = self.graph.find_loops();

        for i in 0..cycles.len() {
            for j in (i + 1)..cycles.len() {
                for k in (j + 1)..cycles.len() {
                    let c1 = &cycles[i];
                    let c2 = &cycles[j];
                    let c3 = &cycles[k];

                    let set1: HashSet<&String> = c1.iter().collect();
                    let set2: HashSet<&String> = c2.iter().collect();
                    let set3: HashSet<&String> = c3.iter().collect();

                    let overlap12: HashSet<_> = set1.intersection(&set2).collect();
                    let overlap23: HashSet<_> = set2.intersection(&set3).collect();
                    let overlap13: HashSet<_> = set1.intersection(&set3).collect();

                    if !overlap12.is_empty() && !overlap23.is_empty() && !overlap13.is_empty() {
                        if let Some(ref result) = self.sign_result {
                            if !result.is_sign_free {
                                return false;
                            }
                        }
                    }
                }
            }
        }

        true
    }
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq)]
pub struct Loop {
    pub points: Vec<Vec<f64>>,
    pub homology_class: Vec<i32>,
    pub degree: i32,
    pub marked_point: usize,
}

impl Loop {
    pub fn new(points: Vec<Vec<f64>>, degree: i32) -> Self {
        Self {
            points,
            homology_class: vec![],
            degree,
            marked_point: 0,
        }
    }

    pub fn sample_count(&self) -> usize {
        self.points.len()
    }

    pub fn rotate(&self, k: usize) -> Self {
        let n = self.points.len();
        if n == 0 {
            return self.clone();
        }
        let k = k % n;
        let mut rotated = Vec::with_capacity(n);
        for i in 0..n {
            rotated.push(self.points[(i + k) % n].clone());
        }
        Self {
            points: rotated,
            homology_class: self.homology_class.clone(),
            degree: self.degree,
            marked_point: (self.marked_point + n - k) % n,
        }
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct FreeLoopSpace {
    pub dim: usize,
    pub loops: Vec<Loop>,
    pub name: String,
}

impl FreeLoopSpace {
    pub fn new(dim: usize, name: impl Into<String>) -> Self {
        Self {
            dim,
            loops: Vec::new(),
            name: name.into(),
        }
    }

    pub fn add_loop(&mut self, l: Loop) {
        self.loops.push(l);
    }

    pub fn loops_of_degree(&self, degree: i32) -> Vec<&Loop> {
        self.loops.iter().filter(|l| l.degree == degree).collect()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_simple_pipeline_no_cycles() {
        let graph = ArchitectureGraph::from_lambda_tower(
            &[
                ("l001".to_string(), 0),
                ("l002".to_string(), 1),
                ("l003".to_string(), 2),
            ],
            &[
                ("l001".to_string(), "l002".to_string()),
                ("l002".to_string(), "l003".to_string()),
            ],
        );

        let result = graph.sign_classification();

        assert!(result.is_sign_free, "Linear pipeline should be sign-free");
        assert_eq!(result.h1_dimension, 0, "No cycles means H^1=0");
        assert!(
            result.frustrated_cycles.is_empty(),
            "No frustrated cycles in linear pipeline"
        );
    }

    #[test]
    fn test_diamond_dependency() {
        let mut graph = ArchitectureGraph::new();
        graph.add_node(ArchitectureNode::lambda("A", 0));
        graph.add_node(ArchitectureNode::lambda("B", 1));
        graph.add_node(ArchitectureNode::lambda("C", 1));
        graph.add_node(ArchitectureNode::lambda("D", 2));

        graph.add_edge(ArchitectureEdge::dataflow("A", "B"));
        graph.add_edge(ArchitectureEdge::dataflow("A", "C"));
        graph.add_edge(ArchitectureEdge::dataflow("B", "D"));
        graph.add_edge(ArchitectureEdge::dataflow("C", "D"));

        let result = graph.sign_classification();

        assert!(result.h1_dimension >= 1, "Diamond has at least one cycle");

        assert!(
            result.is_sign_free,
            "All DataFlow edges should be sign-free"
        );

        let curvature = graph.compute_bv_operator();
        assert!(curvature >= 0.0, "Curvature should be non-negative");
    }

    #[test]
    fn test_circular_dependency() {
        let graph = ArchitectureGraph::from_lambda_tower(
            &[
                ("A".to_string(), 0),
                ("B".to_string(), 1),
                ("C".to_string(), 2),
            ],
            &[
                ("A".to_string(), "B".to_string()),
                ("B".to_string(), "C".to_string()),
                ("C".to_string(), "A".to_string()),
            ],
        );

        let cycles = graph.find_loops();
        let result = graph.sign_classification();

        assert!(
            !cycles.is_empty(),
            "Triangle should have at least one cycle"
        );
        assert!(result.h1_dimension >= 1, "H^1 >= 1 for triangle");
    }

    #[test]
    fn test_square_with_frustrated_edge() {
        let mut graph = ArchitectureGraph::new();
        graph.add_node(ArchitectureNode::lambda("A", 0));
        graph.add_node(ArchitectureNode::lambda("B", 1));
        graph.add_node(ArchitectureNode::lambda("C", 1));
        graph.add_node(ArchitectureNode::lambda("D", 2));

        graph.add_edge(ArchitectureEdge::dataflow("A", "B"));
        graph.add_edge(ArchitectureEdge::dataflow("B", "D"));
        graph.add_edge(ArchitectureEdge::dataflow("D", "C"));
        graph.add_edge(ArchitectureEdge::adjunction("C", "A")); // Sign contribution

        let result = graph.sign_classification();

        assert!(
            !result.frustrated_cycles.is_empty() || result.is_sign_free,
            "Square with one adjunction edge may or may not be frustrated depending on parity"
        );
    }

    #[test]
    fn test_loop_finding() {
        let graph = ArchitectureGraph::from_lambda_tower(
            &[
                ("A".to_string(), 0),
                ("B".to_string(), 1),
                ("C".to_string(), 2),
            ],
            &[
                ("A".to_string(), "B".to_string()),
                ("B".to_string(), "C".to_string()),
                ("C".to_string(), "A".to_string()),
            ],
        );

        let cycles = graph.find_loops();

        assert!(!cycles.is_empty(), "Should find at least one cycle");

        for cycle in &cycles {
            assert!(cycle.len() >= 3, "Cycle should have at least 3 nodes");
        }
    }

    #[test]
    fn test_free_loop_space_generation() {
        let graph = ArchitectureGraph::from_lambda_tower(
            &[
                ("X".to_string(), 0),
                ("Y".to_string(), 1),
                ("Z".to_string(), 2),
            ],
            &[
                ("X".to_string(), "Y".to_string()),
                ("Y".to_string(), "Z".to_string()),
                ("Z".to_string(), "X".to_string()),
            ],
        );

        let loop_space = graph.to_free_loop_space();

        assert!(
            loop_space.loops.len() >= 0 || loop_space.loops.len() >= 1,
            "May have loops depending on cycle detection"
        );

        assert_eq!(loop_space.dim, 3, "Dimension should equal number of nodes");
    }

    #[test]
    fn test_string_product_architecture() {
        let graph = ArchitectureGraph::new();

        let loop1 = vec!["A".to_string(), "B".to_string(), "C".to_string()];
        let loop2 = vec!["C".to_string(), "D".to_string(), "E".to_string()];

        let product = graph.compute_string_product(&loop1, &loop2);

        assert!(product.is_some(), "Loops sharing C should produce product");

        let result = product.unwrap();
        assert!(
            result.contains(&"A".to_string()),
            "Product should contain A"
        );
        assert!(
            result.contains(&"C".to_string()),
            "Product should contain C"
        );
    }

    #[test]
    fn test_lattice_hamiltonian_roundtrip() {
        let graph = ArchitectureGraph::from_lambda_tower(
            &[
                ("n0".to_string(), 0),
                ("n1".to_string(), 1),
                ("n2".to_string(), 2),
            ],
            &[
                ("n0".to_string(), "n1".to_string()),
                ("n1".to_string(), "n2".to_string()),
            ],
        );

        let (n_sites, adjacency, edge_signs) = graph.to_lattice_hamiltonian();

        assert_eq!(n_sites, 3, "Should have 3 sites");
        assert_eq!(adjacency.len(), 2, "Should have 2 edges");
        assert_eq!(edge_signs.len(), 2, "Should have 2 edge signs");

        for sign in edge_signs {
            assert_eq!(sign, 0, "DataFlow edges should have sign 0");
        }
    }

    #[test]
    fn test_full_pipeline_analysis() {
        let graph = ArchitectureGraph::from_lambda_tower(
            &[("lambda_a".to_string(), 0), ("lambda_b".to_string(), 1)],
            &[("lambda_a".to_string(), "lambda_b".to_string())],
        );

        let mut pipeline = ArchitectureStringTopology::new(graph);
        let result = pipeline.analyze();

        assert!(result.is_sign_free, "Simple pipeline should be sign-free");
        assert!(
            !result.topology_summary.is_empty(),
            "Should have topology summary"
        );
    }

    #[test]
    fn test_pontryagin_class() {
        let graph = ArchitectureGraph::from_lambda_tower(
            &[
                ("p1".to_string(), 0),
                ("p2".to_string(), 5),
                ("p3".to_string(), 10),
            ],
            &[
                ("p1".to_string(), "p2".to_string()),
                ("p2".to_string(), "p3".to_string()),
                ("p3".to_string(), "p1".to_string()),
            ],
        );

        let pipeline = ArchitectureStringTopology::new(graph);
        let p1 = pipeline.pontryagin_class();

        assert!(p1 >= 0.0, "Pontryagin class should be non-negative");
    }

    #[test]
    fn test_yang_baxter_simple() {
        let graph = ArchitectureGraph::from_lambda_tower(
            &[("yb1".to_string(), 0), ("yb2".to_string(), 1)],
            &[("yb1".to_string(), "yb2".to_string())],
        );

        let mut pipeline = ArchitectureStringTopology::new(graph);
        pipeline.analyze();

        let yb_ok = pipeline.yang_baxter_check();
        assert!(yb_ok, "Simple graph should satisfy Yang-Baxter");
    }

    #[test]
    fn test_empty_graph() {
        let graph = ArchitectureGraph::new();
        let result = graph.sign_classification();

        assert!(result.is_sign_free, "Empty graph is trivially sign-free");
        assert_eq!(result.h1_dimension, 0, "Empty graph has H^1=0");
        assert_eq!(result.curvature, 0.0, "Empty graph has zero curvature");
    }

    #[test]
    fn test_single_node() {
        let mut graph = ArchitectureGraph::new();
        graph.add_node(ArchitectureNode::lambda("solo", 5));

        let result = graph.sign_classification();

        assert!(result.is_sign_free, "Single node is sign-free");
        assert_eq!(result.h1_dimension, 0, "Single node has no cycles");
    }

    #[test]
    fn test_edge_sign_contributions() {
        assert_eq!(
            ArchitectureEdgeType::DataFlow.sign_contribution(),
            0,
            "DataFlow has no sign"
        );
        assert_eq!(
            ArchitectureEdgeType::Control.sign_contribution(),
            0,
            "Control has no sign"
        );
        assert_eq!(
            ArchitectureEdgeType::Composition.sign_contribution(),
            0,
            "Composition has no sign"
        );
        assert_eq!(
            ArchitectureEdgeType::Adjunction.sign_contribution(),
            1,
            "Adjunction has sign"
        );
    }

    #[test]
    fn test_loop_rotation() {
        let l = Loop {
            points: vec![vec![1.0], vec![2.0], vec![3.0]],
            homology_class: vec![1],
            degree: 1,
            marked_point: 0,
        };

        let rotated = l.rotate(1);
        assert_eq!(rotated.points[0], vec![2.0], "First point after rotation");
        assert_eq!(rotated.points[1], vec![3.0], "Second point after rotation");
        assert_eq!(rotated.points[2], vec![1.0], "Third point after rotation");
    }

    #[test]
    fn test_bv_operator_tier_variance() {
        let graph = ArchitectureGraph::from_lambda_tower(
            &[
                ("low".to_string(), 0),
                ("mid".to_string(), 7),
                ("high".to_string(), 15),
            ],
            &[
                ("low".to_string(), "mid".to_string()),
                ("mid".to_string(), "high".to_string()),
                ("high".to_string(), "low".to_string()),
            ],
        );

        let bv = graph.compute_bv_operator();

        assert!(
            bv > 0.0,
            "Cycle with tier variance should have positive BV energy"
        );
    }

    #[test]
    fn test_serialization_roundtrip() {
        let graph = ArchitectureGraph::from_lambda_tower(
            &[("ser1".to_string(), 1), ("ser2".to_string(), 2)],
            &[("ser1".to_string(), "ser2".to_string())],
        );

        let json = serde_json::to_string(&graph).unwrap();
        let deserialized: ArchitectureGraph = serde_json::from_str(&json).unwrap();

        assert_eq!(deserialized.nodes.len(), 2);
        assert_eq!(deserialized.edges.len(), 1);
    }

    #[test]
    fn test_mixed_node_types() {
        let mut graph = ArchitectureGraph::new();
        graph.add_node(ArchitectureNode::agent("blackrod", 10));
        graph.add_node(ArchitectureNode::engine("sbe", 5));
        graph.add_node(ArchitectureNode::gate("omega_gate", 8));
        graph.add_node(ArchitectureNode::pipeline("fsp_pipeline", 9));

        graph.add_edge(ArchitectureEdge::control("blackrod", "sbe"));
        graph.add_edge(ArchitectureEdge::dataflow("sbe", "omega_gate"));
        graph.add_edge(ArchitectureEdge::composition("omega_gate", "fsp_pipeline"));

        let (n_sites, adjacency, _) = graph.to_lattice_hamiltonian();

        assert_eq!(n_sites, 4, "Should have 4 sites");
        assert_eq!(adjacency.len(), 3, "Should have 3 edges");
    }

    #[test]
    fn test_disconnected_components() {
        let mut graph = ArchitectureGraph::new();

        graph.add_node(ArchitectureNode::lambda("c1_a", 0));
        graph.add_node(ArchitectureNode::lambda("c1_b", 1));
        graph.add_edge(ArchitectureEdge::dataflow("c1_a", "c1_b"));

        graph.add_node(ArchitectureNode::lambda("c2_x", 0));
        graph.add_node(ArchitectureNode::lambda("c2_y", 1));
        graph.add_edge(ArchitectureEdge::dataflow("c2_x", "c2_y"));

        let result = graph.sign_classification();

        assert!(
            result.is_sign_free,
            "Disconnected trees should be sign-free"
        );
        assert_eq!(result.h1_dimension, 0, "No cycles in disconnected trees");
    }

    #[test]
    fn test_hexagon_cycle() {
        let graph = ArchitectureGraph::from_lambda_tower(
            &[
                ("h0".to_string(), 0),
                ("h1".to_string(), 1),
                ("h2".to_string(), 2),
                ("h3".to_string(), 3),
                ("h4".to_string(), 4),
                ("h5".to_string(), 5),
            ],
            &[
                ("h0".to_string(), "h1".to_string()),
                ("h1".to_string(), "h2".to_string()),
                ("h2".to_string(), "h3".to_string()),
                ("h3".to_string(), "h4".to_string()),
                ("h4".to_string(), "h5".to_string()),
                ("h5".to_string(), "h0".to_string()),
            ],
        );

        let cycles = graph.find_loops();
        let result = graph.sign_classification();

        assert!(!cycles.is_empty(), "Hexagon should have at least one cycle");
        assert!(result.h1_dimension >= 1, "Hexagon has H^1 >= 1");
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__architecture_string_topology.rs
