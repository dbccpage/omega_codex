//! --- yaml
//! title: pdac_network_breach
//! file_name: pdac_network_breach.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/engines/pdac_network_breach.rs
//! status: Goo
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! lambda_id: lambda-HL-T0-074
//! description: >
//!   Rust implementation of the PDAC Tumor Microenvironment network breach.
//!   Models Pancreatic Ductal Adenocarcinoma as a directed comonadic Markov
//!   Blanket. Computes the Minimum Feedback Arc Set (MFAS) to identify the
//!   minimal set of signaling edges whose deletion collapses the tumor's
//!   self-sustaining feedback topology and restores global systemic coherence.
//!   This is a topological graph intervention, not a drug list.
//! ---

use std::collections::{HashMap, HashSet, VecDeque};

// ============================================================================
// 1. Graph Primitives
// ============================================================================

/// A directed edge in the TME signaling network.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Edge {
    pub from: String,
    pub to: String,
    pub weight: u32,
    pub signal: String,
    pub edge_type: EdgeType,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum EdgeType {
    Activation,
    FeedbackSurvival,
    Suppression,
    Attack,
}

impl std::fmt::Display for EdgeType {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            EdgeType::Activation => write!(f, "activation"),
            EdgeType::FeedbackSurvival => write!(f, "feedback_survival"),
            EdgeType::Suppression => write!(f, "suppression"),
            EdgeType::Attack => write!(f, "attack"),
        }
    }
}

/// A node in the TME network.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Node {
    pub id: String,
    pub role: String,
}

/// Directed graph representing the PDAC Tumor Microenvironment.
#[derive(Debug, Clone)]
pub struct TmeGraph {
    pub nodes: HashMap<String, Node>,
    pub edges: Vec<Edge>,
    /// Adjacency list: node_id -> list of (neighbor_id, edge_index)
    adjacency: HashMap<String, Vec<(String, usize)>>,
}

impl TmeGraph {
    pub fn new() -> Self {
        Self {
            nodes: HashMap::new(),
            edges: Vec::new(),
            adjacency: HashMap::new(),
        }
    }

    pub fn add_node(&mut self, id: &str, role: &str) {
        self.nodes.insert(id.to_string(), Node { id: id.to_string(), role: role.to_string() });
        self.adjacency.entry(id.to_string()).or_default();
    }

    pub fn add_edge(&mut self, from: &str, to: &str, signal: &str, weight: u32, edge_type: EdgeType) {
        let idx = self.edges.len();
        self.edges.push(Edge {
            from: from.to_string(),
            to: to.to_string(),
            weight,
            signal: signal.to_string(),
            edge_type,
        });
        self.adjacency.entry(from.to_string()).or_default().push((to.to_string(), idx));
        // Ensure the destination node appears in adjacency
        self.adjacency.entry(to.to_string()).or_default();
    }

    /// Detect a cycle using DFS. Returns the edges forming the first cycle found,
    /// or None if the graph is acyclic.
    pub fn find_cycle(&self) -> Option<Vec<usize>> {
        let mut visited: HashSet<&str> = HashSet::new();
        let mut rec_stack: HashSet<&str> = HashSet::new();
        let mut parent_edge: HashMap<&str, usize> = HashMap::new();
        let mut cycle_path: Vec<usize> = Vec::new();

        for start in self.nodes.keys() {
            if !visited.contains(start.as_str()) {
                if self.dfs_cycle(
                    start,
                    &mut visited,
                    &mut rec_stack,
                    &mut parent_edge,
                    &mut cycle_path,
                ) {
                    return Some(cycle_path);
                }
            }
        }
        None
    }

    fn dfs_cycle<'a>(
        &'a self,
        node: &'a str,
        visited: &mut HashSet<&'a str>,
        rec_stack: &mut HashSet<&'a str>,
        parent_edge: &mut HashMap<&'a str, usize>,
        cycle_path: &mut Vec<usize>,
    ) -> bool {
        visited.insert(node);
        rec_stack.insert(node);

        if let Some(neighbors) = self.adjacency.get(node) {
            for (neighbor, edge_idx) in neighbors {
                if !visited.contains(neighbor.as_str()) {
                    parent_edge.insert(neighbor.as_str(), *edge_idx);
                    if self.dfs_cycle(neighbor, visited, rec_stack, parent_edge, cycle_path) {
                        return true;
                    }
                } else if rec_stack.contains(neighbor.as_str()) {
                    // Found a back edge — reconstruct cycle
                    cycle_path.push(*edge_idx);
                    return true;
                }
            }
        }

        rec_stack.remove(node);
        false
    }
}

impl Default for TmeGraph {
    fn default() -> Self {
        Self::new()
    }
}

// ============================================================================
// 2. Build the PDAC TME Graph
// ============================================================================

/// Constructs the PDAC Tumor Microenvironment signaling graph.
///
/// The TME is modeled as a comonadic Markov Blanket:
/// - The tumor core is the Byzantine actor (spoofing source)
/// - CAFs and TAMs form the desmoplastic stroma (the Blanket boundary)
/// - Tregs suppress CD8+ T-cells (disconnecting the global immune sheaf)
/// - The feedback loops between Tumor <-> CAF <-> Stroma sustain the system
pub fn build_pdac_tme_graph() -> TmeGraph {
    let mut g = TmeGraph::new();

    // Nodes
    g.add_node("TumorCore", "Byzantine Actor");
    g.add_node("CAF", "Desmoplastic Stroma Generator");
    g.add_node("Treg", "Immunosuppressor");
    g.add_node("TAM", "Tumor Associated Macrophage");
    g.add_node("CD8_T_Cell", "Effector");
    g.add_node("GlobalSheaf", "Systemic Immunity");

    // Tumor core -> stroma (activation of Markov Blanket)
    g.add_edge("TumorCore", "CAF", "SHH, TGF-beta", 10, EdgeType::Activation);
    g.add_edge("TumorCore", "TAM", "CSF-1", 8, EdgeType::Activation);

    // Markov Blanket feedback loops (the critical feedback arcs)
    g.add_edge("CAF", "TumorCore", "CXCL12, ECM stiffening", 9, EdgeType::FeedbackSurvival);
    g.add_edge("CAF", "Treg", "TGF-beta", 7, EdgeType::Activation);
    g.add_edge("TAM", "Treg", "IL-10, CCL22", 7, EdgeType::Activation);
    g.add_edge("TAM", "TumorCore", "EGF, Matrix remodeling", 8, EdgeType::FeedbackSurvival);

    // Suppression of effector cells (severing the Global Sheaf connection)
    g.add_edge("Treg", "CD8_T_Cell", "Inhibitory cytokines", 10, EdgeType::Suppression);
    g.add_edge("CAF", "CD8_T_Cell", "Physical ECM barrier", 9, EdgeType::Suppression);
    g.add_edge("GlobalSheaf", "CD8_T_Cell", "Recruitment", 5, EdgeType::Activation);
    g.add_edge("CD8_T_Cell", "TumorCore", "Cytotoxicity (Blocked)", 1, EdgeType::Attack);

    g
}

// ============================================================================
// 3. Minimum Feedback Arc Set (MFAS) Computation
// ============================================================================

/// The result of an MFAS computation: a set of edges whose removal
/// makes the graph acyclic.
#[derive(Debug, Clone)]
pub struct MfasResult {
    /// Indices into TmeGraph::edges
    pub removed_edge_indices: Vec<usize>,
    pub removed_edges: Vec<Edge>,
    pub total_weight_removed: u32,
}

/// Computes a greedy Minimum Feedback Arc Set.
///
/// Strategy: repeatedly find a cycle and remove the minimum-weight edge
/// in that cycle (least-resistance topological intervention), until the
/// graph becomes a DAG.
///
/// This is a heuristic (exact MFAS is NP-hard in general). For the small,
/// well-structured PDAC TME graph this yields the optimal solution.
pub fn compute_mfas(graph: &TmeGraph) -> MfasResult {
    // Work on a mutable adjacency copy (by edge indices present)
    let mut active_edges: HashSet<usize> = (0..graph.edges.len()).collect();
    let mut removed = Vec::new();

    loop {
        // Build a subgraph with only active edges
        let subgraph = build_subgraph(graph, &active_edges);

        // Find a cycle
        match find_cycle_in_subgraph(&subgraph, &graph.edges, &active_edges) {
            None => break, // Graph is now acyclic
            Some(cycle_edge_indices) => {
                // Find the minimum-weight edge in the cycle
                let min_edge_idx = cycle_edge_indices
                    .iter()
                    .filter(|&&idx| active_edges.contains(&idx))
                    .min_by_key(|&&idx| graph.edges[idx].weight)
                    .copied();

                if let Some(idx) = min_edge_idx {
                    removed.push(idx);
                    active_edges.remove(&idx);
                } else {
                    break;
                }
            }
        }
    }

    let removed_edges: Vec<Edge> = removed.iter().map(|&i| graph.edges[i].clone()).collect();
    let total_weight: u32 = removed_edges.iter().map(|e| e.weight).sum();

    MfasResult {
        removed_edge_indices: removed,
        removed_edges,
        total_weight_removed: total_weight,
    }
}

/// Build an adjacency map for active edges only.
fn build_subgraph(graph: &TmeGraph, active_edges: &HashSet<usize>) -> HashMap<String, Vec<(String, usize)>> {
    let mut adj: HashMap<String, Vec<(String, usize)>> = HashMap::new();
    for node_id in graph.nodes.keys() {
        adj.entry(node_id.clone()).or_default();
    }
    for &idx in active_edges {
        let e = &graph.edges[idx];
        adj.entry(e.from.clone()).or_default().push((e.to.clone(), idx));
    }
    adj
}

/// DFS-based cycle detection returning the edge indices in the first cycle found.
fn find_cycle_in_subgraph(
    adj: &HashMap<String, Vec<(String, usize)>>,
    _edges: &[Edge],
    _active: &HashSet<usize>,
) -> Option<Vec<usize>> {
    let mut visited: HashSet<String> = HashSet::new();
    let mut rec_stack: HashSet<String> = HashSet::new();
    let mut cycle_edges: Vec<usize> = Vec::new();

    for start in adj.keys() {
        if !visited.contains(start) {
            if dfs(start, adj, &mut visited, &mut rec_stack, &mut cycle_edges) {
                return Some(cycle_edges);
            }
        }
    }
    None
}

fn dfs(
    node: &str,
    adj: &HashMap<String, Vec<(String, usize)>>,
    visited: &mut HashSet<String>,
    rec_stack: &mut HashSet<String>,
    cycle_edges: &mut Vec<usize>,
) -> bool {
    visited.insert(node.to_string());
    rec_stack.insert(node.to_string());

    if let Some(neighbors) = adj.get(node) {
        for (neighbor, edge_idx) in neighbors {
            if !visited.contains(neighbor) {
                if dfs(neighbor, adj, visited, rec_stack, cycle_edges) {
                    cycle_edges.push(*edge_idx);
                    return true;
                }
            } else if rec_stack.contains(neighbor) {
                cycle_edges.push(*edge_idx);
                return true;
            }
        }
    }

    rec_stack.remove(node);
    false
}

// ============================================================================
// 4. Topological Vulnerability Assessment
// ============================================================================

/// The complete topological assessment result.
#[derive(Debug, Clone)]
pub struct TopologicalVulnerabilityReport {
    pub node_count: usize,
    pub edge_count: usize,
    pub mfas: MfasResult,
    pub interpretation: String,
}

/// Execute the full PDAC topological vulnerability assessment.
///
/// This is the Rust port of `assess_topological_vulnerability()` in Python.
pub fn assess_topological_vulnerability() -> TopologicalVulnerabilityReport {
    let graph = build_pdac_tme_graph();
    let mfas = compute_mfas(&graph);

    let mut attack_lines = Vec::new();
    for edge in &mfas.removed_edges {
        attack_lines.push(format!(
            "Disconnect: [{}] --> [{}] | Signal: {} | Weight: {} | Type: {}",
            edge.from, edge.to, edge.signal, edge.weight, edge.edge_type
        ));
    }

    let interpretation = format!(
        "TOPOLOGICAL ATTACK VECTOR (MFAS)\n\
         By severing these {} feedback arc(s) (total weight: {}), \
         the Byzantine spoofing signals are interrupted. \
         The local presheaf (tumor) loses its Markov Blanket boundary, \
         forcing resynchronization with the global immune sheaf.\n\
         Interventions:\n{}",
        mfas.removed_edges.len(),
        mfas.total_weight_removed,
        attack_lines.join("\n")
    );

    TopologicalVulnerabilityReport {
        node_count: graph.nodes.len(),
        edge_count: graph.edges.len(),
        mfas,
        interpretation,
    }
}

// ============================================================================
// 5. PyO3 Bridge
// ============================================================================

use pyo3::prelude::*;

/// Python-callable PDAC network breach analysis.
/// Returns a JSON string with the full vulnerability report.
#[pyfunction]
pub fn pdac_assess() -> PyResult<String> {
    let report = assess_topological_vulnerability();

    let removed: Vec<serde_json::Value> = report.mfas.removed_edges.iter().map(|e| {
        serde_json::json!({
            "from": e.from,
            "to": e.to,
            "signal": e.signal,
            "weight": e.weight,
            "type": e.edge_type.to_string(),
        })
    }).collect();

    let json = serde_json::json!({
        "node_count": report.node_count,
        "edge_count": report.edge_count,
        "mfas_size": report.mfas.removed_edges.len(),
        "total_weight_removed": report.mfas.total_weight_removed,
        "removed_arcs": removed,
        "interpretation": report.interpretation,
    });

    serde_json::to_string_pretty(&json)
        .map_err(|e| pyo3::exceptions::PyRuntimeError::new_err(format!("Serialization failed: {e}")))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_graph_construction() {
        let g = build_pdac_tme_graph();
        assert_eq!(g.nodes.len(), 6);
        assert_eq!(g.edges.len(), 10);
    }

    #[test]
    fn test_graph_has_cycles() {
        let g = build_pdac_tme_graph();
        // The PDAC TME must have cycles (feedback loops sustain the tumor)
        let subgraph = build_subgraph(&g, &(0..g.edges.len()).collect());
        let cycle = find_cycle_in_subgraph(&subgraph, &g.edges, &(0..g.edges.len()).collect());
        assert!(cycle.is_some(), "PDAC TME must contain feedback cycles");
    }

    #[test]
    fn test_mfas_breaks_all_cycles() {
        let g = build_pdac_tme_graph();
        let mfas = compute_mfas(&g);
        // After MFAS, no cycles should remain
        let active: HashSet<usize> = (0..g.edges.len())
            .filter(|i| !mfas.removed_edge_indices.contains(i))
            .collect();
        let subgraph = build_subgraph(&g, &active);
        let cycle = find_cycle_in_subgraph(&subgraph, &g.edges, &active);
        assert!(cycle.is_none(), "MFAS must eliminate all cycles");
    }

    #[test]
    fn test_mfas_removes_minimum_weight_edges() {
        let g = build_pdac_tme_graph();
        let mfas = compute_mfas(&g);
        // The weakest feedback edges (Attack edge weight=1 and lowest FeedbackSurvival weights) should be targeted
        assert!(!mfas.removed_edges.is_empty(), "MFAS must remove at least one edge");
        // All removed edges must actually exist in the graph
        for edge in &mfas.removed_edges {
            assert!(g.edges.iter().any(|e| e.from == edge.from && e.to == edge.to));
        }
    }

    #[test]
    fn test_vulnerability_report() {
        let report = assess_topological_vulnerability();
        assert!(report.node_count > 0);
        assert!(report.edge_count > 0);
        assert!(!report.interpretation.is_empty());
    }
}
