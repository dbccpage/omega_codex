//! --- yaml
//! title: Reasoning Graph
//! file_name: reasoning_graph.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/ascent/lambdas/l029/reasoning_graph.rs
//! lambda: L029
//! tower_address: ascent/lambdas/l029/reasoning_graph.rs
//! status: Coal
//! invariance_level: Tier 3
//! logic_system: Subobject Classifier (Omega)
//! substrate: Rust
//! content_hash: f317b4b46e7e1a33154556c6e41ee93f90eca0d44e297d076c6b18a1deb1fd85
//! version: 2
//! ---
//! # Reasoning Graph — Graph-Based Search Over Proof States
//!
//! Replaces the monolithic 1-node DAG with a typed, scored reasoning graph.
//! Each node represents one reasoning artifact (prompt, begemot output, refinement,
//! merge). Edges encode parent-child derivation. L1 obstruction scores quantify
//! how far each node is from a valid proof.
//!
//! ## Key operations
//! - `insert` / `connect` — build the graph
//! - `score_node` / `score_all_nodes` — compute L1 obstruction per node
//! - `prune_by_threshold` — remove high-obstruction nodes
//! - `beam_select` — return top-K nodes by ascending L1
//! - `frontier` — leaf nodes sorted by L1 (expansion candidates)

use std::collections::HashMap;
use uuid::Uuid;

use crate::ascent::lambdas::l028::coboundary::{CoboundaryNorm, FinitePoset, Section};

// ---------------------------------------------------------------------------
// Enums
// ---------------------------------------------------------------------------

/// Classification of reasoning graph nodes.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum NodeType {
    /// The original prompt / problem statement.
    Prompt,
    /// Raw LLM output from a begemot candidate.
    MonkeyOutput,
    /// A refinement of an existing node (Koroviev/Woland pass).
    Refinement,
    /// A merge of multiple nodes into a combined artifact.
    Merge,
}

impl NodeType {
    pub fn as_str(&self) -> &'static str {
        match self {
            NodeType::Prompt => "prompt",
            NodeType::MonkeyOutput => "monkey_output",
            NodeType::Refinement => "refinement",
            NodeType::Merge => "merge",
        }
    }

    pub fn from_str(s: &str) -> Option<Self> {
        match s {
            "prompt" => Some(NodeType::Prompt),
            "monkey_output" => Some(NodeType::MonkeyOutput),
            "refinement" => Some(NodeType::Refinement),
            "merge" => Some(NodeType::Merge),
            _ => None,
        }
    }
}

/// Failure modes detected during scoring or validation.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum FailureMode {
    /// Semantic gap: content doesn't connect to parent reasoning.
    SemanticDetachment,
    /// Formal bound violated (e.g. invariant check failed).
    FormalBoundViolation,
    /// Content could not be parsed for scoring.
    ParseError,
    /// Proof is structurally incomplete.
    IncompleteProof,
}

impl FailureMode {
    pub fn as_str(&self) -> &'static str {
        match self {
            FailureMode::SemanticDetachment => "semantic_detachment",
            FailureMode::FormalBoundViolation => "formal_bound_violation",
            FailureMode::ParseError => "parse_error",
            FailureMode::IncompleteProof => "incomplete_proof",
        }
    }

    pub fn from_str(s: &str) -> Option<Self> {
        match s {
            "semantic_detachment" => Some(FailureMode::SemanticDetachment),
            "formal_bound_violation" => Some(FailureMode::FormalBoundViolation),
            "parse_error" => Some(FailureMode::ParseError),
            "incomplete_proof" => Some(FailureMode::IncompleteProof),
            _ => None,
        }
    }
}

// ---------------------------------------------------------------------------
// ReasoningNode
// ---------------------------------------------------------------------------

/// A single node in the reasoning graph.
#[derive(Clone, Debug)]
pub struct ReasoningNode {
    pub id: Uuid,
    pub content: String,
    pub node_type: NodeType,
    pub parents: Vec<Uuid>,
    pub children: Vec<Uuid>,
    pub l1_obstruction: f64,
    pub failures: Vec<FailureMode>,
    pub metadata: HashMap<String, String>,
}

impl ReasoningNode {
    pub fn new(content: String, node_type: NodeType) -> Self {
        Self {
            id: Uuid::new_v4(),
            content,
            node_type,
            parents: Vec::new(),
            children: Vec::new(),
            l1_obstruction: f64::NAN,
            failures: Vec::new(),
            metadata: HashMap::new(),
        }
    }

    pub fn with_id(id: Uuid, content: String, node_type: NodeType) -> Self {
        Self {
            id,
            content,
            node_type,
            parents: Vec::new(),
            children: Vec::new(),
            l1_obstruction: f64::NAN,
            failures: Vec::new(),
            metadata: HashMap::new(),
        }
    }

    /// True when this node has no children.
    pub fn is_leaf(&self) -> bool {
        self.children.is_empty()
    }

    /// True when this node has no parents.
    pub fn is_root(&self) -> bool {
        self.parents.is_empty()
    }
}

// ---------------------------------------------------------------------------
// ReasoningGraph
// ---------------------------------------------------------------------------

/// A directed acyclic graph of reasoning nodes.
pub struct ReasoningGraph {
    nodes: HashMap<Uuid, ReasoningNode>,
}

impl ReasoningGraph {
    pub fn new() -> Self {
        Self {
            nodes: HashMap::new(),
        }
    }

    /// Insert a node. Returns the node's id.
    pub fn insert(&mut self, node: ReasoningNode) -> Uuid {
        let id = node.id;
        self.nodes.insert(id, node);
        id
    }

    /// Create a directed edge: parent -> child.
    pub fn connect(&mut self, parent: Uuid, child: Uuid) {
        if let Some(p) = self.nodes.get_mut(&parent) {
            if !p.children.contains(&child) {
                p.children.push(child);
            }
        }
        if let Some(c) = self.nodes.get_mut(&child) {
            if !c.parents.contains(&parent) {
                c.parents.push(parent);
            }
        }
    }

    /// Retrieve a node by id.
    pub fn get(&self, id: &Uuid) -> Option<&ReasoningNode> {
        self.nodes.get(id)
    }

    /// Mutable reference to a node.
    pub fn get_mut(&mut self, id: &Uuid) -> Option<&mut ReasoningNode> {
        self.nodes.get_mut(id)
    }

    /// Number of nodes.
    pub fn node_count(&self) -> usize {
        self.nodes.len()
    }

    /// Number of directed edges (sum of children across all nodes).
    pub fn edge_count(&self) -> usize {
        self.nodes.values().map(|n| n.children.len()).sum()
    }

    /// Return ids of all leaf nodes (no children).
    pub fn leaf_nodes(&self) -> Vec<Uuid> {
        self.nodes
            .values()
            .filter(|n| n.is_leaf())
            .map(|n| n.id)
            .collect()
    }

    /// Return ids of all root nodes (no parents).
    pub fn root_nodes(&self) -> Vec<Uuid> {
        self.nodes
            .values()
            .filter(|n| n.is_root())
            .map(|n| n.id)
            .collect()
    }

    /// All node ids.
    pub fn all_ids(&self) -> Vec<Uuid> {
        self.nodes.keys().cloned().collect()
    }

    // -----------------------------------------------------------------------
    // STORY-301-002: Beam search + L1 pruning
    // -----------------------------------------------------------------------

    /// Remove all nodes with `l1_obstruction >= max_l1`.
    /// Cleans dangling parent/child references in remaining nodes.
    pub fn prune_by_threshold(&mut self, max_l1: f64) {
        let to_remove: Vec<Uuid> = self
            .nodes
            .iter()
            .filter(|(_, n)| n.l1_obstruction >= max_l1 || n.l1_obstruction.is_nan())
            .map(|(id, _)| *id)
            .collect();

        // Remove nodes via for_each
        to_remove.iter().for_each(|id| {
            self.nodes.remove(id);
        });

        // Clean dangling references via for_each
        let removed_set: std::collections::HashSet<Uuid> = to_remove.into_iter().collect();
        self.nodes.values_mut().for_each(|node| {
            node.parents.retain(|p| !removed_set.contains(p));
            node.children.retain(|c| !removed_set.contains(c));
        });
    }

    /// Return top-K node ids ordered by ascending L1 obstruction (best first).
    /// NaN-scored nodes sort last.
    pub fn beam_select(&self, k: usize) -> Vec<Uuid> {
        let mut scored: Vec<(Uuid, f64)> = self
            .nodes
            .iter()
            .map(|(id, n)| (*id, n.l1_obstruction))
            .collect();

        scored.sort_by(|a, b| {
            let fa = if a.1.is_nan() { f64::INFINITY } else { a.1 };
            let fb = if b.1.is_nan() { f64::INFINITY } else { b.1 };
            fa.partial_cmp(&fb).unwrap_or(std::cmp::Ordering::Equal)
        });

        scored.into_iter().take(k).map(|(id, _)| id).collect()
    }

    /// Return leaf nodes sorted by ascending L1 obstruction.
    pub fn frontier(&self) -> Vec<Uuid> {
        let mut leaves: Vec<(Uuid, f64)> = self
            .nodes
            .values()
            .filter(|n| n.is_leaf())
            .map(|n| (n.id, n.l1_obstruction))
            .collect();

        leaves.sort_by(|a, b| {
            let fa = if a.1.is_nan() { f64::INFINITY } else { a.1 };
            let fb = if b.1.is_nan() { f64::INFINITY } else { b.1 };
            fa.partial_cmp(&fb).unwrap_or(std::cmp::Ordering::Equal)
        });

        leaves.into_iter().map(|(id, _)| id).collect()
    }

    /// Check if any root-to-leaf path has all nodes with l1_obstruction == 0.0.
    pub fn has_zero_obstruction_path(&self) -> bool {
        // Use any() for early-termination semantics
        self.root_nodes()
            .iter()
            .any(|root| self.dfs_zero_path(root))
    }

    /// DFS helper: returns true if there exists a path from `node_id` to a leaf
    /// where every node (inclusive) has l1_obstruction == 0.0.
    /// NOTE: DFS recursion is irreducible; children iteration uses any() for early exit.
    fn dfs_zero_path(&self, node_id: &Uuid) -> bool {
        let node = match self.nodes.get(node_id) {
            Some(n) => n,
            None => return false,
        };

        if node.l1_obstruction != 0.0 {
            return false;
        }

        if node.is_leaf() {
            return true;
        }

        // DFS over children via any() for early termination
        node.children
            .iter()
            .any(|child_id| self.dfs_zero_path(child_id))
    }

    // -----------------------------------------------------------------------
    // STORY-301-003: Per-node L1 obstruction scoring
    // -----------------------------------------------------------------------

    /// Score a single node by building a FinitePoset from its content lines
    /// and computing l1_rigidity via CoboundaryNorm.
    ///
    /// Lines of content become poset nodes; consecutive lines become covering edges.
    /// Each line gets a section value proportional to its position.
    /// Unparseable (empty) nodes receive l1 = 1.0 + ParseError.
    pub fn score_node(&mut self, id: Uuid) {
        let node = match self.nodes.get(&id) {
            Some(n) => n.clone(),
            None => return,
        };

        let lines: Vec<&str> = node
            .content
            .lines()
            .filter(|l| !l.trim().is_empty())
            .collect();

        if lines.is_empty() {
            if let Some(n) = self.nodes.get_mut(&id) {
                n.l1_obstruction = 1.0;
                if !n.failures.contains(&FailureMode::ParseError) {
                    n.failures.push(FailureMode::ParseError);
                }
            }
            return;
        }

        // Build a mini poset: each non-empty line is a node, consecutive lines
        // form covering edges.
        let poset_nodes: Vec<String> = lines
            .iter()
            .enumerate()
            .map(|(i, _)| format!("L{}", i))
            .collect();

        // Covering edges via windows iterator
        let covering_edges: Vec<(String, String)> = poset_nodes
            .windows(2)
            .map(|pair| (pair[0].clone(), pair[1].clone()))
            .collect();

        let poset = FinitePoset {
            nodes: poset_nodes.clone(),
            covering_edges,
        };

        // Section: assign each line a value based on its byte-length normalized
        // to [0, 1]. This makes structurally varied content produce nonzero defects.
        let max_len = lines.iter().map(|l| l.len()).max().unwrap_or(1).max(1) as f64;

        // Build values map via enumerate + map + collect
        let values: HashMap<String, i64> = lines
            .iter()
            .enumerate()
            .map(|(i, line)| {
                // Encode the positional weight algebraically as an integer module mapping (e.g., scaled precision)
                let positional_weight = ((line.len() as f64 / max_len) * 1000.0) as i64;
                (poset_nodes[i].clone(), positional_weight)
            })
            .collect();

        let section = Section {
            values: values.into_iter().map(|(k, v)| (k, v as f64)).collect(),
        };
        let raw_l1 = CoboundaryNorm::compute_l1_rigidity(&poset, &section);

        // Normalize: per-edge density gives a [0, 1]-ish score.
        let density = CoboundaryNorm::per_bond_density(&poset, raw_l1).unwrap_or(0.0);

        if let Some(n) = self.nodes.get_mut(&id) {
            n.l1_obstruction = density;
        }
    }

    /// Score all nodes in the graph.
    pub fn score_all_nodes(&mut self) {
        let ids: Vec<Uuid> = self.nodes.keys().cloned().collect();
        ids.into_iter().for_each(|id| self.score_node(id));
    }

    // -----------------------------------------------------------------------
    // STORY-301-007 (partial): Metrics
    // -----------------------------------------------------------------------

    /// Compute summary metrics for this graph.
    pub fn metrics(&self) -> GraphMetrics {
        let node_count = self.node_count();
        let edge_count = self.edge_count();

        // Branch points: nodes with more than one child.
        let branch_points = self.nodes.values().filter(|n| n.children.len() > 1).count();

        // Beam width: number of leaves.
        let beam_width = self.leaf_nodes().len();

        // Best L1: minimum finite l1_obstruction.
        let best_l1 = self
            .nodes
            .values()
            .map(|n| n.l1_obstruction)
            .filter(|v| !v.is_nan())
            .fold(f64::INFINITY, f64::min);

        let best_l1 = if best_l1.is_infinite() {
            f64::NAN
        } else {
            best_l1
        };

        // Depth: longest root-to-leaf path.
        let depth = self.max_depth();

        // Zero-obstruction paths.
        let zero_obstruction_paths = self.count_zero_paths();

        GraphMetrics {
            node_count,
            edge_count,
            branch_points,
            beam_width,
            best_l1,
            depth,
            zero_obstruction_paths,
        }
    }

    fn max_depth(&self) -> usize {
        // Compute max depth via iterator max
        self.root_nodes()
            .iter()
            .map(|root| self.depth_from(root))
            .max()
            .unwrap_or(0)
    }

    fn depth_from(&self, node_id: &Uuid) -> usize {
        let node = match self.nodes.get(node_id) {
            Some(n) => n,
            None => return 0,
        };
        if node.is_leaf() {
            return 1;
        }
        // DFS is irreducible, but max over children uses iterator
        let max_child = node
            .children
            .iter()
            .map(|cid| self.depth_from(cid))
            .max()
            .unwrap_or(0);
        1 + max_child
    }

    fn count_zero_paths(&self) -> usize {
        // Sum via fold over roots
        self.root_nodes()
            .iter()
            .map(|root| self.count_zero_from(root))
            .sum()
    }

    fn count_zero_from(&self, node_id: &Uuid) -> usize {
        let node = match self.nodes.get(node_id) {
            Some(n) => n,
            None => return 0,
        };
        if node.l1_obstruction != 0.0 {
            return 0;
        }
        if node.is_leaf() {
            return 1;
        }
        // DFS is irreducible, but sum over children uses iterator
        node.children
            .iter()
            .map(|cid| self.count_zero_from(cid))
            .sum()
    }

    // -----------------------------------------------------------------------
    // Proof-space MCTS integration
    // -----------------------------------------------------------------------

    /// Import nodes from a ProofMCTSTree into this reasoning graph.
    ///
    /// Each MCTS node becomes a ReasoningNode with:
    /// - `content` = move key (or "root" for root node)
    /// - `node_type` = BegemotOutput (MCTS-generated candidates)
    /// - `l1_obstruction` = from the MCTS node
    /// - Parent/child relationships preserved
    ///
    /// Existing nodes with matching IDs are skipped (idempotent).
    pub fn sync_from_proof_mcts(
        &mut self,
        tree: &crate::ascent::engine::reasoning::proof_mcts::ProofMCTSTree,
    ) {
        let root_id = tree.root_id();

        // BFS through the tree
        let mut queue = std::collections::VecDeque::new();
        queue.push_back(root_id);
        let mut visited = std::collections::HashSet::new();

        while let Some(mcts_id) = queue.pop_front() {
            if visited.contains(&mcts_id) {
                continue;
            }
            visited.insert(mcts_id);

            let mcts_node = match tree.get_node(&mcts_id) {
                Some(n) => n,
                None => continue,
            };

            // Skip if already in the reasoning graph
            if self.nodes.contains_key(&mcts_id) {
                // Still traverse children
                for &child_id in &mcts_node.children {
                    queue.push_back(child_id);
                }
                continue;
            }

            // Determine content and node type
            let content = match &mcts_node.parent_move {
                Some(mv) => mv.key(),
                None => "mcts_root".to_string(),
            };

            let node_type = if mcts_node.parent_move.is_none() {
                NodeType::Prompt
            } else {
                NodeType::MonkeyOutput
            };

            let mut reasoning_node = ReasoningNode::with_id(mcts_id, content, node_type);
            reasoning_node.l1_obstruction = mcts_node.l1_obstruction;

            if let Some(parent_id) = mcts_node.parent_id {
                reasoning_node.parents.push(parent_id);
            }
            reasoning_node.children = mcts_node.children.clone();

            // Add metadata
            reasoning_node
                .metadata
                .insert("visit_count".to_string(), mcts_node.visit_count.to_string());
            reasoning_node
                .metadata
                .insert("q_value".to_string(), format!("{:.4}", mcts_node.q_value()));
            if mcts_node.is_terminal_success {
                reasoning_node
                    .metadata
                    .insert("terminal".to_string(), "success".to_string());
            }
            if mcts_node.is_terminal_failure {
                reasoning_node
                    .metadata
                    .insert("terminal".to_string(), "failure".to_string());
            }

            self.nodes.insert(mcts_id, reasoning_node);

            for &child_id in &mcts_node.children {
                queue.push_back(child_id);
            }
        }
    }

    // -----------------------------------------------------------------------
    // JSON serialization
    // -----------------------------------------------------------------------

    /// Serialize to a JSON-compatible string.
    pub fn to_json(&self) -> String {
        // Build nodes array via map + collect
        let nodes_arr: Vec<String> = self
            .nodes
            .values()
            .map(|node| {
                let parents_str: Vec<String> = node.parents.iter().map(|u| u.to_string()).collect();
                let children_str: Vec<String> =
                    node.children.iter().map(|u| u.to_string()).collect();
                let failures_str: Vec<&str> = node.failures.iter().map(|f| f.as_str()).collect();
                let meta_pairs: Vec<String> = node
                    .metadata
                    .iter()
                    .map(|(k, v)| format!("\"{}\":\"{}\"", k, v))
                    .collect();

                let l1_str = if node.l1_obstruction.is_nan() {
                    "null".to_string()
                } else {
                    format!("{}", node.l1_obstruction)
                };

                format!(
                    concat!(
                        "{{",
                        "\"id\":\"{}\",",
                        "\"content\":{},",
                        "\"node_type\":\"{}\",",
                        "\"parents\":[{}],",
                        "\"children\":[{}],",
                        "\"l1_obstruction\":{},",
                        "\"failures\":[{}],",
                        "\"metadata\":{{{}}}",
                        "}}"
                    ),
                    node.id,
                    serde_json_escape(&node.content),
                    node.node_type.as_str(),
                    parents_str
                        .iter()
                        .map(|s| format!("\"{}\"", s))
                        .collect::<Vec<_>>()
                        .join(","),
                    children_str
                        .iter()
                        .map(|s| format!("\"{}\"", s))
                        .collect::<Vec<_>>()
                        .join(","),
                    l1_str,
                    failures_str
                        .iter()
                        .map(|s| format!("\"{}\"", s))
                        .collect::<Vec<_>>()
                        .join(","),
                    meta_pairs.join(","),
                )
            })
            .collect();
        format!("{{\"nodes\":[{}]}}", nodes_arr.join(","))
    }
}

/// Deserialize a ReasoningGraph from JSON produced by `to_json()`.
///
/// Uses minimal manual parsing (serde_json::Value) to avoid requiring
/// Deserialize derives on every struct.
impl ReasoningGraph {
    pub fn from_json(json_str: &str) -> Result<Self, String> {
        let val: serde_json::Value =
            serde_json::from_str(json_str).map_err(|e| format!("JSON parse error: {}", e))?;

        let nodes_arr = val
            .get("nodes")
            .and_then(|v| v.as_array())
            .ok_or("missing 'nodes' array")?;

        let mut graph = ReasoningGraph::new();

        for nd in nodes_arr {
            let id_str = nd
                .get("id")
                .and_then(|v| v.as_str())
                .ok_or("node missing 'id'")?;
            let id =
                Uuid::parse_str(id_str).map_err(|e| format!("bad UUID '{}': {}", id_str, e))?;

            let content = nd
                .get("content")
                .and_then(|v| v.as_str())
                .unwrap_or("")
                .to_string();

            let node_type_str = nd
                .get("node_type")
                .and_then(|v| v.as_str())
                .unwrap_or("prompt");
            let node_type = NodeType::from_str(node_type_str).unwrap_or(NodeType::Prompt);

            let parents: Vec<Uuid> = nd
                .get("parents")
                .and_then(|v| v.as_array())
                .map(|arr| {
                    arr.iter()
                        .filter_map(|v| v.as_str())
                        .filter_map(|s| Uuid::parse_str(s).ok())
                        .collect()
                })
                .unwrap_or_default();

            let children: Vec<Uuid> = nd
                .get("children")
                .and_then(|v| v.as_array())
                .map(|arr| {
                    arr.iter()
                        .filter_map(|v| v.as_str())
                        .filter_map(|s| Uuid::parse_str(s).ok())
                        .collect()
                })
                .unwrap_or_default();

            let l1_obstruction = nd
                .get("l1_obstruction")
                .map(|v| {
                    if v.is_null() {
                        f64::NAN
                    } else {
                        v.as_f64().unwrap_or(f64::NAN)
                    }
                })
                .unwrap_or(f64::NAN);

            let failures: Vec<FailureMode> = nd
                .get("failures")
                .and_then(|v| v.as_array())
                .map(|arr| {
                    arr.iter()
                        .filter_map(|v| v.as_str())
                        .filter_map(FailureMode::from_str)
                        .collect()
                })
                .unwrap_or_default();

            let metadata: HashMap<String, String> = nd
                .get("metadata")
                .and_then(|v| v.as_object())
                .map(|obj| {
                    obj.iter()
                        .filter_map(|(k, v)| v.as_str().map(|s| (k.clone(), s.to_string())))
                        .collect()
                })
                .unwrap_or_default();

            let node = ReasoningNode {
                id,
                content,
                node_type,
                parents,
                children,
                l1_obstruction,
                failures,
                metadata,
            };
            graph.nodes.insert(id, node);
        }

        Ok(graph)
    }
}

impl Default for ReasoningGraph {
    fn default() -> Self {
        Self::new()
    }
}

/// Summary metrics for a ReasoningGraph.
#[derive(Clone, Debug)]
pub struct GraphMetrics {
    pub node_count: usize,
    pub edge_count: usize,
    pub branch_points: usize,
    pub beam_width: usize,
    pub best_l1: f64,
    pub depth: usize,
    pub zero_obstruction_paths: usize,
}

// ---------------------------------------------------------------------------
// Helpers
// ---------------------------------------------------------------------------

/// Minimal JSON string escaping (no serde dependency).
fn serde_json_escape(s: &str) -> String {
    // Build escaped string via fold over chars
    let inner: String = s
        .chars()
        .fold(String::with_capacity(s.len()), |mut acc, ch| {
            match ch {
                '"' => acc.push_str("\\\""),
                '\\' => acc.push_str("\\\\"),
                '\n' => acc.push_str("\\n"),
                '\r' => acc.push_str("\\r"),
                '\t' => acc.push_str("\\t"),
                c if (c as u32) < 0x20 => {
                    acc.push_str(&format!("\\u{:04x}", c as u32));
                }
                c => acc.push(c),
            }
            acc
        });
    format!("\"{}\"", inner)
}

// ---------------------------------------------------------------------------
// Tests
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_insert_and_connect() {
        let mut g = ReasoningGraph::new();
        let root = ReasoningNode::new("prompt".into(), NodeType::Prompt);
        let child = ReasoningNode::new("monkey 1".into(), NodeType::MonkeyOutput);
        let rid = g.insert(root);
        let cid = g.insert(child);
        g.connect(rid, cid);

        assert_eq!(g.node_count(), 2);
        assert_eq!(g.edge_count(), 1);
        assert_eq!(g.get(&rid).unwrap().children, vec![cid]);
        assert_eq!(g.get(&cid).unwrap().parents, vec![rid]);
    }

    #[test]
    fn test_leaf_and_root_nodes() {
        let mut g = ReasoningGraph::new();
        let r = g.insert(ReasoningNode::new("root".into(), NodeType::Prompt));
        let c1 = g.insert(ReasoningNode::new("c1".into(), NodeType::MonkeyOutput));
        let c2 = g.insert(ReasoningNode::new("c2".into(), NodeType::MonkeyOutput));
        g.connect(r, c1);
        g.connect(r, c2);

        let roots = g.root_nodes();
        assert_eq!(roots.len(), 1);
        assert!(roots.contains(&r));

        let leaves = g.leaf_nodes();
        assert_eq!(leaves.len(), 2);
        assert!(leaves.contains(&c1));
        assert!(leaves.contains(&c2));
    }

    #[test]
    fn test_prune_by_threshold() {
        let mut g = ReasoningGraph::new();
        let mut n1 = ReasoningNode::new("good".into(), NodeType::MonkeyOutput);
        n1.l1_obstruction = 0.2;
        let mut n2 = ReasoningNode::new("bad".into(), NodeType::MonkeyOutput);
        n2.l1_obstruction = 0.8;
        let mut root = ReasoningNode::new("root".into(), NodeType::Prompt);
        root.l1_obstruction = 0.0;

        let rid = g.insert(root);
        let id1 = g.insert(n1);
        let id2 = g.insert(n2);
        g.connect(rid, id1);
        g.connect(rid, id2);

        g.prune_by_threshold(0.5);

        assert_eq!(g.node_count(), 2);
        assert!(g.get(&id1).is_some());
        assert!(g.get(&id2).is_none());
        // Root's children cleaned.
        assert!(!g.get(&rid).unwrap().children.contains(&id2));
    }

    #[test]
    fn test_beam_select() {
        let mut g = ReasoningGraph::new();
        let mut a = ReasoningNode::new("a".into(), NodeType::MonkeyOutput);
        a.l1_obstruction = 0.5;
        let mut b = ReasoningNode::new("b".into(), NodeType::MonkeyOutput);
        b.l1_obstruction = 0.1;
        let mut c = ReasoningNode::new("c".into(), NodeType::MonkeyOutput);
        c.l1_obstruction = 0.9;

        let aid = g.insert(a);
        let bid = g.insert(b);
        let _cid = g.insert(c);

        let top2 = g.beam_select(2);
        assert_eq!(top2.len(), 2);
        assert_eq!(top2[0], bid); // best
        assert_eq!(top2[1], aid); // second
    }

    #[test]
    fn test_frontier() {
        let mut g = ReasoningGraph::new();
        let mut root = ReasoningNode::new("root".into(), NodeType::Prompt);
        root.l1_obstruction = 0.0;
        let mut leaf1 = ReasoningNode::new("l1".into(), NodeType::MonkeyOutput);
        leaf1.l1_obstruction = 0.3;
        let mut leaf2 = ReasoningNode::new("l2".into(), NodeType::MonkeyOutput);
        leaf2.l1_obstruction = 0.1;

        let rid = g.insert(root);
        let l1id = g.insert(leaf1);
        let l2id = g.insert(leaf2);
        g.connect(rid, l1id);
        g.connect(rid, l2id);

        let front = g.frontier();
        assert_eq!(front.len(), 2);
        assert_eq!(front[0], l2id); // lower L1 first
        assert_eq!(front[1], l1id);
    }

    #[test]
    fn test_zero_obstruction_path() {
        let mut g = ReasoningGraph::new();
        let mut r = ReasoningNode::new("r".into(), NodeType::Prompt);
        r.l1_obstruction = 0.0;
        let mut c = ReasoningNode::new("c".into(), NodeType::MonkeyOutput);
        c.l1_obstruction = 0.0;

        let rid = g.insert(r);
        let cid = g.insert(c);
        g.connect(rid, cid);

        assert!(g.has_zero_obstruction_path());

        // Break the path.
        g.get_mut(&cid).unwrap().l1_obstruction = 0.5;
        assert!(!g.has_zero_obstruction_path());
    }

    #[test]
    fn test_score_node_empty_content() {
        let mut g = ReasoningGraph::new();
        let node = ReasoningNode::new("".into(), NodeType::MonkeyOutput);
        let nid = g.insert(node);
        g.score_node(nid);

        let scored = g.get(&nid).unwrap();
        assert_eq!(scored.l1_obstruction, 1.0);
        assert!(scored.failures.contains(&FailureMode::ParseError));
    }

    #[test]
    fn test_score_node_with_content() {
        let mut g = ReasoningGraph::new();
        let node = ReasoningNode::new(
            "line one\nline two that is longer\nshort".into(),
            NodeType::MonkeyOutput,
        );
        let nid = g.insert(node);
        g.score_node(nid);

        let scored = g.get(&nid).unwrap();
        assert!(!scored.l1_obstruction.is_nan());
        assert!(scored.l1_obstruction >= 0.0);
        assert!(scored.failures.is_empty());
    }

    #[test]
    fn test_metrics() {
        let mut g = ReasoningGraph::new();
        let mut r = ReasoningNode::new("root".into(), NodeType::Prompt);
        r.l1_obstruction = 0.0;
        let mut c1 = ReasoningNode::new("c1".into(), NodeType::MonkeyOutput);
        c1.l1_obstruction = 0.2;
        let mut c2 = ReasoningNode::new("c2".into(), NodeType::MonkeyOutput);
        c2.l1_obstruction = 0.5;

        let rid = g.insert(r);
        let c1id = g.insert(c1);
        let c2id = g.insert(c2);
        g.connect(rid, c1id);
        g.connect(rid, c2id);

        let m = g.metrics();
        assert_eq!(m.node_count, 3);
        assert_eq!(m.edge_count, 2);
        assert_eq!(m.branch_points, 1); // root has 2 children
        assert_eq!(m.beam_width, 2); // 2 leaves
        assert!((m.best_l1 - 0.0).abs() < 1e-10);
        assert_eq!(m.depth, 2);
    }

    #[test]
    fn test_to_json_roundtrip_smoke() {
        let mut g = ReasoningGraph::new();
        let mut r = ReasoningNode::new("prompt text".into(), NodeType::Prompt);
        r.l1_obstruction = 0.0;
        g.insert(r);

        let json = g.to_json();
        assert!(json.contains("\"node_type\":\"prompt\""));
        assert!(json.contains("\"content\":\"prompt text\""));
    }

    #[test]
    fn test_from_json_roundtrip() {
        let mut g = ReasoningGraph::new();
        let mut root = ReasoningNode::new("root prompt".into(), NodeType::Prompt);
        root.l1_obstruction = 0.0;
        let mut child = ReasoningNode::new("monkey output".into(), NodeType::MonkeyOutput);
        child.l1_obstruction = 0.42;
        child.failures.push(FailureMode::SemanticDetachment);

        let rid = g.insert(root);
        let cid = g.insert(child);
        g.connect(rid, cid);

        let json = g.to_json();
        let g2 = ReasoningGraph::from_json(&json).expect("from_json should succeed");

        assert_eq!(g2.node_count(), 2);
        assert_eq!(g2.edge_count(), 1);

        let r2 = g2.get(&rid).unwrap();
        assert_eq!(r2.node_type, NodeType::Prompt);
        assert_eq!(r2.content, "root prompt");
        assert_eq!(r2.l1_obstruction, 0.0);
        assert!(r2.children.contains(&cid));

        let c2 = g2.get(&cid).unwrap();
        assert_eq!(c2.node_type, NodeType::MonkeyOutput);
        assert!((c2.l1_obstruction - 0.42).abs() < 1e-10);
        assert!(c2.failures.contains(&FailureMode::SemanticDetachment));
        assert!(c2.parents.contains(&rid));
    }

    #[test]
    fn test_from_json_nan_handling() {
        // NaN serialized as null should roundtrip.
        let mut g = ReasoningGraph::new();
        let n = ReasoningNode::new("unscored".into(), NodeType::Merge);
        assert!(n.l1_obstruction.is_nan());
        let nid = g.insert(n);

        let json = g.to_json();
        assert!(json.contains("\"l1_obstruction\":null"));

        let g2 = ReasoningGraph::from_json(&json).unwrap();
        let n2 = g2.get(&nid).unwrap();
        assert!(n2.l1_obstruction.is_nan());
    }

    #[test]
    fn test_from_json_score_roundtrip() {
        // Build graph, serialize, deserialize, score in Rust, verify.
        let mut g = ReasoningGraph::new();
        let root = ReasoningNode::new("problem".into(), NodeType::Prompt);
        let child = ReasoningNode::new(
            "short\na much longer line\nmedium".into(),
            NodeType::MonkeyOutput,
        );
        let rid = g.insert(root);
        let cid = g.insert(child);
        g.connect(rid, cid);

        let json = g.to_json();
        let mut g2 = ReasoningGraph::from_json(&json).unwrap();
        g2.score_all_nodes();

        let scored = g2.get(&cid).unwrap();
        assert!(!scored.l1_obstruction.is_nan());
        assert!(scored.l1_obstruction > 0.0);
    }
}
