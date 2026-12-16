// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l041__distributed_consensus.rs bytes=19198 sha256=7339de731320e6509cdbbd6d3f02fd3b953d96146f203771401504216268d2af
//! --- yaml
//! title: distributed_consensus
//! status: Coal
//! invariance_level: Tier 5
//! logic_system: Topos Theory / Sheaf Cohomology / VSA
//! substrate: Rust
//! ---
//! # L041 — Distributed Consensus as Sheaf Gluing
//!
//! **Core thesis:** Distributed systems and Byzantine faults are topological
//! disconnects in a data presheaf over the network graph.
//!
//! 1. Raft/Paxos consensus ≡ sheaf gluing: if local sections (node states)
//!    agree on overlaps (message channels), they glue into a global section.
//! 2. Byzantine Fault Tolerance ≡ H^1 ≠ 0 cohomological obstruction on the
//!    network nerve.
//! 3. Turing Machine tape ≡ a Vector Symbolic Architecture (VSA) manifold
//!    where symbols are high-dimensional holographic vectors.
//!
//! Tower bridges:
//!   down → l041::group (symmetry of quorum permutations)
//!   across → l040::graphthry (graph Laplacian for network topology)
//!   up → l097 (cohomological machinery)

use std::collections::HashSet;

// ---------------------------------------------------------------------------
// 1. Network Presheaf — Nodes, Edges, Local Sections
// ---------------------------------------------------------------------------

/// A node in the distributed network.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct NodeId(pub usize);

/// A local section: the data value a node believes to be canonical.
#[derive(Debug, Clone, PartialEq)]
pub struct LocalSection {
    pub node: NodeId,
    pub term: u64,
    pub value: Vec<f64>,
    pub committed: bool,
}

/// An edge in the network nerve (communication channel).
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct NetworkEdge {
    pub src: usize,
    pub dst: usize,
}

/// The network presheaf: assigns a local section to each node and tracks
/// the restriction maps (message channels) between overlapping opens.
#[derive(Debug, Clone)]
pub struct NetworkPresheaf {
    pub nodes: Vec<LocalSection>,
    pub edges: Vec<NetworkEdge>,
    pub n: usize,
}

impl NetworkPresheaf {
    /// Construct a presheaf from `n` nodes with initial values.
    pub fn new(n: usize) -> Self {
        let nodes: Vec<LocalSection> = (0..n)
            .map(|i| LocalSection {
                node: NodeId(i),
                term: 0,
                value: vec![0.0],
                committed: false,
            })
            .collect();
        // Fully connected topology by default.
        let mut edges = Vec::new();
        for i in 0..n {
            for j in (i + 1)..n {
                edges.push(NetworkEdge { src: i, dst: j });
            }
        }
        Self { nodes, edges, n }
    }

    /// Compute the restriction discrepancy on edge (i,j):
    /// ||section_i - section_j||_1 on the overlap.
    pub fn restriction_discrepancy(&self, edge: &NetworkEdge) -> f64 {
        let si = &self.nodes[edge.src].value;
        let sj = &self.nodes[edge.dst].value;
        let len = si.len().min(sj.len());
        (0..len).map(|k| (si[k] - sj[k]).abs()).sum()
    }
}

// ---------------------------------------------------------------------------
// 2. Sheaf Gluing Condition (Consensus)
// ---------------------------------------------------------------------------

/// Result of checking the sheaf gluing (consensus) condition.
#[derive(Debug, Clone)]
pub struct GluingResult {
    /// True if all local sections agree on overlaps (consensus achieved).
    pub sections_glue: bool,
    /// The l1 defect: sum of all restriction discrepancies.
    pub l1_defect: f64,
    /// Per-edge discrepancies.
    pub edge_defects: Vec<(NetworkEdge, f64)>,
    /// The global section if gluing succeeds, else None.
    pub global_section: Option<Vec<f64>>,
}

/// Check if local sections glue into a consistent global section.
/// This is the topological formulation of Raft/Paxos agreement:
/// consensus ⟺ all restriction maps are compatible ⟺ H^0 = global section.
pub fn check_sheaf_gluing(presheaf: &NetworkPresheaf, tolerance: f64) -> GluingResult {
    let mut edge_defects = Vec::with_capacity(presheaf.edges.len());
    let mut l1_defect = 0.0_f64;

    for edge in &presheaf.edges {
        let d = presheaf.restriction_discrepancy(edge);
        l1_defect += d;
        edge_defects.push((edge.clone(), d));
    }

    let sections_glue = l1_defect <= tolerance;

    // If gluing succeeds, the global section is the average of all local
    // sections (they are all ε-close so averaging is well-defined).
    let global_section = if sections_glue && !presheaf.nodes.is_empty() {
        let dim = presheaf.nodes[0].value.len();
        let n = presheaf.nodes.len() as f64;
        let mut avg = vec![0.0; dim];
        for node in &presheaf.nodes {
            for (k, v) in node.value.iter().enumerate() {
                if k < dim {
                    avg[k] += v / n;
                }
            }
        }
        Some(avg)
    } else {
        None
    };

    GluingResult {
        sections_glue,
        l1_defect,
        edge_defects,
        global_section,
    }
}

// ---------------------------------------------------------------------------
// 3. Byzantine Fault Tolerance as H^1 Obstruction
// ---------------------------------------------------------------------------

/// Result of the cohomological Byzantine fault analysis.
#[derive(Debug, Clone)]
pub struct ByzantineObstruction {
    /// The first cohomology class H^1: non-zero iff Byzantine fault present.
    pub h1_norm: f64,
    /// True if H^1 ≠ 0 (Byzantine faults detected).
    pub is_obstructed: bool,
    /// Indices of nodes identified as Byzantine (faulty).
    pub byzantine_nodes: Vec<usize>,
    /// The maximum number of Byzantine faults tolerable: floor((n-1)/3).
    pub fault_tolerance: usize,
    /// Whether the system can still reach consensus despite faults.
    pub consensus_possible: bool,
}

/// Detect Byzantine faults as H^1 obstructions on the network nerve.
///
/// The Čech 1-cocycle condition on the nerve of the network cover:
///   δ¹(σ)(i,j) = section_j - section_i
/// If δ¹σ is not a coboundary, H^1 ≠ 0 and consensus is obstructed.
///
/// We identify Byzantine nodes as those whose local sections deviate
/// from the majority quorum beyond a tolerance.
pub fn detect_byzantine_obstruction(
    presheaf: &NetworkPresheaf,
    tolerance: f64,
) -> ByzantineObstruction {
    let n = presheaf.n;
    if n == 0 {
        return ByzantineObstruction {
            h1_norm: 0.0,
            is_obstructed: false,
            byzantine_nodes: Vec::new(),
            fault_tolerance: 0,
            consensus_possible: true,
        };
    }

    // Compute the median section (robust to outliers).
    let dim = presheaf.nodes[0].value.len();
    let mut median_section = vec![0.0_f64; dim];
    for d in 0..dim {
        let mut vals: Vec<f64> = presheaf.nodes.iter().map(|s| s.value[d]).collect();
        vals.sort_by(|a, b| a.partial_cmp(b).unwrap_or(std::cmp::Ordering::Equal));
        median_section[d] = vals[vals.len() / 2];
    }

    // A node is Byzantine if its l1-distance from the median exceeds tolerance.
    let mut byzantine_nodes = Vec::new();
    let mut h1_norm = 0.0_f64;
    for (i, node) in presheaf.nodes.iter().enumerate() {
        let deviation: f64 = node
            .value
            .iter()
            .zip(median_section.iter())
            .map(|(a, b)| (a - b).abs())
            .sum();
        if deviation > tolerance {
            byzantine_nodes.push(i);
            h1_norm += deviation;
        }
    }

    let fault_tolerance = if n > 0 { (n - 1) / 3 } else { 0 };
    let is_obstructed = !byzantine_nodes.is_empty();
    let consensus_possible = byzantine_nodes.len() <= fault_tolerance;

    ByzantineObstruction {
        h1_norm,
        is_obstructed,
        byzantine_nodes,
        fault_tolerance,
        consensus_possible,
    }
}

// ---------------------------------------------------------------------------
// 4. Quorum Intersection (Sheaf Theoretic)
// ---------------------------------------------------------------------------

/// Verify the quorum intersection property:
/// Any two quorums Q1, Q2 must share at least one honest node.
/// This is the topological condition for sheaf descent.
pub fn quorum_intersection(q1: &[usize], q2: &[usize], byzantine: &[usize]) -> bool {
    let byz_set: HashSet<usize> = byzantine.iter().copied().collect();
    let q1_honest: HashSet<usize> = q1
        .iter()
        .copied()
        .filter(|x| !byz_set.contains(x))
        .collect();
    let q2_honest: HashSet<usize> = q2
        .iter()
        .copied()
        .filter(|x| !byz_set.contains(x))
        .collect();
    q1_honest.intersection(&q2_honest).next().is_some()
}

// ---------------------------------------------------------------------------
// 5. Turing Machine Tape as VSA Manifold
// ---------------------------------------------------------------------------

/// A symbol in the VSA (Vector Symbolic Architecture) representation.
/// Each tape symbol is encoded as a high-dimensional bipolar vector {-1, +1}^d.
#[derive(Debug, Clone)]
pub struct VsaSymbol {
    pub label: String,
    pub vector: Vec<f64>,
}

impl VsaSymbol {
    /// Generate a random bipolar VSA vector of dimension `d` using a seed.
    pub fn random(label: &str, d: usize, seed: u64) -> Self {
        let mut vec = Vec::with_capacity(d);
        let mut state = seed;
        for _ in 0..d {
            // Simple LCG PRNG for deterministic generation.
            state = state
                .wrapping_mul(6364136223846793005)
                .wrapping_add(1442695040888963407);
            let bit = (state >> 33) & 1;
            vec.push(if bit == 0 { -1.0 } else { 1.0 });
        }
        Self {
            label: label.to_string(),
            vector: vec,
        }
    }

    /// Cosine similarity between two VSA vectors.
    pub fn cosine_similarity(&self, other: &VsaSymbol) -> f64 {
        let dot: f64 = self
            .vector
            .iter()
            .zip(other.vector.iter())
            .map(|(a, b)| a * b)
            .sum();
        let norm_a: f64 = self.vector.iter().map(|x| x * x).sum::<f64>().sqrt();
        let norm_b: f64 = other.vector.iter().map(|x| x * x).sum::<f64>().sqrt();
        if norm_a < 1e-15 || norm_b < 1e-15 {
            return 0.0;
        }
        dot / (norm_a * norm_b)
    }
}

/// The Turing Machine tape modeled as a VSA manifold.
/// Each cell is a high-dimensional vector; state transitions are
/// geometric rotations (binding) in hyperdimensional space.
#[derive(Debug, Clone)]
pub struct VsaTuringTape {
    /// Dimension of the VSA space.
    pub dim: usize,
    /// The tape cells as superposition vectors.
    pub cells: Vec<Vec<f64>>,
    /// Current head position.
    pub head: usize,
    /// Symbol codebook: maps symbol labels to VSA vectors.
    pub codebook: Vec<VsaSymbol>,
}

impl VsaTuringTape {
    /// Create a tape with `length` cells, VSA dimension `dim`, and given symbols.
    pub fn new(length: usize, dim: usize, symbol_labels: &[&str]) -> Self {
        let codebook: Vec<VsaSymbol> = symbol_labels
            .iter()
            .enumerate()
            .map(|(i, label)| VsaSymbol::random(label, dim, (i as u64 + 1) * 31337))
            .collect();

        // Initialize all cells to the blank symbol (first in codebook).
        let blank = if codebook.is_empty() {
            vec![0.0; dim]
        } else {
            codebook[0].vector.clone()
        };
        let cells = vec![blank; length];

        Self {
            dim,
            cells,
            head: 0,
            codebook,
        }
    }

    /// Write a symbol at the current head position by replacing with its VSA vector.
    pub fn write(&mut self, symbol_idx: usize) {
        if symbol_idx < self.codebook.len() && self.head < self.cells.len() {
            self.cells[self.head] = self.codebook[symbol_idx].vector.clone();
        }
    }

    /// Read the current cell by finding the closest codebook symbol (argmax cosine).
    pub fn read(&self) -> Option<usize> {
        if self.cells.is_empty() || self.codebook.is_empty() {
            return None;
        }
        let cell_sym = VsaSymbol {
            label: "query".to_string(),
            vector: self.cells[self.head].clone(),
        };
        let mut best_idx = 0;
        let mut best_sim = f64::NEG_INFINITY;
        for (i, sym) in self.codebook.iter().enumerate() {
            let sim = cell_sym.cosine_similarity(sym);
            if sim > best_sim {
                best_sim = sim;
                best_idx = i;
            }
        }
        Some(best_idx)
    }

    /// Move the head: +1 right, -1 left (clamped).
    pub fn move_head(&mut self, direction: i32) {
        if direction > 0 && self.head + 1 < self.cells.len() {
            self.head += 1;
        } else if direction < 0 && self.head > 0 {
            self.head -= 1;
        }
    }

    /// Superposition energy: l1-norm of the tape state (measures complexity).
    pub fn tape_energy(&self) -> f64 {
        self.cells
            .iter()
            .flat_map(|c| c.iter())
            .map(|x| x.abs())
            .sum()
    }
}

// ---------------------------------------------------------------------------
// 6. Consensus Round Simulation (Raft-like)
// ---------------------------------------------------------------------------

/// Simulate a single consensus round.
/// Each non-Byzantine node broadcasts its value; the leader proposes
/// the median. Nodes accept if within tolerance. Returns updated presheaf.
pub fn consensus_round(
    presheaf: &mut NetworkPresheaf,
    leader: usize,
    byzantine_set: &HashSet<usize>,
    tolerance: f64,
) -> bool {
    if leader >= presheaf.n {
        return false;
    }

    // Leader proposes its own value.
    let proposal = presheaf.nodes[leader].value.clone();
    let new_term = presheaf.nodes[leader].term + 1;

    let mut accept_count = 0_usize;
    for i in 0..presheaf.n {
        if byzantine_set.contains(&i) {
            continue; // Byzantine nodes do not follow protocol.
        }
        let dist: f64 = presheaf.nodes[i]
            .value
            .iter()
            .zip(proposal.iter())
            .map(|(a, b)| (a - b).abs())
            .sum();
        if dist <= tolerance || i == leader {
            presheaf.nodes[i].value = proposal.clone();
            presheaf.nodes[i].term = new_term;
            presheaf.nodes[i].committed = true;
            accept_count += 1;
        }
    }

    // Majority quorum: strictly more than n/2 accepts.
    let honest_count = presheaf.n - byzantine_set.len();
    accept_count > honest_count / 2
}

// ---------------------------------------------------------------------------
// Tests
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_sheaf_gluing_consensus() {
        let mut presheaf = NetworkPresheaf::new(5);
        // All nodes agree on the same value → gluing succeeds.
        for node in &mut presheaf.nodes {
            node.value = vec![42.0];
        }
        let result = check_sheaf_gluing(&presheaf, 1e-9);
        assert!(result.sections_glue);
        assert!(result.l1_defect < 1e-9);
        assert!(result.global_section.is_some());
    }

    #[test]
    fn test_sheaf_gluing_failure() {
        let mut presheaf = NetworkPresheaf::new(3);
        presheaf.nodes[0].value = vec![1.0];
        presheaf.nodes[1].value = vec![1.0];
        presheaf.nodes[2].value = vec![100.0]; // Divergent node.
        let result = check_sheaf_gluing(&presheaf, 1e-3);
        assert!(!result.sections_glue);
        assert!(result.l1_defect > 1.0);
    }

    #[test]
    fn test_byzantine_obstruction() {
        let mut presheaf = NetworkPresheaf::new(7);
        // 5 honest nodes, 2 Byzantine.
        for i in 0..5 {
            presheaf.nodes[i].value = vec![10.0];
        }
        presheaf.nodes[5].value = vec![999.0]; // Byzantine.
        presheaf.nodes[6].value = vec![-500.0]; // Byzantine.

        let result = detect_byzantine_obstruction(&presheaf, 1.0);
        assert!(result.is_obstructed);
        assert!(result.h1_norm > 0.0);
        assert_eq!(result.byzantine_nodes.len(), 2);
        // floor((7-1)/3) = 2, so consensus is still possible.
        assert!(result.consensus_possible);
    }

    #[test]
    fn test_byzantine_too_many_faults() {
        let mut presheaf = NetworkPresheaf::new(4);
        presheaf.nodes[0].value = vec![1.0];
        presheaf.nodes[1].value = vec![100.0]; // Byzantine
        presheaf.nodes[2].value = vec![-100.0]; // Byzantine
        presheaf.nodes[3].value = vec![1.0];

        let result = detect_byzantine_obstruction(&presheaf, 5.0);
        // floor((4-1)/3) = 1, but 2 byzantine → consensus impossible.
        assert!(result.is_obstructed);
        assert!(!result.consensus_possible);
    }

    #[test]
    fn test_quorum_intersection() {
        let q1 = vec![0, 1, 2];
        let q2 = vec![2, 3, 4];
        let byzantine = vec![2]; // Node 2 is byzantine.
                                 // Without node 2, Q1_honest={0,1}, Q2_honest={3,4} → no intersection.
        assert!(!quorum_intersection(&q1, &q2, &byzantine));

        // If node 2 is honest, they share node 2.
        assert!(quorum_intersection(&q1, &q2, &[]));
    }

    #[test]
    fn test_vsa_turing_tape() {
        let mut tape = VsaTuringTape::new(10, 1000, &["blank", "0", "1"]);
        // Write symbol "1" (idx 2) at position 0.
        tape.write(2);
        let read_sym = tape.read().unwrap();
        assert_eq!(read_sym, 2); // Should read back "1".

        // Move right and write "0" (idx 1).
        tape.move_head(1);
        tape.write(1);
        assert_eq!(tape.read().unwrap(), 1);

        // VSA auto-orthogonality: distinct symbols have near-zero cosine.
        let sim = tape.codebook[1].cosine_similarity(&tape.codebook[2]);
        assert!(
            sim.abs() < 0.2,
            "VSA symbols should be quasi-orthogonal, got {sim}"
        );
    }

    #[test]
    fn test_consensus_round() {
        let mut presheaf = NetworkPresheaf::new(5);
        for i in 0..5 {
            presheaf.nodes[i].value = vec![i as f64];
        }
        let byzantine: HashSet<usize> = HashSet::new();
        let committed = consensus_round(&mut presheaf, 0, &byzantine, 100.0);
        assert!(committed);
        // All should have leader's value now.
        for node in &presheaf.nodes {
            assert_eq!(node.value, vec![0.0]);
        }
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l041__distributed_consensus.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__distributed_consensus.rs bytes=12390 sha256=084de75acb00d0e037237d3ec9c92feea5422585cf7fff142562496dd79ffc55

use std::collections::HashSet;

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct NodeId(pub usize);

#[derive(Debug, Clone, PartialEq)]
pub struct LocalSection {
    pub node: NodeId,
    pub term: u64,
    pub value: Vec<f64>,
    pub committed: bool,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct NetworkEdge {
    pub src: usize,
    pub dst: usize,
}

#[derive(Debug, Clone)]
pub struct NetworkPresheaf {
    pub nodes: Vec<LocalSection>,
    pub edges: Vec<NetworkEdge>,
    pub n: usize,
}

impl NetworkPresheaf {
    pub fn new(n: usize) -> Self {
        let nodes: Vec<LocalSection> = (0..n)
            .map(|i| LocalSection {
                node: NodeId(i),
                term: 0,
                value: vec![0.0],
                committed: false,
            })
            .collect();
        let mut edges = Vec::new();
        for i in 0..n {
            for j in (i + 1)..n {
                edges.push(NetworkEdge { src: i, dst: j });
            }
        }
        Self { nodes, edges, n }
    }

    pub fn restriction_discrepancy(&self, edge: &NetworkEdge) -> f64 {
        let si = &self.nodes[edge.src].value;
        let sj = &self.nodes[edge.dst].value;
        let len = si.len().min(sj.len());
        (0..len).map(|k| (si[k] - sj[k]).abs()).sum()
    }
}

#[derive(Debug, Clone)]
pub struct GluingResult {
    pub sections_glue: bool,
    pub l1_defect: f64,
    pub edge_defects: Vec<(NetworkEdge, f64)>,
    pub global_section: Option<Vec<f64>>,
}

pub fn check_sheaf_gluing(presheaf: &NetworkPresheaf, tolerance: f64) -> GluingResult {
    let mut edge_defects = Vec::with_capacity(presheaf.edges.len());
    let mut l1_defect = 0.0_f64;

    for edge in &presheaf.edges {
        let d = presheaf.restriction_discrepancy(edge);
        l1_defect += d;
        edge_defects.push((edge.clone(), d));
    }

    let sections_glue = l1_defect <= tolerance;

    let global_section = if sections_glue && !presheaf.nodes.is_empty() {
        let dim = presheaf.nodes[0].value.len();
        let n = presheaf.nodes.len() as f64;
        let mut avg = vec![0.0; dim];
        for node in &presheaf.nodes {
            for (k, v) in node.value.iter().enumerate() {
                if k < dim {
                    avg[k] += v / n;
                }
            }
        }
        Some(avg)
    } else {
        None
    };

    GluingResult {
        sections_glue,
        l1_defect,
        edge_defects,
        global_section,
    }
}

#[derive(Debug, Clone)]
pub struct ByzantineObstruction {
    pub h1_norm: f64,
    pub is_obstructed: bool,
    pub byzantine_nodes: Vec<usize>,
    pub fault_tolerance: usize,
    pub consensus_possible: bool,
}

pub fn detect_byzantine_obstruction(
    presheaf: &NetworkPresheaf,
    tolerance: f64,
) -> ByzantineObstruction {
    let n = presheaf.n;
    if n == 0 {
        return ByzantineObstruction {
            h1_norm: 0.0,
            is_obstructed: false,
            byzantine_nodes: Vec::new(),
            fault_tolerance: 0,
            consensus_possible: true,
        };
    }

    let dim = presheaf.nodes[0].value.len();
    let mut median_section = vec![0.0_f64; dim];
    for d in 0..dim {
        let mut vals: Vec<f64> = presheaf.nodes.iter().map(|s| s.value[d]).collect();
        vals.sort_by(|a, b| a.partial_cmp(b).unwrap_or(std::cmp::Ordering::Equal));
        median_section[d] = vals[vals.len() / 2];
    }

    let mut byzantine_nodes = Vec::new();
    let mut h1_norm = 0.0_f64;
    for (i, node) in presheaf.nodes.iter().enumerate() {
        let deviation: f64 = node
            .value
            .iter()
            .zip(median_section.iter())
            .map(|(a, b)| (a - b).abs())
            .sum();
        if deviation > tolerance {
            byzantine_nodes.push(i);
            h1_norm += deviation;
        }
    }

    let fault_tolerance = if n > 0 { (n - 1) / 3 } else { 0 };
    let is_obstructed = !byzantine_nodes.is_empty();
    let consensus_possible = byzantine_nodes.len() <= fault_tolerance;

    ByzantineObstruction {
        h1_norm,
        is_obstructed,
        byzantine_nodes,
        fault_tolerance,
        consensus_possible,
    }
}

pub fn quorum_intersection(q1: &[usize], q2: &[usize], byzantine: &[usize]) -> bool {
    let byz_set: HashSet<usize> = byzantine.iter().copied().collect();
    let q1_honest: HashSet<usize> = q1
        .iter()
        .copied()
        .filter(|x| !byz_set.contains(x))
        .collect();
    let q2_honest: HashSet<usize> = q2
        .iter()
        .copied()
        .filter(|x| !byz_set.contains(x))
        .collect();
    q1_honest.intersection(&q2_honest).next().is_some()
}

#[derive(Debug, Clone)]
pub struct VsaSymbol {
    pub label: String,
    pub vector: Vec<f64>,
}

impl VsaSymbol {
    pub fn random(label: &str, d: usize, seed: u64) -> Self {
        let mut vec = Vec::with_capacity(d);
        let mut state = seed;
        for _ in 0..d {
            state = state
                .wrapping_mul(6364136223846793005)
                .wrapping_add(1442695040888963407);
            let bit = (state >> 33) & 1;
            vec.push(if bit == 0 { -1.0 } else { 1.0 });
        }
        Self {
            label: label.to_string(),
            vector: vec,
        }
    }

    pub fn cosine_similarity(&self, other: &VsaSymbol) -> f64 {
        let dot: f64 = self
            .vector
            .iter()
            .zip(other.vector.iter())
            .map(|(a, b)| a * b)
            .sum();
        let norm_a: f64 = self.vector.iter().map(|x| x * x).sum::<f64>().sqrt();
        let norm_b: f64 = other.vector.iter().map(|x| x * x).sum::<f64>().sqrt();
        if norm_a < 1e-15 || norm_b < 1e-15 {
            return 0.0;
        }
        dot / (norm_a * norm_b)
    }
}

#[derive(Debug, Clone)]
pub struct VsaTuringTape {
    pub dim: usize,
    pub cells: Vec<Vec<f64>>,
    pub head: usize,
    pub codebook: Vec<VsaSymbol>,
}

impl VsaTuringTape {
    pub fn new(length: usize, dim: usize, symbol_labels: &[&str]) -> Self {
        let codebook: Vec<VsaSymbol> = symbol_labels
            .iter()
            .enumerate()
            .map(|(i, label)| VsaSymbol::random(label, dim, (i as u64 + 1) * 31337))
            .collect();

        let blank = if codebook.is_empty() {
            vec![0.0; dim]
        } else {
            codebook[0].vector.clone()
        };
        let cells = vec![blank; length];

        Self {
            dim,
            cells,
            head: 0,
            codebook,
        }
    }

    pub fn write(&mut self, symbol_idx: usize) {
        if symbol_idx < self.codebook.len() && self.head < self.cells.len() {
            self.cells[self.head] = self.codebook[symbol_idx].vector.clone();
        }
    }

    pub fn read(&self) -> Option<usize> {
        if self.cells.is_empty() || self.codebook.is_empty() {
            return None;
        }
        let cell_sym = VsaSymbol {
            label: "query".to_string(),
            vector: self.cells[self.head].clone(),
        };
        let mut best_idx = 0;
        let mut best_sim = f64::NEG_INFINITY;
        for (i, sym) in self.codebook.iter().enumerate() {
            let sim = cell_sym.cosine_similarity(sym);
            if sim > best_sim {
                best_sim = sim;
                best_idx = i;
            }
        }
        Some(best_idx)
    }

    pub fn move_head(&mut self, direction: i32) {
        if direction > 0 && self.head + 1 < self.cells.len() {
            self.head += 1;
        } else if direction < 0 && self.head > 0 {
            self.head -= 1;
        }
    }

    pub fn tape_energy(&self) -> f64 {
        self.cells
            .iter()
            .flat_map(|c| c.iter())
            .map(|x| x.abs())
            .sum()
    }
}

pub fn consensus_round(
    presheaf: &mut NetworkPresheaf,
    leader: usize,
    byzantine_set: &HashSet<usize>,
    tolerance: f64,
) -> bool {
    if leader >= presheaf.n {
        return false;
    }

    let proposal = presheaf.nodes[leader].value.clone();
    let new_term = presheaf.nodes[leader].term + 1;

    let mut accept_count = 0_usize;
    for i in 0..presheaf.n {
        if byzantine_set.contains(&i) {
            continue; // Byzantine nodes do not follow protocol.
        }
        let dist: f64 = presheaf.nodes[i]
            .value
            .iter()
            .zip(proposal.iter())
            .map(|(a, b)| (a - b).abs())
            .sum();
        if dist <= tolerance || i == leader {
            presheaf.nodes[i].value = proposal.clone();
            presheaf.nodes[i].term = new_term;
            presheaf.nodes[i].committed = true;
            accept_count += 1;
        }
    }

    let honest_count = presheaf.n - byzantine_set.len();
    accept_count > honest_count / 2
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_sheaf_gluing_consensus() {
        let mut presheaf = NetworkPresheaf::new(5);
        for node in &mut presheaf.nodes {
            node.value = vec![42.0];
        }
        let result = check_sheaf_gluing(&presheaf, 1e-9);
        assert!(result.sections_glue);
        assert!(result.l1_defect < 1e-9);
        assert!(result.global_section.is_some());
    }

    #[test]
    fn test_sheaf_gluing_failure() {
        let mut presheaf = NetworkPresheaf::new(3);
        presheaf.nodes[0].value = vec![1.0];
        presheaf.nodes[1].value = vec![1.0];
        presheaf.nodes[2].value = vec![100.0]; // Divergent node.
        let result = check_sheaf_gluing(&presheaf, 1e-3);
        assert!(!result.sections_glue);
        assert!(result.l1_defect > 1.0);
    }

    #[test]
    fn test_byzantine_obstruction() {
        let mut presheaf = NetworkPresheaf::new(7);
        for i in 0..5 {
            presheaf.nodes[i].value = vec![10.0];
        }
        presheaf.nodes[5].value = vec![999.0]; // Byzantine.
        presheaf.nodes[6].value = vec![-500.0]; // Byzantine.

        let result = detect_byzantine_obstruction(&presheaf, 1.0);
        assert!(result.is_obstructed);
        assert!(result.h1_norm > 0.0);
        assert_eq!(result.byzantine_nodes.len(), 2);
        assert!(result.consensus_possible);
    }

    #[test]
    fn test_byzantine_too_many_faults() {
        let mut presheaf = NetworkPresheaf::new(4);
        presheaf.nodes[0].value = vec![1.0];
        presheaf.nodes[1].value = vec![100.0]; // Byzantine
        presheaf.nodes[2].value = vec![-100.0]; // Byzantine
        presheaf.nodes[3].value = vec![1.0];

        let result = detect_byzantine_obstruction(&presheaf, 5.0);
        assert!(result.is_obstructed);
        assert!(!result.consensus_possible);
    }

    #[test]
    fn test_quorum_intersection() {
        let q1 = vec![0, 1, 2];
        let q2 = vec![2, 3, 4];
        let byzantine = vec![2]; // Node 2 is byzantine.
        assert!(!quorum_intersection(&q1, &q2, &byzantine));

        assert!(quorum_intersection(&q1, &q2, &[]));
    }

    #[test]
    fn test_vsa_turing_tape() {
        let mut tape = VsaTuringTape::new(10, 1000, &["blank", "0", "1"]);
        tape.write(2);
        let read_sym = tape.read().unwrap();
        assert_eq!(read_sym, 2); // Should read back "1".

        tape.move_head(1);
        tape.write(1);
        assert_eq!(tape.read().unwrap(), 1);

        let sim = tape.codebook[1].cosine_similarity(&tape.codebook[2]);
        assert!(
            sim.abs() < 0.2,
            "VSA symbols should be quasi-orthogonal, got {sim}"
        );
    }

    #[test]
    fn test_consensus_round() {
        let mut presheaf = NetworkPresheaf::new(5);
        for i in 0..5 {
            presheaf.nodes[i].value = vec![i as f64];
        }
        let byzantine: HashSet<usize> = HashSet::new();
        let committed = consensus_round(&mut presheaf, 0, &byzantine, 100.0);
        assert!(committed);
        for node in &presheaf.nodes {
            assert_eq!(node.value, vec![0.0]);
        }
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__distributed_consensus.rs
