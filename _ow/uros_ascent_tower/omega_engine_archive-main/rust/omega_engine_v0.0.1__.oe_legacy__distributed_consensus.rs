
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
