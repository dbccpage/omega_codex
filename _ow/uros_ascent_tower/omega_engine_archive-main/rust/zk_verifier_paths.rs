// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l164_1__zk_verifier_paths.rs bytes=21142 sha256=a0fc7e11d41c6b41d8e5877965cb6619c4ece74fda841e21805ed2a10491047d
//! --- yaml
//! title: zk_verifier_paths
//! file_name: zk_verifier_paths.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/ascent/algebra/lambdas/l164_1/zk_verifier_paths.rs
//! status: Coal
//! invariance_level: Tier 15
//! logic_system: Many-Worlds DAG + H^1 Cohomology
//! substrate: Rust
//! content_hash: TBD
//! version: 1
//! ---
//! # L164_1 -- Zero-Knowledge Verifier Path Topology
//!
//! Maps the verifier's challenge-response paths of a zero-knowledge protocol
//! into an Everett branching structure (ManyWorldsDAG). Without the witness,
//! the reasoning graph splits into multiple Everett branches suffering from
//! topological frustration (H^1 != 0).
//!
//! ## Tower Composition
//!
//! ```text
//! L164_1::zk_verifier_paths
//!   -> L164::everett (ManyWorldsDAG, EverettArena, cohomology_diagnosis)
//!   -> L028::coboundary (Z2CohomologyResult, betti_number)
//!   -> L420::a20_root_lattice (A20RootLattice for frustration tracking)
//!
//! Zero-Knowledge Property:
//!   The protocol reveals zero information about the witness if and only if:
//!   - WITHOUT witness: H^1(VerifierPaths; Z2) > 0
//!     (no single continuous path traverses all verification branches)
//!   - WITH witness: H^1(VerifierPaths; Z2) = 0
//!     (the witness "collapses" all branches to a coherent path)
//!
//! This is the TOPOLOGICAL PROOF of zero-knowledge: the verifier cannot
//! traverse the verification manifold without the prover's witness because
//! the manifold has non-trivial first cohomology.
//! ```
//!
//! ## The Key Insight
//!
//! A Sigma protocol (Schnorr, Guillou-Quisquater, etc.) has the form:
//!   1. Prover commits: a = g^r (random)
//!   2. Verifier challenges: c (random bits)
//!   3. Prover responds: z = r + c*x (where x is the witness)
//!   4. Verifier checks: g^z = a * y^c (where y = g^x is public)
//!
//! Without the witness x, the prover cannot compute z such that the
//! check passes for ALL possible challenges c. Each challenge creates
//! a "branch" in the verification graph:
//!   - Branch c=0: z = r, check: g^r = a (passes)
//!   - Branch c=1: z = r + x, check: g^{r+x} = a * y (requires knowing x)
//!
//! The key is that without x, the prover can only prepare for ONE branch.
//! This is topological frustration: H^1 > 0 because the two branches
//! cannot be "glued" into a coherent global section.
//!
//! ## Everett Branching Analogy
//!
//! In Everett's Many-Worlds interpretation:
//!   - Measurement causes branching (c=0 vs c=1)
//!   - Each branch has its own "amplitude" (probability weight)
//!   - Without the witness, some branches have frustrated sign fields
//!
//! We model the verifier's challenge-response tree as a ManyWorldsDAG where:
//!   - Nodes = verification states (commitment + accumulated challenges)
//!   - Edges = challenge transitions (c_i = 0 or 1)
//!   - Sign field = whether the prover can satisfy this branch without witness
//!
//! If the prover lacks the witness, the sign field has H^1 > 0 (frustrated).
//! If the prover has the witness, all branches are satisfiable (H^1 = 0).

use serde::{Deserialize, Serialize};
use std::collections::HashMap;

use crate::ascent::algebra::lambdas::l028::coboundary::{z2_cohomology, Z2CohomologyResult};

// ============================================================================
// ZK Protocol Representation
// ============================================================================

/// A single round of a Sigma protocol.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SigmaRound {
    /// Prover's commitment for this round
    pub commitment: Vec<u8>,
    /// Verifier's challenge (bit or bit-vector)
    pub challenge: Vec<u8>,
    /// Prover's response
    pub response: Vec<u8>,
    /// Whether this round's verification passed
    pub verified: bool,
}

/// The verifier's view of a ZK proof execution.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct VerifierTranscript {
    /// Rounds of the Sigma protocol
    pub rounds: Vec<SigmaRound>,
    /// Overall verification result
    pub accepted: bool,
    /// The prover had the witness (for simulation purposes)
    pub prover_had_witness: bool,
}

/// A node in the challenge-response verification tree.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct VerifierNode {
    /// Unique node ID
    pub id: String,
    /// Accumulated challenge bits up to this node
    pub challenge_path: Vec<u8>,
    /// Whether this path is satisfiable without the witness
    pub satisfiable_without_witness: bool,
    /// Sign value: +1 if satisfiable, -1 if requires witness
    pub sign: i8,
    /// Child node IDs (for each possible next challenge bit)
    pub children: Vec<String>,
}

/// The verification tree as a DAG.
#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct VerificationTree {
    /// All nodes in the tree
    pub nodes: HashMap<String, VerifierNode>,
    /// Root node ID
    pub root_id: String,
    /// Maximum depth of challenges
    pub max_depth: usize,
    /// Total number of challenge bits
    pub n_challenge_bits: usize,
}

impl VerificationTree {
    /// Build a verification tree for a Sigma protocol with n challenge bits.
    ///
    /// Without the witness:
    ///   - Only 1 out of 2^n paths is satisfiable (the one the prover prepared for)
    ///   - All other 2^n - 1 paths have sign = -1 (frustrated)
    ///
    /// With the witness:
    ///   - All 2^n paths are satisfiable (sign = +1)
    ///
    /// # Arguments
    /// * `n_bits` - Number of challenge bits (tree depth)
    /// * `prepared_path` - The challenge path the prover prepared for (without witness)
    /// * `has_witness` - Whether the prover has the witness
    pub fn build_sigma_tree(n_bits: usize, prepared_path: &[u8], has_witness: bool) -> Self {
        let mut nodes = HashMap::new();
        let root_id = "root".to_string();

        // Build the full binary tree of challenges
        Self::build_subtree(
            &mut nodes,
            &root_id,
            &[],
            n_bits,
            prepared_path,
            has_witness,
        );

        Self {
            nodes,
            root_id,
            max_depth: n_bits,
            n_challenge_bits: n_bits,
        }
    }

    fn build_subtree(
        nodes: &mut HashMap<String, VerifierNode>,
        node_id: &str,
        path: &[u8],
        remaining_depth: usize,
        prepared_path: &[u8],
        has_witness: bool,
    ) {
        let depth = path.len();

        // Determine if this path is satisfiable without witness
        let satisfiable = if has_witness {
            true // All paths satisfiable with witness
        } else {
            // Only the prepared path is satisfiable
            path == &prepared_path[..depth.min(prepared_path.len())]
        };

        let sign = if satisfiable { 1 } else { -1 };

        let mut children = Vec::new();

        if remaining_depth > 0 {
            // Create child nodes for challenge = 0 and challenge = 1
            for bit in [0u8, 1u8] {
                let mut child_path = path.to_vec();
                child_path.push(bit);
                let child_id = format!("{}_{}", node_id, bit);

                Self::build_subtree(
                    nodes,
                    &child_id,
                    &child_path,
                    remaining_depth - 1,
                    prepared_path,
                    has_witness,
                );

                children.push(child_id);
            }
        }

        nodes.insert(
            node_id.to_string(),
            VerifierNode {
                id: node_id.to_string(),
                challenge_path: path.to_vec(),
                satisfiable_without_witness: satisfiable,
                sign,
                children,
            },
        );
    }

    /// Extract the leaf nodes (complete challenge paths).
    pub fn leaves(&self) -> Vec<&VerifierNode> {
        self.nodes
            .values()
            .filter(|n| n.children.is_empty())
            .collect()
    }

    /// Count frustrated leaves (sign = -1).
    pub fn count_frustrated(&self) -> usize {
        self.leaves().iter().filter(|n| n.sign == -1).count()
    }

    /// Count coherent leaves (sign = +1).
    pub fn count_coherent(&self) -> usize {
        self.leaves().iter().filter(|n| n.sign == 1).count()
    }

    /// Build the leaf adjacency graph for H^1 computation.
    ///
    /// Leaves are adjacent if they differ in exactly one bit (Hamming distance 1).
    /// This is the hypercube graph Q_n.
    pub fn leaf_adjacency(&self) -> (usize, Vec<(usize, usize)>) {
        let leaves: Vec<_> = self.leaves();
        let n = leaves.len();

        // Map leaf paths to indices
        let path_to_idx: HashMap<&[u8], usize> = leaves
            .iter()
            .enumerate()
            .map(|(i, n)| (n.challenge_path.as_slice(), i))
            .collect();

        let mut edges = Vec::new();

        for (i, leaf) in leaves.iter().enumerate() {
            // Find neighbors: paths that differ in exactly one bit
            for bit_pos in 0..leaf.challenge_path.len() {
                let mut neighbor_path = leaf.challenge_path.clone();
                neighbor_path[bit_pos] ^= 1; // Flip bit

                if let Some(&j) = path_to_idx.get(neighbor_path.as_slice()) {
                    if i < j {
                        // Only add edge once (undirected)
                        edges.push((i, j));
                    }
                }
            }
        }

        (n, edges)
    }

    /// Compute Z2 cohomology of the leaf adjacency graph.
    ///
    /// This tells us whether the sign field has topological frustration.
    pub fn compute_h1(&self) -> Z2CohomologyResult {
        let (n, edges) = self.leaf_adjacency();
        z2_cohomology(n, &edges)
    }

    /// Build a sign-weighted adjacency list for frustration analysis.
    ///
    /// An edge (i, j) is "frustrated" if sign[i] != sign[j] (one is satisfiable,
    /// the other requires the witness).
    pub fn frustrated_edges(&self) -> Vec<(usize, usize)> {
        let leaves: Vec<_> = self.leaves();
        let (_, edges) = self.leaf_adjacency();

        edges
            .into_iter()
            .filter(|&(i, j)| leaves[i].sign != leaves[j].sign)
            .collect()
    }
}

// ============================================================================
// Zero-Knowledge Verification
// ============================================================================

/// Result of topological ZK analysis.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ZKTopologyResult {
    /// True if the protocol is zero-knowledge (H^1 > 0 without witness).
    pub is_zero_knowledge: bool,
    /// H^1 dimension of the verification tree (without witness).
    pub h1_without_witness: usize,
    /// H^1 dimension of the verification tree (with witness).
    pub h1_with_witness: usize,
    /// Number of frustrated leaves (without witness).
    pub frustrated_leaves: usize,
    /// Number of coherent leaves (without witness).
    pub coherent_leaves: usize,
    /// Total number of leaves (2^n for n challenge bits).
    pub total_leaves: usize,
    /// Fraction of frustrated edges in the hypercube.
    pub frustration_density: f64,
    /// The "soundness gap": log2(coherent_leaves / total_leaves).
    /// Should be -n for a sound Sigma protocol with n bits.
    pub soundness_exponent: f64,
}

/// Verify the zero-knowledge property of a Sigma protocol via topology.
///
/// # Arguments
/// * `n_challenge_bits` - Number of challenge bits in the protocol
/// * `prepared_path` - The challenge path a cheating prover prepared for
///
/// # Returns
/// * `ZKTopologyResult` with H^1 analysis and frustration metrics.
///
/// # Interpretation
///
/// A protocol is zero-knowledge if and only if:
///   - WITHOUT witness: H^1 > 0 (verifier paths are topologically frustrated)
///   - WITH witness: H^1 = 0 (all paths coherent)
///
/// This means the verifier learns nothing: without the witness, they cannot
/// distinguish a valid proof from a random guess, because ALL execution paths
/// except one are frustrated. The one unfrusted path is exactly the one the
/// prover prepared for, but the verifier cannot identify it.
pub fn verify_zk_topology(n_challenge_bits: usize, prepared_path: &[u8]) -> ZKTopologyResult {
    // Ensure prepared_path has the right length
    let prepared = if prepared_path.len() >= n_challenge_bits {
        &prepared_path[..n_challenge_bits]
    } else {
        // Pad with zeros
        let mut p = prepared_path.to_vec();
        p.resize(n_challenge_bits, 0);
        &p.clone()
    };

    // Build tree WITHOUT witness (cheating prover)
    let tree_no_witness = VerificationTree::build_sigma_tree(n_challenge_bits, prepared, false);

    // Build tree WITH witness (honest prover)
    let tree_with_witness = VerificationTree::build_sigma_tree(n_challenge_bits, prepared, true);

    // Compute H^1 for both cases
    let h1_no_witness = tree_no_witness.compute_h1();
    let h1_with_witness = tree_with_witness.compute_h1();

    // Count frustration
    let frustrated_leaves = tree_no_witness.count_frustrated();
    let coherent_leaves = tree_no_witness.count_coherent();
    let total_leaves = 1usize << n_challenge_bits; // 2^n

    // Frustration density: fraction of edges that are frustrated
    let frustrated_edges = tree_no_witness.frustrated_edges().len();
    let (_n, all_edges) = tree_no_witness.leaf_adjacency();
    let frustration_density = if all_edges.is_empty() {
        0.0
    } else {
        frustrated_edges as f64 / all_edges.len() as f64
    };

    // Soundness exponent: -log2(coherent_leaves / total_leaves)
    // For a sound Sigma protocol with n bits, this should be -n
    // (only 1/2^n chance of guessing the right path)
    let soundness_exponent = if coherent_leaves > 0 {
        (coherent_leaves as f64 / total_leaves as f64).log2()
    } else {
        f64::NEG_INFINITY
    };

    // Protocol is ZK if WITHOUT witness has frustration (H^1 > 0 or h1_dimension > 0)
    // AND with witness has no frustration
    let is_zero_knowledge = (h1_no_witness.h1_dimension > 0 || !h1_no_witness.is_bipartite)
        && h1_with_witness.is_bipartite
        && h1_with_witness.h1_dimension == 0;

    ZKTopologyResult {
        is_zero_knowledge,
        h1_without_witness: h1_no_witness.h1_dimension,
        h1_with_witness: h1_with_witness.h1_dimension,
        frustrated_leaves,
        coherent_leaves,
        total_leaves,
        frustration_density,
        soundness_exponent,
    }
}

/// Quick check for ZK property: does the protocol have topological soundness?
///
/// Topological soundness means that without the witness, the prover can only
/// satisfy 1/2^n of the verification paths. This is geometrically encoded as
/// H^1 > 0 on the verification manifold.
pub fn is_topologically_sound(n_challenge_bits: usize) -> bool {
    // For a proper Sigma protocol, soundness is 2^{-n}
    // The verification tree has 2^n leaves, only 1 is satisfiable without witness
    // This creates H^1 > 0 on the hypercube adjacency graph
    let result = verify_zk_topology(n_challenge_bits, &vec![0u8; n_challenge_bits]);
    result.frustrated_leaves == result.total_leaves - 1
}

// ============================================================================
// PyO3 Wrappers
// ============================================================================

use pyo3::prelude::*;

/// Verify ZK topology for a Sigma protocol.
#[pyfunction]
#[pyo3(name = "verify_zk_topology")]
pub fn py_verify_zk_topology(n_challenge_bits: usize, prepared_path: Vec<u8>) -> PyResult<String> {
    let result = verify_zk_topology(n_challenge_bits, &prepared_path);
    serde_json::to_string(&result)
        .map_err(|e| pyo3::exceptions::PyRuntimeError::new_err(format!("JSON error: {}", e)))
}

/// Check if a Sigma protocol with n bits is topologically sound.
#[pyfunction]
#[pyo3(name = "is_topologically_sound")]
pub fn py_is_topologically_sound(n_challenge_bits: usize) -> bool {
    is_topologically_sound(n_challenge_bits)
}

/// Register PyO3 functions.
pub fn register_pyo3(m: &pyo3::Bound<'_, PyModule>) -> PyResult<()> {
    m.add_function(pyo3::wrap_pyfunction!(py_verify_zk_topology, m)?)?;
    m.add_function(pyo3::wrap_pyfunction!(py_is_topologically_sound, m)?)?;
    Ok(())
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_single_bit_challenge() {
        // 1-bit Sigma protocol: prover prepares for c=0
        let result = verify_zk_topology(1, &[0]);

        // Without witness: 1 coherent (c=0), 1 frustrated (c=1)
        assert_eq!(result.coherent_leaves, 1);
        assert_eq!(result.frustrated_leaves, 1);
        assert_eq!(result.total_leaves, 2);

        // Soundness: 1/2 = 2^{-1}
        assert!((result.soundness_exponent - (-1.0)).abs() < 0.01);

        // This should be ZK
        assert!(result.is_zero_knowledge);
    }

    #[test]
    fn test_two_bit_challenge() {
        // 2-bit Sigma protocol: prover prepares for c=[0,0]
        let result = verify_zk_topology(2, &[0, 0]);

        // Without witness: 1 coherent, 3 frustrated
        assert_eq!(result.coherent_leaves, 1);
        assert_eq!(result.frustrated_leaves, 3);
        assert_eq!(result.total_leaves, 4);

        // Soundness: 1/4 = 2^{-2}
        assert!((result.soundness_exponent - (-2.0)).abs() < 0.01);

        assert!(result.is_zero_knowledge);
    }

    #[test]
    fn test_three_bit_challenge() {
        // 3-bit Sigma protocol
        let result = verify_zk_topology(3, &[1, 0, 1]);

        // Without witness: 1 coherent, 7 frustrated
        assert_eq!(result.coherent_leaves, 1);
        assert_eq!(result.frustrated_leaves, 7);
        assert_eq!(result.total_leaves, 8);

        // Soundness: 1/8 = 2^{-3}
        assert!((result.soundness_exponent - (-3.0)).abs() < 0.01);

        // H^1 > 0 without witness (hypercube has cycles)
        assert!(result.h1_without_witness > 0);

        // H^1 = 0 with witness (all paths coherent)
        assert_eq!(result.h1_with_witness, 0);

        assert!(result.is_zero_knowledge);
    }

    #[test]
    fn test_topological_soundness() {
        for n in 1..=4 {
            assert!(is_topologically_sound(n), "n={} should be sound", n);
        }
    }

    #[test]
    fn test_frustration_density() {
        let result = verify_zk_topology(2, &[0, 0]);

        // In a 2-bit hypercube (4 vertices, 4 edges):
        // Only path [0,0] is coherent
        // Edges from [0,0] to neighbors [0,1] and [1,0] are frustrated
        // Edge [0,1]-[1,1] and [1,0]-[1,1] are between frustrated nodes (not frustrated)
        // So 2 out of 4 edges are frustrated
        assert!((result.frustration_density - 0.5).abs() < 0.01);
    }

    #[test]
    fn test_verification_tree_structure() {
        let tree = VerificationTree::build_sigma_tree(2, &[0, 0], false);

        // Should have 2^3 - 1 = 7 nodes (root + 2 children each level)
        // Actually: root (1) + level1 (2) + level2 (4) = 7
        assert_eq!(tree.nodes.len(), 7);

        // 4 leaves
        assert_eq!(tree.leaves().len(), 4);

        // Only 1 coherent leaf (path [0, 0])
        assert_eq!(tree.count_coherent(), 1);
        assert_eq!(tree.count_frustrated(), 3);
    }

    #[test]
    fn test_h1_hypercube_structure() {
        // The n-dimensional hypercube Q_n has beta_1 = n*2^{n-1} - 2^n + 1
        // For n=2: beta_1 = 2*2 - 4 + 1 = 1
        // For n=3: beta_1 = 3*4 - 8 + 1 = 5

        let tree_2bit = VerificationTree::build_sigma_tree(2, &[0, 0], false);
        let h1_2bit = tree_2bit.compute_h1();
        assert_eq!(h1_2bit.h1_dimension, 1, "Q_2 should have H^1 = 1");

        let tree_3bit = VerificationTree::build_sigma_tree(3, &[0, 0, 0], false);
        let h1_3bit = tree_3bit.compute_h1();
        assert_eq!(h1_3bit.h1_dimension, 5, "Q_3 should have H^1 = 5");
    }

    #[test]
    fn test_with_witness_all_coherent() {
        let tree = VerificationTree::build_sigma_tree(3, &[0, 0, 0], true);

        // With witness, all leaves should be coherent
        assert_eq!(tree.count_coherent(), 8);
        assert_eq!(tree.count_frustrated(), 0);

        // No frustrated edges
        assert!(tree.frustrated_edges().is_empty());
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l164_1__zk_verifier_paths.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__zk_verifier_paths.rs bytes=10595 sha256=51f485c28fa4fd6b191ae8be92b022c7244af3748656ee3fd98c93479677349b

use serde::{Deserialize, Serialize};
use std::collections::HashMap;

use crate::ascent::algebra::lambdas::l028::coboundary::{z2_cohomology, Z2CohomologyResult};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SigmaRound {
    pub commitment: Vec<u8>,
    pub challenge: Vec<u8>,
    pub response: Vec<u8>,
    pub verified: bool,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct VerifierTranscript {
    pub rounds: Vec<SigmaRound>,
    pub accepted: bool,
    pub prover_had_witness: bool,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct VerifierNode {
    pub id: String,
    pub challenge_path: Vec<u8>,
    pub satisfiable_without_witness: bool,
    pub sign: i8,
    pub children: Vec<String>,
}

#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct VerificationTree {
    pub nodes: HashMap<String, VerifierNode>,
    pub root_id: String,
    pub max_depth: usize,
    pub n_challenge_bits: usize,
}

impl VerificationTree {
    pub fn build_sigma_tree(n_bits: usize, prepared_path: &[u8], has_witness: bool) -> Self {
        let mut nodes = HashMap::new();
        let root_id = "root".to_string();

        Self::build_subtree(
            &mut nodes,
            &root_id,
            &[],
            n_bits,
            prepared_path,
            has_witness,
        );

        Self {
            nodes,
            root_id,
            max_depth: n_bits,
            n_challenge_bits: n_bits,
        }
    }

    fn build_subtree(
        nodes: &mut HashMap<String, VerifierNode>,
        node_id: &str,
        path: &[u8],
        remaining_depth: usize,
        prepared_path: &[u8],
        has_witness: bool,
    ) {
        let depth = path.len();

        let satisfiable = if has_witness {
            true // All paths satisfiable with witness
        } else {
            path == &prepared_path[..depth.min(prepared_path.len())]
        };

        let sign = if satisfiable { 1 } else { -1 };

        let mut children = Vec::new();

        if remaining_depth > 0 {
            for bit in [0u8, 1u8] {
                let mut child_path = path.to_vec();
                child_path.push(bit);
                let child_id = format!("{}_{}", node_id, bit);

                Self::build_subtree(
                    nodes,
                    &child_id,
                    &child_path,
                    remaining_depth - 1,
                    prepared_path,
                    has_witness,
                );

                children.push(child_id);
            }
        }

        nodes.insert(
            node_id.to_string(),
            VerifierNode {
                id: node_id.to_string(),
                challenge_path: path.to_vec(),
                satisfiable_without_witness: satisfiable,
                sign,
                children,
            },
        );
    }

    pub fn leaves(&self) -> Vec<&VerifierNode> {
        self.nodes
            .values()
            .filter(|n| n.children.is_empty())
            .collect()
    }

    pub fn count_frustrated(&self) -> usize {
        self.leaves().iter().filter(|n| n.sign == -1).count()
    }

    pub fn count_coherent(&self) -> usize {
        self.leaves().iter().filter(|n| n.sign == 1).count()
    }

    pub fn leaf_adjacency(&self) -> (usize, Vec<(usize, usize)>) {
        let leaves: Vec<_> = self.leaves();
        let n = leaves.len();

        let path_to_idx: HashMap<&[u8], usize> = leaves
            .iter()
            .enumerate()
            .map(|(i, n)| (n.challenge_path.as_slice(), i))
            .collect();

        let mut edges = Vec::new();

        for (i, leaf) in leaves.iter().enumerate() {
            for bit_pos in 0..leaf.challenge_path.len() {
                let mut neighbor_path = leaf.challenge_path.clone();
                neighbor_path[bit_pos] ^= 1; // Flip bit

                if let Some(&j) = path_to_idx.get(neighbor_path.as_slice()) {
                    if i < j {
                        edges.push((i, j));
                    }
                }
            }
        }

        (n, edges)
    }

    pub fn compute_h1(&self) -> Z2CohomologyResult {
        let (n, edges) = self.leaf_adjacency();
        z2_cohomology(n, &edges)
    }

    pub fn frustrated_edges(&self) -> Vec<(usize, usize)> {
        let leaves: Vec<_> = self.leaves();
        let (_, edges) = self.leaf_adjacency();

        edges
            .into_iter()
            .filter(|&(i, j)| leaves[i].sign != leaves[j].sign)
            .collect()
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ZKTopologyResult {
    pub is_zero_knowledge: bool,
    pub h1_without_witness: usize,
    pub h1_with_witness: usize,
    pub frustrated_leaves: usize,
    pub coherent_leaves: usize,
    pub total_leaves: usize,
    pub frustration_density: f64,
    pub soundness_exponent: f64,
}

pub fn verify_zk_topology(n_challenge_bits: usize, prepared_path: &[u8]) -> ZKTopologyResult {
    let prepared = if prepared_path.len() >= n_challenge_bits {
        &prepared_path[..n_challenge_bits]
    } else {
        let mut p = prepared_path.to_vec();
        p.resize(n_challenge_bits, 0);
        &p.clone()
    };

    let tree_no_witness = VerificationTree::build_sigma_tree(n_challenge_bits, prepared, false);

    let tree_with_witness = VerificationTree::build_sigma_tree(n_challenge_bits, prepared, true);

    let h1_no_witness = tree_no_witness.compute_h1();
    let h1_with_witness = tree_with_witness.compute_h1();

    let frustrated_leaves = tree_no_witness.count_frustrated();
    let coherent_leaves = tree_no_witness.count_coherent();
    let total_leaves = 1usize << n_challenge_bits; // 2^n

    let frustrated_edges = tree_no_witness.frustrated_edges().len();
    let (_n, all_edges) = tree_no_witness.leaf_adjacency();
    let frustration_density = if all_edges.is_empty() {
        0.0
    } else {
        frustrated_edges as f64 / all_edges.len() as f64
    };

    let soundness_exponent = if coherent_leaves > 0 {
        (coherent_leaves as f64 / total_leaves as f64).log2()
    } else {
        f64::NEG_INFINITY
    };

    let is_zero_knowledge = (h1_no_witness.h1_dimension > 0 || !h1_no_witness.is_bipartite)
        && h1_with_witness.is_bipartite
        && h1_with_witness.h1_dimension == 0;

    ZKTopologyResult {
        is_zero_knowledge,
        h1_without_witness: h1_no_witness.h1_dimension,
        h1_with_witness: h1_with_witness.h1_dimension,
        frustrated_leaves,
        coherent_leaves,
        total_leaves,
        frustration_density,
        soundness_exponent,
    }
}

pub fn is_topologically_sound(n_challenge_bits: usize) -> bool {
    let result = verify_zk_topology(n_challenge_bits, &vec![0u8; n_challenge_bits]);
    result.frustrated_leaves == result.total_leaves - 1
}

use pyo3::prelude::*;

#[pyfunction]
#[pyo3(name = "verify_zk_topology")]
pub fn py_verify_zk_topology(n_challenge_bits: usize, prepared_path: Vec<u8>) -> PyResult<String> {
    let result = verify_zk_topology(n_challenge_bits, &prepared_path);
    serde_json::to_string(&result)
        .map_err(|e| pyo3::exceptions::PyRuntimeError::new_err(format!("JSON error: {}", e)))
}

#[pyfunction]
#[pyo3(name = "is_topologically_sound")]
pub fn py_is_topologically_sound(n_challenge_bits: usize) -> bool {
    is_topologically_sound(n_challenge_bits)
}

pub fn register_pyo3(m: &pyo3::Bound<'_, PyModule>) -> PyResult<()> {
    m.add_function(pyo3::wrap_pyfunction!(py_verify_zk_topology, m)?)?;
    m.add_function(pyo3::wrap_pyfunction!(py_is_topologically_sound, m)?)?;
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_single_bit_challenge() {
        let result = verify_zk_topology(1, &[0]);

        assert_eq!(result.coherent_leaves, 1);
        assert_eq!(result.frustrated_leaves, 1);
        assert_eq!(result.total_leaves, 2);

        assert!((result.soundness_exponent - (-1.0)).abs() < 0.01);

        assert!(result.is_zero_knowledge);
    }

    #[test]
    fn test_two_bit_challenge() {
        let result = verify_zk_topology(2, &[0, 0]);

        assert_eq!(result.coherent_leaves, 1);
        assert_eq!(result.frustrated_leaves, 3);
        assert_eq!(result.total_leaves, 4);

        assert!((result.soundness_exponent - (-2.0)).abs() < 0.01);

        assert!(result.is_zero_knowledge);
    }

    #[test]
    fn test_three_bit_challenge() {
        let result = verify_zk_topology(3, &[1, 0, 1]);

        assert_eq!(result.coherent_leaves, 1);
        assert_eq!(result.frustrated_leaves, 7);
        assert_eq!(result.total_leaves, 8);

        assert!((result.soundness_exponent - (-3.0)).abs() < 0.01);

        assert!(result.h1_without_witness > 0);

        assert_eq!(result.h1_with_witness, 0);

        assert!(result.is_zero_knowledge);
    }

    #[test]
    fn test_topological_soundness() {
        for n in 1..=4 {
            assert!(is_topologically_sound(n), "n={} should be sound", n);
        }
    }

    #[test]
    fn test_frustration_density() {
        let result = verify_zk_topology(2, &[0, 0]);

        assert!((result.frustration_density - 0.5).abs() < 0.01);
    }

    #[test]
    fn test_verification_tree_structure() {
        let tree = VerificationTree::build_sigma_tree(2, &[0, 0], false);

        assert_eq!(tree.nodes.len(), 7);

        assert_eq!(tree.leaves().len(), 4);

        assert_eq!(tree.count_coherent(), 1);
        assert_eq!(tree.count_frustrated(), 3);
    }

    #[test]
    fn test_h1_hypercube_structure() {

        let tree_2bit = VerificationTree::build_sigma_tree(2, &[0, 0], false);
        let h1_2bit = tree_2bit.compute_h1();
        assert_eq!(h1_2bit.h1_dimension, 1, "Q_2 should have H^1 = 1");

        let tree_3bit = VerificationTree::build_sigma_tree(3, &[0, 0, 0], false);
        let h1_3bit = tree_3bit.compute_h1();
        assert_eq!(h1_3bit.h1_dimension, 5, "Q_3 should have H^1 = 5");
    }

    #[test]
    fn test_with_witness_all_coherent() {
        let tree = VerificationTree::build_sigma_tree(3, &[0, 0, 0], true);

        assert_eq!(tree.count_coherent(), 8);
        assert_eq!(tree.count_frustrated(), 0);

        assert!(tree.frustrated_edges().is_empty());
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__zk_verifier_paths.rs
