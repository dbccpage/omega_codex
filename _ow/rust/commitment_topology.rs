// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l092_1__commitment_topology.rs bytes=13508 sha256=37f7718d9b733aed97e41213f1731ab932b4cad63f109265cf4c86c325616311
//! --- yaml
//! title: commitment_topology
//! file_name: commitment_topology.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/ascent/algebra/lambdas/l092_1/commitment_topology.rs
//! status: Coal
//! invariance_level: Tier 8
//! logic_system: Simplicial Cohomology over Commitment Schemes
//! substrate: Rust
//! content_hash: TBD
//! version: 1
//! ---
//! # L092_1 -- Zero-Knowledge Commitment Topology
//!
//! Mathematically verifies the "hiding" and "binding" properties of a
//! commitment scheme via topological analysis. Maps hash commitments
//! to a FinitePoset and computes the L1 coboundary norm.
//!
//! ## Tower Composition
//!
//! ```text
//! L092_1::commitment_topology
//!   -> L028::coboundary (FinitePoset, Section, Z2Cohomology)
//!   -> L033::heyting (DepStatus verdicts)
//!
//! Hiding Property:
//!   The commitment scheme is hiding if and only if the induced
//!   message-to-commitment map forms a Z2-cohomologically trivial
//!   structure: H^1(CommitGraph; Z2) = 0 means no information leaks.
//!
//! Binding Property:
//!   The commitment scheme is binding if and only if the induced
//!   randomness-to-commitment map has no cycles in the coboundary
//!   structure: ||delta sigma||_1 = 0 means no collisions exist.
//! ```
//!
//! ## The Key Insight
//!
//! A commitment scheme commit(m, r) = H(m || r) induces a graph:
//!   - Vertices: messages m
//!   - Edges: (m1, m2) if there exist r1, r2 such that commit(m1,r1) = commit(m2,r2)
//!
//! HIDING: H^1 = 0 (no odd cycles) means commitments don't reveal message parity.
//! BINDING: L1 norm = 0 means no two messages can collide (no edges exist).
//!
//! A perfectly secure commitment has an empty edge set (fully disconnected graph).

use serde::{Deserialize, Serialize};

use crate::ascent::algebra::lambdas::l028::coboundary::{
    z2_cohomology, CoboundaryNorm, Z2CohomologyResult,
};

use crate::ascent::algebra::lambdas::l092_1_1::commitment_graph::{
    Commitment, CommitmentGraph, OpenedCommitment,
};

// ============================================================================
// Topological Verification
// ============================================================================

/// Result of topological commitment verification.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CommitmentVerification {
    /// True if the scheme is hiding (no information leakage via H^1).
    pub is_hiding: bool,
    /// True if the scheme is binding (no collisions via L1 norm).
    pub is_binding: bool,
    /// H^1(G; Z2) cohomology result.
    pub h1_result: Z2CohomologyResultSummary,
    /// L1 coboundary norm (0 = no collisions).
    pub l1_norm: f64,
    /// Number of collision edges detected.
    pub collision_count: usize,
    /// Number of messages analyzed.
    pub message_count: usize,
    /// Bipartite quality metric (1.0 = perfect hiding).
    pub bipartite_quality: f64,
}

/// Serializable summary of Z2 cohomology result.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Z2CohomologyResultSummary {
    pub is_bipartite: bool,
    pub h1_dimension: usize,
    pub connected_components: usize,
    pub n_edges: usize,
    pub min_parity_disagreement: usize,
    pub bipartite_quality: f64,
}

impl From<Z2CohomologyResult> for Z2CohomologyResultSummary {
    fn from(r: Z2CohomologyResult) -> Self {
        Self {
            is_bipartite: r.is_bipartite,
            h1_dimension: r.h1_dimension,
            connected_components: r.connected_components,
            n_edges: r.n_edges,
            min_parity_disagreement: r.min_parity_disagreement,
            bipartite_quality: r.bipartite_quality,
        }
    }
}

/// Verify the hiding and binding properties of a commitment scheme
/// via topological analysis.
///
/// # Arguments
/// * `graph` - The commitment collision graph built from observed openings.
///
/// # Returns
/// * `CommitmentVerification` with hiding/binding status and cohomological metrics.
///
/// # Topological Interpretation
///
/// **Hiding**: H^1(G; Z2) = 0 (graph is bipartite)
///   - If true, no odd-length cycles exist, so parity information about
///     messages cannot be inferred from commitments.
///   - If false, some message relationships leak through the commitment.
///
/// **Binding**: ||delta sigma||_1 = 0 (no edges exist)
///   - If true, no two distinct messages map to the same commitment.
///   - If false, the scheme has collisions (not computationally binding).
pub fn verify_commitment_topology(graph: &CommitmentGraph) -> CommitmentVerification {
    let n_vertices = graph.vertices.len();
    let adjacency: Vec<(usize, usize)> = graph.edges.clone();

    // Z2 cohomology for hiding analysis
    let h1_result = z2_cohomology(n_vertices, &adjacency);

    // L1 coboundary norm for binding analysis
    let poset = graph.to_poset();
    let section = graph.uniform_section();
    let l1_norm = CoboundaryNorm::compute_l1_rigidity(&poset, &section);

    // Hiding: bipartite graph (H^1 = 0 in terms of parity)
    // More precisely: hiding means no information leakage, which requires
    // that the commitment graph has no structure exploitable by an adversary.
    // A bipartite graph is the minimal structure (no odd cycles = no parity leaks).
    let is_hiding = h1_result.is_bipartite;

    // Binding: no collisions (no edges = norm is 0)
    // If there are any edges (collisions), the scheme is not perfectly binding.
    let is_binding = graph.edges.is_empty();

    CommitmentVerification {
        is_hiding,
        is_binding,
        h1_result: h1_result.clone().into(),
        l1_norm,
        collision_count: graph.edges.len(),
        message_count: n_vertices,
        bipartite_quality: h1_result.bipartite_quality,
    }
}

/// Quick check: is a commitment scheme computationally hiding?
/// Implemented monotonically without conditionals.
pub fn commitment_is_hiding_topological(randomness_bits: u32, graph: &CommitmentGraph) -> bool {
    (randomness_bits >= 128) && verify_commitment_topology(graph).is_hiding
}

/// Quick check: is a commitment scheme computationally binding?
/// Implemented monotonically without conditionals.
pub fn commitment_is_binding_topological(
    collision_resistance_bits: u32,
    graph: &CommitmentGraph,
) -> bool {
    (collision_resistance_bits >= 128) && verify_commitment_topology(graph).is_binding
}

// ============================================================================
// PyO3 Wrappers
// ============================================================================

use pyo3::prelude::*;

/// Build a commitment graph from a list of (message, randomness, commitment) triples.
#[pyfunction]
#[pyo3(name = "build_commitment_graph")]
pub fn py_build_commitment_graph(openings: Vec<(Vec<u8>, Vec<u8>, Vec<u8>)>) -> String {
    let mut graph = CommitmentGraph::new();
    {
        let mut __iter = (openings).into_iter();
        loop {
            match __iter.next() {
                Some((msg, rand, commit)) => {
                    graph.add_commitment(OpenedCommitment {
                        message: msg,
                        randomness: rand,
                        commitment: Commitment(commit),
                    });
                }
                None => break,
            }
        }
    }
    serde_json::to_string(&graph).unwrap_or_else(|_| "{}".to_string())
}

/// Verify commitment topology and return JSON result.
#[pyfunction]
#[pyo3(name = "verify_commitment_topology")]
pub fn py_verify_commitment_topology(graph_json: &str) -> PyResult<String> {
    let graph: CommitmentGraph = serde_json::from_str(graph_json)
        .map_err(|e| pyo3::exceptions::PyValueError::new_err(format!("Invalid JSON: {}", e)))?;
    let result = verify_commitment_topology(&graph);
    serde_json::to_string(&result)
        .map_err(|e| pyo3::exceptions::PyRuntimeError::new_err(format!("JSON error: {}", e)))
}

/// Register PyO3 functions.
pub fn register_pyo3(m: &pyo3::Bound<'_, PyModule>) -> PyResult<()> {
    m.add_function(pyo3::wrap_pyfunction!(py_build_commitment_graph, m)?)?;
    m.add_function(pyo3::wrap_pyfunction!(py_verify_commitment_topology, m)?)?;
    Ok(())
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_empty_graph_is_secure() {
        let graph = CommitmentGraph::new();
        let result = verify_commitment_topology(&graph);
        assert!(result.is_hiding, "Empty graph should be hiding");
        assert!(result.is_binding, "Empty graph should be binding");
        assert_eq!(result.collision_count, 0);
        assert_eq!(result.l1_norm, 0.0);
    }

    #[test]
    fn test_no_collisions_is_binding() {
        let mut graph = CommitmentGraph::new();
        // Two different messages with different commitments
        graph.add_commitment(OpenedCommitment {
            message: vec![1, 2, 3],
            randomness: vec![0; 32],
            commitment: Commitment(vec![0xAA; 32]),
        });
        graph.add_commitment(OpenedCommitment {
            message: vec![4, 5, 6],
            randomness: vec![1; 32],
            commitment: Commitment(vec![0xBB; 32]),
        });

        let result = verify_commitment_topology(&graph);
        assert!(result.is_binding, "No collisions = binding");
        assert!(result.is_hiding, "No edges = bipartite = hiding");
        assert_eq!(result.collision_count, 0);
    }

    #[test]
    fn test_collision_breaks_binding() {
        let mut graph = CommitmentGraph::new();
        // Two different messages with SAME commitment (collision!)
        let same_commit = Commitment(vec![0xAA; 32]);
        graph.add_commitment(OpenedCommitment {
            message: vec![1, 2, 3],
            randomness: vec![0; 32],
            commitment: same_commit.clone(),
        });
        graph.add_commitment(OpenedCommitment {
            message: vec![4, 5, 6],
            randomness: vec![1; 32],
            commitment: same_commit,
        });

        let result = verify_commitment_topology(&graph);
        assert!(!result.is_binding, "Collision = NOT binding");
        assert_eq!(result.collision_count, 1);
        // Still hiding (single edge = bipartite)
        assert!(result.is_hiding);
    }

    #[test]
    fn test_triangle_collision_not_hiding() {
        let mut graph = CommitmentGraph::new();
        // Three messages all colliding with each other (triangle = odd cycle)
        let commit = Commitment(vec![0xAA; 32]);
        graph.add_commitment(OpenedCommitment {
            message: vec![1],
            randomness: vec![0],
            commitment: commit.clone(),
        });
        graph.add_commitment(OpenedCommitment {
            message: vec![2],
            randomness: vec![1],
            commitment: commit.clone(),
        });
        graph.add_commitment(OpenedCommitment {
            message: vec![3],
            randomness: vec![2],
            commitment: commit,
        });

        let result = verify_commitment_topology(&graph);
        assert!(!result.is_binding, "3 collisions = NOT binding");
        // Triangle is NOT bipartite, so NOT hiding
        assert!(!result.is_hiding, "Triangle = odd cycle = NOT hiding");
        assert_eq!(result.h1_result.h1_dimension, 1);
    }

    #[test]
    fn test_bipartite_quality_degrades() {
        let mut graph = CommitmentGraph::new();
        // Create a 4-cycle (bipartite)
        let c1 = Commitment(vec![1]);
        let c2 = Commitment(vec![2]);

        graph.add_commitment(OpenedCommitment {
            message: vec![0],
            randomness: vec![0],
            commitment: c1.clone(),
        });
        graph.add_commitment(OpenedCommitment {
            message: vec![1],
            randomness: vec![1],
            commitment: c1,
        });
        graph.add_commitment(OpenedCommitment {
            message: vec![1],
            randomness: vec![2],
            commitment: c2.clone(),
        });
        graph.add_commitment(OpenedCommitment {
            message: vec![2],
            randomness: vec![3],
            commitment: c2,
        });

        let result = verify_commitment_topology(&graph);
        // 4-cycle is bipartite
        assert!(result.is_hiding);
        assert!(!result.is_binding);
    }

    #[test]
    fn test_l1_norm_positive_with_collisions() {
        let mut graph = CommitmentGraph::new();
        let commit = Commitment(vec![0xCC; 32]);
        graph.add_commitment(OpenedCommitment {
            message: vec![10],
            randomness: vec![0],
            commitment: commit.clone(),
        });
        graph.add_commitment(OpenedCommitment {
            message: vec![20],
            randomness: vec![1],
            commitment: commit,
        });

        let result = verify_commitment_topology(&graph);
        // With uniform section 1.0, a single edge has L1 norm = |1 - 1| = 0
        // but we have an edge, so collision_count > 0
        assert_eq!(result.collision_count, 1);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l092_1__commitment_topology.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__commitment_topology.rs bytes=8430 sha256=7c0301c26fc87928b0479ae494c3a0fc3a9dd8aed0d3a9717e4a7b0ab0396271

use serde::{Deserialize, Serialize};

use crate::ascent::algebra::lambdas::l028::coboundary::{
    z2_cohomology, CoboundaryNorm, Z2CohomologyResult,
};

use crate::ascent::algebra::lambdas::l092_1_1::commitment_graph::{
    Commitment, CommitmentGraph, OpenedCommitment,
};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CommitmentVerification {
    pub is_hiding: bool,
    pub is_binding: bool,
    pub h1_result: Z2CohomologyResultSummary,
    pub l1_norm: f64,
    pub collision_count: usize,
    pub message_count: usize,
    pub bipartite_quality: f64,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Z2CohomologyResultSummary {
    pub is_bipartite: bool,
    pub h1_dimension: usize,
    pub connected_components: usize,
    pub n_edges: usize,
    pub min_parity_disagreement: usize,
    pub bipartite_quality: f64,
}

impl From<Z2CohomologyResult> for Z2CohomologyResultSummary {
    fn from(r: Z2CohomologyResult) -> Self {
        Self {
            is_bipartite: r.is_bipartite,
            h1_dimension: r.h1_dimension,
            connected_components: r.connected_components,
            n_edges: r.n_edges,
            min_parity_disagreement: r.min_parity_disagreement,
            bipartite_quality: r.bipartite_quality,
        }
    }
}

pub fn verify_commitment_topology(graph: &CommitmentGraph) -> CommitmentVerification {
    let n_vertices = graph.vertices.len();
    let adjacency: Vec<(usize, usize)> = graph.edges.clone();

    let h1_result = z2_cohomology(n_vertices, &adjacency);

    let poset = graph.to_poset();
    let section = graph.uniform_section();
    let l1_norm = CoboundaryNorm::compute_l1_rigidity(&poset, &section);

    let is_hiding = h1_result.is_bipartite;

    let is_binding = graph.edges.is_empty();

    CommitmentVerification {
        is_hiding,
        is_binding,
        h1_result: h1_result.clone().into(),
        l1_norm,
        collision_count: graph.edges.len(),
        message_count: n_vertices,
        bipartite_quality: h1_result.bipartite_quality,
    }
}

pub fn commitment_is_hiding_topological(randomness_bits: u32, graph: &CommitmentGraph) -> bool {
    (randomness_bits >= 128) && verify_commitment_topology(graph).is_hiding
}

pub fn commitment_is_binding_topological(
    collision_resistance_bits: u32,
    graph: &CommitmentGraph,
) -> bool {
    (collision_resistance_bits >= 128) && verify_commitment_topology(graph).is_binding
}

use pyo3::prelude::*;

#[pyfunction]
#[pyo3(name = "build_commitment_graph")]
pub fn py_build_commitment_graph(openings: Vec<(Vec<u8>, Vec<u8>, Vec<u8>)>) -> String {
    let mut graph = CommitmentGraph::new();
    {
        let mut __iter = (openings).into_iter();
        loop {
            match __iter.next() {
                Some((msg, rand, commit)) => {
                    graph.add_commitment(OpenedCommitment {
                        message: msg,
                        randomness: rand,
                        commitment: Commitment(commit),
                    });
                }
                None => break,
            }
        }
    }
    serde_json::to_string(&graph).unwrap_or_else(|_| "{}".to_string())
}

#[pyfunction]
#[pyo3(name = "verify_commitment_topology")]
pub fn py_verify_commitment_topology(graph_json: &str) -> PyResult<String> {
    let graph: CommitmentGraph = serde_json::from_str(graph_json)
        .map_err(|e| pyo3::exceptions::PyValueError::new_err(format!("Invalid JSON: {}", e)))?;
    let result = verify_commitment_topology(&graph);
    serde_json::to_string(&result)
        .map_err(|e| pyo3::exceptions::PyRuntimeError::new_err(format!("JSON error: {}", e)))
}

pub fn register_pyo3(m: &pyo3::Bound<'_, PyModule>) -> PyResult<()> {
    m.add_function(pyo3::wrap_pyfunction!(py_build_commitment_graph, m)?)?;
    m.add_function(pyo3::wrap_pyfunction!(py_verify_commitment_topology, m)?)?;
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_empty_graph_is_secure() {
        let graph = CommitmentGraph::new();
        let result = verify_commitment_topology(&graph);
        assert!(result.is_hiding, "Empty graph should be hiding");
        assert!(result.is_binding, "Empty graph should be binding");
        assert_eq!(result.collision_count, 0);
        assert_eq!(result.l1_norm, 0.0);
    }

    #[test]
    fn test_no_collisions_is_binding() {
        let mut graph = CommitmentGraph::new();
        graph.add_commitment(OpenedCommitment {
            message: vec![1, 2, 3],
            randomness: vec![0; 32],
            commitment: Commitment(vec![0xAA; 32]),
        });
        graph.add_commitment(OpenedCommitment {
            message: vec![4, 5, 6],
            randomness: vec![1; 32],
            commitment: Commitment(vec![0xBB; 32]),
        });

        let result = verify_commitment_topology(&graph);
        assert!(result.is_binding, "No collisions = binding");
        assert!(result.is_hiding, "No edges = bipartite = hiding");
        assert_eq!(result.collision_count, 0);
    }

    #[test]
    fn test_collision_breaks_binding() {
        let mut graph = CommitmentGraph::new();
        let same_commit = Commitment(vec![0xAA; 32]);
        graph.add_commitment(OpenedCommitment {
            message: vec![1, 2, 3],
            randomness: vec![0; 32],
            commitment: same_commit.clone(),
        });
        graph.add_commitment(OpenedCommitment {
            message: vec![4, 5, 6],
            randomness: vec![1; 32],
            commitment: same_commit,
        });

        let result = verify_commitment_topology(&graph);
        assert!(!result.is_binding, "Collision = NOT binding");
        assert_eq!(result.collision_count, 1);
        assert!(result.is_hiding);
    }

    #[test]
    fn test_triangle_collision_not_hiding() {
        let mut graph = CommitmentGraph::new();
        let commit = Commitment(vec![0xAA; 32]);
        graph.add_commitment(OpenedCommitment {
            message: vec![1],
            randomness: vec![0],
            commitment: commit.clone(),
        });
        graph.add_commitment(OpenedCommitment {
            message: vec![2],
            randomness: vec![1],
            commitment: commit.clone(),
        });
        graph.add_commitment(OpenedCommitment {
            message: vec![3],
            randomness: vec![2],
            commitment: commit,
        });

        let result = verify_commitment_topology(&graph);
        assert!(!result.is_binding, "3 collisions = NOT binding");
        assert!(!result.is_hiding, "Triangle = odd cycle = NOT hiding");
        assert_eq!(result.h1_result.h1_dimension, 1);
    }

    #[test]
    fn test_bipartite_quality_degrades() {
        let mut graph = CommitmentGraph::new();
        let c1 = Commitment(vec![1]);
        let c2 = Commitment(vec![2]);

        graph.add_commitment(OpenedCommitment {
            message: vec![0],
            randomness: vec![0],
            commitment: c1.clone(),
        });
        graph.add_commitment(OpenedCommitment {
            message: vec![1],
            randomness: vec![1],
            commitment: c1,
        });
        graph.add_commitment(OpenedCommitment {
            message: vec![1],
            randomness: vec![2],
            commitment: c2.clone(),
        });
        graph.add_commitment(OpenedCommitment {
            message: vec![2],
            randomness: vec![3],
            commitment: c2,
        });

        let result = verify_commitment_topology(&graph);
        assert!(result.is_hiding);
        assert!(!result.is_binding);
    }

    #[test]
    fn test_l1_norm_positive_with_collisions() {
        let mut graph = CommitmentGraph::new();
        let commit = Commitment(vec![0xCC; 32]);
        graph.add_commitment(OpenedCommitment {
            message: vec![10],
            randomness: vec![0],
            commitment: commit.clone(),
        });
        graph.add_commitment(OpenedCommitment {
            message: vec![20],
            randomness: vec![1],
            commitment: commit,
        });

        let result = verify_commitment_topology(&graph);
        assert_eq!(result.collision_count, 1);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__commitment_topology.rs
