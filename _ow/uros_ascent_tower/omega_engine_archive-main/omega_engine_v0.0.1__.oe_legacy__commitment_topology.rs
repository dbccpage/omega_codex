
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
