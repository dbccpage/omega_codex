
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
