// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l028__rg_fixed_point__coarse_graining.rs bytes=12183 sha256=969a4c782df16a6dfb0dc7ce79af95963ae5b09110298e66123fb08fb83e07a5
//! Coarse-Graining Operators for RG Fixed-Point Search
//!
//! This module implements coarse-graining operators that reduce the
//! resolution of a poset while preserving essential topological features.
//!
//! Two strategies are provided:
//! - Greedy maximal matching (`coarse_grain`)
//! - Spectral coarse-graining via Fiedler vector (`spectral_coarse_grain`)

use std::collections::{HashMap, HashSet};

use super::super::coboundary::{FinitePoset, Section};

/// Result of a coarse-graining step.
#[derive(Debug, Clone)]
pub struct CoarseGrainResult {
    pub coarse_poset: FinitePoset,
    pub coarse_section: Section,
    /// Map from coarse node name -> set of fine node names it absorbed.
    pub partition: HashMap<String, Vec<String>>,
}

/// Coarse-grain a poset by merging pairs of adjacent nodes.
///
/// Strategy: greedy maximal matching on the edge set.
/// Each matched pair merges into a single node. Unmatched nodes survive.
/// The coarse section value is the l1-consistent aggregation: the **median**
/// of the merged nodes' values (not mean -- mean is l2 optimal).
pub fn coarse_grain(poset: &FinitePoset, section: &Section) -> CoarseGrainResult {
    // Build adjacency
    let mut adj: HashMap<&str, Vec<&str>> = poset
        .nodes
        .iter()
        .map(|node| (node.as_str(), Vec::new()))
        .collect();
    poset.covering_edges.iter().for_each(|(a, b)| {
        adj.entry(a.as_str()).or_default().push(b.as_str());
        adj.entry(b.as_str()).or_default().push(a.as_str());
    });

    // Greedy maximal matching
    let (matched, pairs) = poset.covering_edges.iter().fold(
        (HashSet::new(), Vec::new()),
        |(mut matched, mut pairs), (a, b)| {
            if !matched.contains(a.as_str()) && !matched.contains(b.as_str()) {
                pairs.push((a.as_str(), b.as_str()));
                matched.insert(a.as_str());
                matched.insert(b.as_str());
            }
            (matched, pairs)
        },
    );

    // Build partition: merged pairs + singletons
    let (partition, node_to_coarse): (HashMap<String, Vec<String>>, HashMap<&str, String>) = {
        let (mut partition, mut node_to_coarse) = pairs.iter().enumerate().fold(
            (HashMap::new(), HashMap::new()),
            |(mut partition, mut node_to_coarse), (i, (a, b))| {
                let coarse_name = format!("c{}", i);
                partition.insert(coarse_name.clone(), vec![a.to_string(), b.to_string()]);
                node_to_coarse.insert(*a, coarse_name.clone());
                node_to_coarse.insert(*b, coarse_name);
                (partition, node_to_coarse)
            },
        );

        poset
            .nodes
            .iter()
            .filter(|node| !matched.contains(node.as_str()))
            .enumerate()
            .for_each(|(i, node)| {
                let coarse_name = format!("c{}", pairs.len() + i);
                partition.insert(coarse_name.clone(), vec![node.clone()]);
                node_to_coarse.insert(node.as_str(), coarse_name);
            });

        (partition, node_to_coarse)
    };

    // Build coarse nodes
    let mut coarse_nodes: Vec<String> = partition.keys().cloned().collect();
    coarse_nodes.sort();

    // Build coarse section: median of constituent fine values
    let coarse_values: HashMap<String, f64> = partition
        .iter()
        .map(|(cname, fine_nodes)| {
            let mut vals: Vec<f64> = fine_nodes
                .iter()
                .map(|n| section.values.get(n).copied().unwrap_or(0.0))
                .collect();
            vals.sort_by(|a, b| a.partial_cmp(b).unwrap());
            let median = if vals.len() % 2 == 1 {
                vals[vals.len() / 2]
            } else if vals.is_empty() {
                0.0
            } else {
                let mid = vals.len() / 2;
                (vals[mid - 1] + vals[mid]) / 2.0
            };
            (cname.clone(), median)
        })
        .collect();

    // Build coarse edges: connect coarse nodes if any of their
    // fine constituents were connected.
    let coarse_edge_set: HashSet<(String, String)> = poset
        .covering_edges
        .iter()
        .filter_map(|(a, b)| {
            let ca = node_to_coarse.get(a.as_str()).unwrap();
            let cb = node_to_coarse.get(b.as_str()).unwrap();
            if ca != cb {
                // Canonical order to avoid duplicates
                let (lo, hi) = if ca < cb {
                    (ca.clone(), cb.clone())
                } else {
                    (cb.clone(), ca.clone())
                };
                Some((lo, hi))
            } else {
                None
            }
        })
        .collect();
    let mut coarse_edges: Vec<(String, String)> = coarse_edge_set.into_iter().collect();
    coarse_edges.sort(); // deterministic ordering for reproducible RG tests

    CoarseGrainResult {
        coarse_poset: FinitePoset {
            nodes: coarse_nodes,
            covering_edges: coarse_edges,
        },
        coarse_section: Section {
            values: coarse_values,
        },
        partition,
    }
}

/// Coarse-grain a poset spectrally.
///
/// Builds the graph Laplacian, computes the eigenvectors, extracts the Fiedler vector
/// (eigenvector for first non-zero eigenvalue), and merges edges that have the minimum
/// spectral distance |fiedler[u] - fiedler[v]|. This fulfills canonical RG coarse-graining
/// for topologies with H1 != 0 rather than naive greedy maximal matching.
pub fn spectral_coarse_grain(poset: &FinitePoset, section: &Section) -> CoarseGrainResult {
    let n = poset.nodes.len();
    if n == 0 {
        return coarse_grain(poset, section);
    }

    // 1. Build Laplacian matrix: L = D^T D where D is the coboundary operator
    let d = poset.covering_edges.iter().enumerate().fold(
        nalgebra::DMatrix::<f64>::zeros(poset.covering_edges.len(), n),
        |mut d, (row, (a, b))| {
            let i = poset.nodes.iter().position(|x| x == a).unwrap();
            let j = poset.nodes.iter().position(|x| x == b).unwrap();
            d[(row, i)] = -1.0;
            d[(row, j)] = 1.0;
            d
        },
    );

    let laplacian = d.transpose() * d;

    // 2. Eigen-decomposition to find the Fiedler vector
    let sym_eigen = nalgebra::SymmetricEigen::new(laplacian);
    let mut evals_evecs: Vec<_> = (0..n)
        .map(|i| {
            (
                sym_eigen.eigenvalues[i],
                sym_eigen.eigenvectors.column(i).into_owned(),
            )
        })
        .collect();

    // Sort by eigenvalue ascending
    evals_evecs.sort_by(|a, b| a.0.partial_cmp(&b.0).unwrap());

    // The Fiedler vector is the eigenvector for the first eigenvalue clearly > 0
    let fiedler_idx = evals_evecs
        .iter()
        .position(|(val, _)| *val > 1e-10)
        .unwrap_or(evals_evecs.len() - 1);
    let fiedler = &evals_evecs[fiedler_idx].1;

    // 3. Compute spectral distances over all covering edges
    let mut edges_with_dist: Vec<_> = poset
        .covering_edges
        .iter()
        .map(|(a, b)| {
            let i = poset.nodes.iter().position(|x| x == a).unwrap();
            let j = poset.nodes.iter().position(|x| x == b).unwrap();
            let dist = (fiedler[i] - fiedler[j]).abs();
            (dist, a.as_str(), b.as_str())
        })
        .collect();

    // Sort edges ascending by spectral distance
    edges_with_dist.sort_by(|a, b| a.0.partial_cmp(&b.0).unwrap());

    // 4. Spectral matching: greedily match edges in order of minimum spectral distance
    let (matched, pairs) = edges_with_dist.into_iter().fold(
        (HashSet::new(), Vec::new()),
        |(mut matched, mut pairs), (_, a, b)| {
            if !matched.contains(a) && !matched.contains(b) {
                pairs.push((a, b));
                matched.insert(a);
                matched.insert(b);
            }
            (matched, pairs)
        },
    );

    // Build partition: merged pairs + singletons
    let (partition, node_to_coarse): (HashMap<String, Vec<String>>, HashMap<&str, String>) = {
        let (mut partition, mut node_to_coarse) = pairs.iter().enumerate().fold(
            (HashMap::new(), HashMap::new()),
            |(mut partition, mut node_to_coarse), (i, (a, b))| {
                let coarse_name = format!("c{}", i);
                partition.insert(coarse_name.clone(), vec![a.to_string(), b.to_string()]);
                node_to_coarse.insert(*a, coarse_name.clone());
                node_to_coarse.insert(*b, coarse_name);
                (partition, node_to_coarse)
            },
        );

        poset
            .nodes
            .iter()
            .filter(|node| !matched.contains(node.as_str()))
            .enumerate()
            .for_each(|(i, node)| {
                let coarse_name = format!("c{}", pairs.len() + i);
                partition.insert(coarse_name.clone(), vec![node.clone()]);
                node_to_coarse.insert(node.as_str(), coarse_name);
            });

        (partition, node_to_coarse)
    };

    // Build coarse nodes
    let mut coarse_nodes: Vec<String> = partition.keys().cloned().collect();
    coarse_nodes.sort();

    // Build coarse section: median of constituent fine values
    let coarse_values: HashMap<String, f64> = partition
        .iter()
        .map(|(cname, fine_nodes)| {
            let mut vals: Vec<f64> = fine_nodes
                .iter()
                .map(|n| section.values.get(n).copied().unwrap_or(0.0))
                .collect();
            vals.sort_by(|a, b| a.partial_cmp(b).unwrap());
            let median = if vals.len() % 2 == 1 {
                vals[vals.len() / 2]
            } else if vals.is_empty() {
                0.0
            } else {
                let mid = vals.len() / 2;
                (vals[mid - 1] + vals[mid]) / 2.0
            };
            (cname.clone(), median)
        })
        .collect();

    // Build coarse edges
    let coarse_edge_set: HashSet<(String, String)> = poset
        .covering_edges
        .iter()
        .filter_map(|(a, b)| {
            let ca = node_to_coarse.get(a.as_str()).unwrap();
            let cb = node_to_coarse.get(b.as_str()).unwrap();
            if ca != cb {
                let (lo, hi) = if ca < cb {
                    (ca.clone(), cb.clone())
                } else {
                    (cb.clone(), ca.clone())
                };
                Some((lo, hi))
            } else {
                None
            }
        })
        .collect();
    let mut coarse_edges: Vec<(String, String)> = coarse_edge_set.into_iter().collect();
    coarse_edges.sort(); // deterministic ordering for reproducible RG tests

    CoarseGrainResult {
        coarse_poset: FinitePoset {
            nodes: coarse_nodes,
            covering_edges: coarse_edges,
        },
        coarse_section: Section {
            values: coarse_values,
        },
        partition,
    }
}

/// Lift a coarse section back to the fine graph for comparison.
/// Each fine node gets the value of its coarse parent.
#[allow(dead_code)]
pub fn lift_section(
    fine_poset: &FinitePoset,
    coarse_section: &Section,
    partition: &HashMap<String, Vec<String>>,
) -> Section {
    let fine_to_coarse: HashMap<String, String> = partition
        .iter()
        .flat_map(|(cname, fine_nodes)| {
            fine_nodes
                .iter()
                .map(move |fnode| (fnode.clone(), cname.clone()))
        })
        .collect();

    let values: HashMap<String, f64> = fine_poset
        .nodes
        .iter()
        .map(|node| {
            let cname = fine_to_coarse.get(node).unwrap();
            let val = coarse_section.values.get(cname).copied().unwrap_or(0.0);
            (node.clone(), val)
        })
        .collect();
    Section { values }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l028__rg_fixed_point__coarse_graining.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__coarse_graining.rs bytes=9853 sha256=f12f74ed5cb105b220a715cc2a4fe2f076cdf092393822fee55e2d4309048041

use std::collections::{HashMap, HashSet};

use super::super::coboundary::{FinitePoset, Section};

#[derive(Debug, Clone)]
pub struct CoarseGrainResult {
    pub coarse_poset: FinitePoset,
    pub coarse_section: Section,
    pub partition: HashMap<String, Vec<String>>,
}

pub fn coarse_grain(poset: &FinitePoset, section: &Section) -> CoarseGrainResult {
    let mut adj: HashMap<&str, Vec<&str>> = poset
        .nodes
        .iter()
        .map(|node| (node.as_str(), Vec::new()))
        .collect();
    poset.covering_edges.iter().for_each(|(a, b)| {
        adj.entry(a.as_str()).or_default().push(b.as_str());
        adj.entry(b.as_str()).or_default().push(a.as_str());
    });

    let (matched, pairs) = poset.covering_edges.iter().fold(
        (HashSet::new(), Vec::new()),
        |(mut matched, mut pairs), (a, b)| {
            if !matched.contains(a.as_str()) && !matched.contains(b.as_str()) {
                pairs.push((a.as_str(), b.as_str()));
                matched.insert(a.as_str());
                matched.insert(b.as_str());
            }
            (matched, pairs)
        },
    );

    let (partition, node_to_coarse): (HashMap<String, Vec<String>>, HashMap<&str, String>) = {
        let (mut partition, mut node_to_coarse) = pairs.iter().enumerate().fold(
            (HashMap::new(), HashMap::new()),
            |(mut partition, mut node_to_coarse), (i, (a, b))| {
                let coarse_name = format!("c{}", i);
                partition.insert(coarse_name.clone(), vec![a.to_string(), b.to_string()]);
                node_to_coarse.insert(*a, coarse_name.clone());
                node_to_coarse.insert(*b, coarse_name);
                (partition, node_to_coarse)
            },
        );

        poset
            .nodes
            .iter()
            .filter(|node| !matched.contains(node.as_str()))
            .enumerate()
            .for_each(|(i, node)| {
                let coarse_name = format!("c{}", pairs.len() + i);
                partition.insert(coarse_name.clone(), vec![node.clone()]);
                node_to_coarse.insert(node.as_str(), coarse_name);
            });

        (partition, node_to_coarse)
    };

    let mut coarse_nodes: Vec<String> = partition.keys().cloned().collect();
    coarse_nodes.sort();

    let coarse_values: HashMap<String, f64> = partition
        .iter()
        .map(|(cname, fine_nodes)| {
            let mut vals: Vec<f64> = fine_nodes
                .iter()
                .map(|n| section.values.get(n).copied().unwrap_or(0.0))
                .collect();
            vals.sort_by(|a, b| a.partial_cmp(b).unwrap());
            let median = if vals.len() % 2 == 1 {
                vals[vals.len() / 2]
            } else if vals.is_empty() {
                0.0
            } else {
                let mid = vals.len() / 2;
                (vals[mid - 1] + vals[mid]) / 2.0
            };
            (cname.clone(), median)
        })
        .collect();

    let coarse_edge_set: HashSet<(String, String)> = poset
        .covering_edges
        .iter()
        .filter_map(|(a, b)| {
            let ca = node_to_coarse.get(a.as_str()).unwrap();
            let cb = node_to_coarse.get(b.as_str()).unwrap();
            if ca != cb {
                let (lo, hi) = if ca < cb {
                    (ca.clone(), cb.clone())
                } else {
                    (cb.clone(), ca.clone())
                };
                Some((lo, hi))
            } else {
                None
            }
        })
        .collect();
    let mut coarse_edges: Vec<(String, String)> = coarse_edge_set.into_iter().collect();
    coarse_edges.sort(); // deterministic ordering for reproducible RG tests

    CoarseGrainResult {
        coarse_poset: FinitePoset {
            nodes: coarse_nodes,
            covering_edges: coarse_edges,
        },
        coarse_section: Section {
            values: coarse_values,
        },
        partition,
    }
}

pub fn spectral_coarse_grain(poset: &FinitePoset, section: &Section) -> CoarseGrainResult {
    let n = poset.nodes.len();
    if n == 0 {
        return coarse_grain(poset, section);
    }

    let d = poset.covering_edges.iter().enumerate().fold(
        nalgebra::DMatrix::<f64>::zeros(poset.covering_edges.len(), n),
        |mut d, (row, (a, b))| {
            let i = poset.nodes.iter().position(|x| x == a).unwrap();
            let j = poset.nodes.iter().position(|x| x == b).unwrap();
            d[(row, i)] = -1.0;
            d[(row, j)] = 1.0;
            d
        },
    );

    let laplacian = d.transpose() * d;

    let sym_eigen = nalgebra::SymmetricEigen::new(laplacian);
    let mut evals_evecs: Vec<_> = (0..n)
        .map(|i| {
            (
                sym_eigen.eigenvalues[i],
                sym_eigen.eigenvectors.column(i).into_owned(),
            )
        })
        .collect();

    evals_evecs.sort_by(|a, b| a.0.partial_cmp(&b.0).unwrap());

    let fiedler_idx = evals_evecs
        .iter()
        .position(|(val, _)| *val > 1e-10)
        .unwrap_or(evals_evecs.len() - 1);
    let fiedler = &evals_evecs[fiedler_idx].1;

    let mut edges_with_dist: Vec<_> = poset
        .covering_edges
        .iter()
        .map(|(a, b)| {
            let i = poset.nodes.iter().position(|x| x == a).unwrap();
            let j = poset.nodes.iter().position(|x| x == b).unwrap();
            let dist = (fiedler[i] - fiedler[j]).abs();
            (dist, a.as_str(), b.as_str())
        })
        .collect();

    edges_with_dist.sort_by(|a, b| a.0.partial_cmp(&b.0).unwrap());

    let (matched, pairs) = edges_with_dist.into_iter().fold(
        (HashSet::new(), Vec::new()),
        |(mut matched, mut pairs), (_, a, b)| {
            if !matched.contains(a) && !matched.contains(b) {
                pairs.push((a, b));
                matched.insert(a);
                matched.insert(b);
            }
            (matched, pairs)
        },
    );

    let (partition, node_to_coarse): (HashMap<String, Vec<String>>, HashMap<&str, String>) = {
        let (mut partition, mut node_to_coarse) = pairs.iter().enumerate().fold(
            (HashMap::new(), HashMap::new()),
            |(mut partition, mut node_to_coarse), (i, (a, b))| {
                let coarse_name = format!("c{}", i);
                partition.insert(coarse_name.clone(), vec![a.to_string(), b.to_string()]);
                node_to_coarse.insert(*a, coarse_name.clone());
                node_to_coarse.insert(*b, coarse_name);
                (partition, node_to_coarse)
            },
        );

        poset
            .nodes
            .iter()
            .filter(|node| !matched.contains(node.as_str()))
            .enumerate()
            .for_each(|(i, node)| {
                let coarse_name = format!("c{}", pairs.len() + i);
                partition.insert(coarse_name.clone(), vec![node.clone()]);
                node_to_coarse.insert(node.as_str(), coarse_name);
            });

        (partition, node_to_coarse)
    };

    let mut coarse_nodes: Vec<String> = partition.keys().cloned().collect();
    coarse_nodes.sort();

    let coarse_values: HashMap<String, f64> = partition
        .iter()
        .map(|(cname, fine_nodes)| {
            let mut vals: Vec<f64> = fine_nodes
                .iter()
                .map(|n| section.values.get(n).copied().unwrap_or(0.0))
                .collect();
            vals.sort_by(|a, b| a.partial_cmp(b).unwrap());
            let median = if vals.len() % 2 == 1 {
                vals[vals.len() / 2]
            } else if vals.is_empty() {
                0.0
            } else {
                let mid = vals.len() / 2;
                (vals[mid - 1] + vals[mid]) / 2.0
            };
            (cname.clone(), median)
        })
        .collect();

    let coarse_edge_set: HashSet<(String, String)> = poset
        .covering_edges
        .iter()
        .filter_map(|(a, b)| {
            let ca = node_to_coarse.get(a.as_str()).unwrap();
            let cb = node_to_coarse.get(b.as_str()).unwrap();
            if ca != cb {
                let (lo, hi) = if ca < cb {
                    (ca.clone(), cb.clone())
                } else {
                    (cb.clone(), ca.clone())
                };
                Some((lo, hi))
            } else {
                None
            }
        })
        .collect();
    let mut coarse_edges: Vec<(String, String)> = coarse_edge_set.into_iter().collect();
    coarse_edges.sort(); // deterministic ordering for reproducible RG tests

    CoarseGrainResult {
        coarse_poset: FinitePoset {
            nodes: coarse_nodes,
            covering_edges: coarse_edges,
        },
        coarse_section: Section {
            values: coarse_values,
        },
        partition,
    }
}

#[allow(dead_code)]
pub fn lift_section(
    fine_poset: &FinitePoset,
    coarse_section: &Section,
    partition: &HashMap<String, Vec<String>>,
) -> Section {
    let fine_to_coarse: HashMap<String, String> = partition
        .iter()
        .flat_map(|(cname, fine_nodes)| {
            fine_nodes
                .iter()
                .map(move |fnode| (fnode.clone(), cname.clone()))
        })
        .collect();

    let values: HashMap<String, f64> = fine_poset
        .nodes
        .iter()
        .map(|node| {
            let cname = fine_to_coarse.get(node).unwrap();
            let val = coarse_section.values.get(cname).copied().unwrap_or(0.0);
            (node.clone(), val)
        })
        .collect();
    Section { values }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__coarse_graining.rs
