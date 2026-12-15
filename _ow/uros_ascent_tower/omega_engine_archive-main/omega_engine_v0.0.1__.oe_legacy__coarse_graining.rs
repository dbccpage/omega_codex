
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
