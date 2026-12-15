
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct FaultNetwork {
    pub vertices: Vec<usize>,
    pub edges: Vec<(usize, usize)>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct TopologicalInvariants {
    pub beta_0: usize,
    pub beta_1: usize,
    pub euler_char: i64,
    pub degree_sequence: Vec<usize>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum HomeomorphismVerdict {
    Equivalent(TopologicalInvariants),
    NonEquivalent {
        invariants_1: TopologicalInvariants,
        invariants_2: TopologicalInvariants,
        mismatch: InvariantMismatch,
    },
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum InvariantMismatch {
    BettiZero,
    BettiOne,
    EulerCharacteristic,
    DegreeSequence,
}

fn degree_map(network: &FaultNetwork) -> BTreeMap<usize, usize> {
    let base: BTreeMap<usize, usize> = network.vertices.iter().map(|&v| (v, 0usize)).collect();

    network.edges.iter().fold(base, |mut acc, &(u, v)| {
        *acc.entry(u).or_insert(0) += 1;
        *acc.entry(v).or_insert(0) += 1;
        acc
    })
}

fn beta_0(network: &FaultNetwork) -> usize {
    match network.vertices.iter().max() {
        None => 0,
        Some(&max_v) => {
            let n = max_v + 1;
            let mut parent: Vec<usize> = (0..n).collect();

            let find = |parent: &mut Vec<usize>, mut x: usize| -> usize {
                let mut root = x;
                #[allow(unused_assignments)]
                {
                    let mut current = x;
                    root = x;
                    while parent[root] != root {
                        root = parent[root];
                    }
                    current = x;
                    while current != root {
                        let next = parent[current];
                        parent[current] = root;
                        current = next;
                    }
                    let _ = current;
                }
                root
            };

            network.edges.iter().for_each(|&(u, v)| {
                let ru = find(&mut parent, u);
                let rv = find(&mut parent, v);
                match ru != rv {
                    true => {
                        parent[ru] = rv;
                    }
                    false => {}
                }
            });

            network
                .vertices
                .iter()
                .map(|&v| find(&mut parent, v))
                .collect::<std::collections::BTreeSet<_>>()
                .len()
        }
    }
}

pub fn invariants(network: &FaultNetwork) -> TopologicalInvariants {
    let v_count = network.vertices.len();
    let e_count = network.edges.len();
    let b0 = beta_0(network);
    let euler = v_count as i64 - e_count as i64;
    let b1 = (e_count as i64 - v_count as i64 + b0 as i64).max(0) as usize;

    let degrees = degree_map(network);
    let mut degree_seq: Vec<usize> = degrees.values().copied().collect();
    degree_seq.sort_unstable();

    TopologicalInvariants {
        beta_0: b0,
        beta_1: b1,
        euler_char: euler,
        degree_sequence: degree_seq,
    }
}

pub fn homeomorphism_check(f1: &FaultNetwork, f2: &FaultNetwork) -> HomeomorphismVerdict {
    let inv1 = invariants(f1);
    let inv2 = invariants(f2);

    let mismatch = [
        (inv1.beta_0 != inv2.beta_0, InvariantMismatch::BettiZero),
        (inv1.beta_1 != inv2.beta_1, InvariantMismatch::BettiOne),
        (
            inv1.euler_char != inv2.euler_char,
            InvariantMismatch::EulerCharacteristic,
        ),
        (
            inv1.degree_sequence != inv2.degree_sequence,
            InvariantMismatch::DegreeSequence,
        ),
    ]
    .iter()
    .find_map(|(failed, kind)| match failed {
        true => Some(kind.clone()),
        false => None,
    });

    match mismatch {
        Some(m) => HomeomorphismVerdict::NonEquivalent {
            invariants_1: inv1,
            invariants_2: inv2,
            mismatch: m,
        },
        None => HomeomorphismVerdict::Equivalent(inv1),
    }
}

pub fn reduce_subdivisions(network: &FaultNetwork) -> FaultNetwork {
    let degrees = degree_map(network);

    let keep: std::collections::BTreeSet<usize> = degrees
        .iter()
        .filter_map(|(&v, &d)| match d != 2 {
            true => Some(v),
            false => None,
        })
        .collect();

    let adj: BTreeMap<usize, Vec<usize>> =
        network
            .edges
            .iter()
            .fold(BTreeMap::new(), |mut acc, &(u, v)| {
                acc.entry(u).or_insert_with(Vec::new).push(v);
                acc.entry(v).or_insert_with(Vec::new).push(u);
                acc
            });

    let mut new_edges: Vec<(usize, usize)> = Vec::new();
    let mut visited_pairs: std::collections::BTreeSet<(usize, usize)> =
        std::collections::BTreeSet::new();

    let empty_vec: Vec<usize> = Vec::new();
    keep.iter().for_each(|&start| {
        adj.get(&start)
            .unwrap_or(&empty_vec)
            .iter()
            .for_each(|&next| {
                let mut current = next;
                let mut prev = start;
                #[allow(unused_assignments)]
                {
                    let mut found = false;
                    while !keep.contains(&current) {
                        let neighbors = adj.get(&current).unwrap_or(&empty_vec);
                        match neighbors.iter().find(|&&n| n != prev) {
                            Some(&n) => {
                                prev = current;
                                current = n;
                            }
                            None => {
                                found = true;
                                break;
                            }
                        }
                    }
                    let _ = found;
                }
                match keep.contains(&current) {
                    true => {
                        let edge = match start <= current {
                            true => (start, current),
                            false => (current, start),
                        };
                        match visited_pairs.contains(&edge) {
                            true => {}
                            false => {
                                visited_pairs.insert(edge);
                                new_edges.push(edge);
                            }
                        }
                    }
                    false => {}
                }
            });
    });

    let new_vertices: Vec<usize> = keep.into_iter().collect();

    FaultNetwork {
        vertices: new_vertices,
        edges: new_edges,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_identical_triangles_homeomorphic() {
        let f1 = FaultNetwork {
            vertices: vec![0, 1, 2],
            edges: vec![(0, 1), (1, 2), (0, 2)],
        };
        let f2 = FaultNetwork {
            vertices: vec![3, 4, 5],
            edges: vec![(3, 4), (4, 5), (3, 5)],
        };
        match homeomorphism_check(&f1, &f2) {
            HomeomorphismVerdict::Equivalent(_) => {}
            other => panic!("Expected Equivalent, got {:?}", other),
        }
    }

    #[test]
    fn test_triangle_vs_path_non_homeomorphic() {
        let triangle = FaultNetwork {
            vertices: vec![0, 1, 2],
            edges: vec![(0, 1), (1, 2), (0, 2)],
        };
        let path = FaultNetwork {
            vertices: vec![0, 1, 2],
            edges: vec![(0, 1), (1, 2)],
        };
        match homeomorphism_check(&triangle, &path) {
            HomeomorphismVerdict::NonEquivalent { mismatch, .. } => {
                assert_eq!(mismatch, InvariantMismatch::BettiOne);
            }
            other => panic!("Expected NonEquivalent, got {:?}", other),
        }
    }

    #[test]
    fn test_euler_characteristic() {
        let network = FaultNetwork {
            vertices: vec![0, 1, 2, 3],
            edges: vec![(0, 1), (1, 2), (2, 3)],
        };
        let inv = invariants(&network);
        assert_eq!(inv.euler_char, 1); // 4 - 3 = 1 (tree)
        assert_eq!(inv.beta_0, 1);
        assert_eq!(inv.beta_1, 0);
    }

    #[test]
    fn test_degree_sequence() {
        let star = FaultNetwork {
            vertices: vec![0, 1, 2, 3],
            edges: vec![(0, 1), (0, 2), (0, 3)],
        };
        let inv = invariants(&star);
        assert_eq!(inv.degree_sequence, vec![1, 1, 1, 3]);
    }

    #[test]
    fn test_reduce_subdivisions() {
        let subdivided = FaultNetwork {
            vertices: vec![0, 1, 2],
            edges: vec![(0, 1), (1, 2)],
        };
        let reduced = reduce_subdivisions(&subdivided);
        assert_eq!(reduced.vertices.len(), 2);
        assert_eq!(reduced.edges.len(), 1);
    }

    #[test]
    fn test_empty_network() {
        let empty = FaultNetwork {
            vertices: vec![],
            edges: vec![],
        };
        let inv = invariants(&empty);
        assert_eq!(inv.beta_0, 0);
        assert_eq!(inv.beta_1, 0);
        assert_eq!(inv.euler_char, 0);
    }
}
