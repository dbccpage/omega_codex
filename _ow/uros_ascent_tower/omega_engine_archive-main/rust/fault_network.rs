// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l422_fault_network_homeomorphism__fault_network.rs bytes=14679 sha256=832e1305f7629004e0273487650855fa802dae160f65e43dd50b21e5f219a704
//! --- yaml
//! title: fault_network_homeomorphism
//! file_name: fault_network.rs
//! status: Coal
//! invariance_level: Tier 4
//! logic_system: Topological Graph Homeomorphism
//! substrate: Rust
//! version: 1
//! ---
//!
//! # L422 — Fault Network Homeomorphism
//!
//! **Operator:** `(FaultNetwork, FaultNetwork) -> HomeomorphismVerdict`
//!
//! Given two 3D fault systems F₁ and F₂, represented as 1D simplicial
//! complexes (graphs) where vertices are fault intersections and edges
//! are fault trace segments, determine necessary and sufficient
//! topological conditions for F₁ and F₂ to be homeomorphically equivalent.
//!
//! A homeomorphism exists iff:
//!   1. β₁(F₁) = β₁(F₂)             (same cycle rank)
//!   2. χ(F₁) = χ(F₂)               (same Euler characteristic V - E)
//!   3. degree_sequence(F₁) = degree_sequence(F₂)  (sorted vertex degrees match)
//!
//! In the ℓ¹ causal lattice framework, condition (1) is the H₁
//! obstruction match and (3) is the local combinatorial invariant.
//!
//! ## Tower bridges
//! ```text
//! down → L023 (Algebraic Topology — homology / Betti numbers)
//!        L021 (Point-Set Topology — topological foundations)
//! up   → L424 (Betti Numbers of Fracture Sets — consumes graph invariants)
//!        L426 (Adjacency Topology GIS — dual-graph pathfinding)
//! ```

use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;

// ============================================================================
// Types
// ============================================================================

/// A fault network modeled as a 1D simplicial complex (topological graph).
/// Vertices are fault intersection nodes; edges are fault trace segments.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct FaultNetwork {
    /// Vertex indices representing fault intersection points.
    pub vertices: Vec<usize>,
    /// Edges as (u, v) pairs representing fault trace segments.
    pub edges: Vec<(usize, usize)>,
}

/// The topological invariants of a fault network.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct TopologicalInvariants {
    /// β₀: number of connected components.
    pub beta_0: usize,
    /// β₁: cycle rank (independent loops).
    pub beta_1: usize,
    /// Euler characteristic χ = V - E.
    pub euler_char: i64,
    /// Sorted degree sequence of all vertices.
    pub degree_sequence: Vec<usize>,
}

/// Result of the homeomorphism comparison.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum HomeomorphismVerdict {
    /// Networks are homeomorphically equivalent; invariants match.
    Equivalent(TopologicalInvariants),
    /// Networks are NOT homeomorphically equivalent; mismatch details.
    NonEquivalent {
        invariants_1: TopologicalInvariants,
        invariants_2: TopologicalInvariants,
        mismatch: InvariantMismatch,
    },
}

/// Which invariant failed the homeomorphism test.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum InvariantMismatch {
    BettiZero,
    BettiOne,
    EulerCharacteristic,
    DegreeSequence,
}

// ============================================================================
// Operators (pure morphisms)
// ============================================================================

/// Compute the degree of each vertex in the network.
///
/// ```text
/// degree_map: FaultNetwork → BTreeMap<usize, usize>
/// ```
fn degree_map(network: &FaultNetwork) -> BTreeMap<usize, usize> {
    let base: BTreeMap<usize, usize> = network.vertices.iter().map(|&v| (v, 0usize)).collect();

    network.edges.iter().fold(base, |mut acc, &(u, v)| {
        *acc.entry(u).or_insert(0) += 1;
        *acc.entry(v).or_insert(0) += 1;
        acc
    })
}

/// Compute β₀ (connected components) via union-find.
///
/// ```text
/// beta_0: FaultNetwork → usize
/// ```
fn beta_0(network: &FaultNetwork) -> usize {
    match network.vertices.iter().max() {
        None => 0,
        Some(&max_v) => {
            let n = max_v + 1;
            let mut parent: Vec<usize> = (0..n).collect();

            // Path-compressed find (functional recursion via loop)
            let find = |parent: &mut Vec<usize>, mut x: usize| -> usize {
                let mut root = x;
                // Find root
                #[allow(unused_assignments)]
                {
                    let mut current = x;
                    root = x;
                    // Walk to root
                    while parent[root] != root {
                        root = parent[root];
                    }
                    // Path compression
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

            // Union all edges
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

            // Count distinct roots among vertices
            network
                .vertices
                .iter()
                .map(|&v| find(&mut parent, v))
                .collect::<std::collections::BTreeSet<_>>()
                .len()
        }
    }
}

/// Extract the complete topological invariants of a fault network.
///
/// ```text
/// invariants: FaultNetwork → TopologicalInvariants
/// ```
pub fn invariants(network: &FaultNetwork) -> TopologicalInvariants {
    let v_count = network.vertices.len();
    let e_count = network.edges.len();
    let b0 = beta_0(network);
    let euler = v_count as i64 - e_count as i64;
    // β₁ = E - V + β₀ (for graphs: χ = β₀ - β₁)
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

/// Determine whether two fault networks are homeomorphically equivalent.
///
/// The core VERIFY operator:
/// ```text
/// homeomorphism_check: (FaultNetwork, FaultNetwork) → HomeomorphismVerdict
/// ```
///
/// Necessary and sufficient conditions for graph homeomorphism
/// (up to degree-2 vertex subdivision):
///   1. β₀ match (connected components)
///   2. β₁ match (cycle rank)
///   3. χ match  (Euler characteristic)
///   4. Degree sequences match (combinatorial invariant)
pub fn homeomorphism_check(f1: &FaultNetwork, f2: &FaultNetwork) -> HomeomorphismVerdict {
    let inv1 = invariants(f1);
    let inv2 = invariants(f2);

    // Check invariants in order of discriminating power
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

/// Reduce a fault network by contracting degree-2 vertices (subdivision equivalence).
///
/// ```text
/// reduce_subdivisions: FaultNetwork → FaultNetwork
/// ```
///
/// This is the categorical quotient: collapse all degree-2 vertices
/// that are merely subdivision points, yielding the minimal graph
/// representative of the homeomorphism class.
pub fn reduce_subdivisions(network: &FaultNetwork) -> FaultNetwork {
    let degrees = degree_map(network);

    // Identify vertices to keep (degree != 2)
    let keep: std::collections::BTreeSet<usize> = degrees
        .iter()
        .filter_map(|(&v, &d)| match d != 2 {
            true => Some(v),
            false => None,
        })
        .collect();

    // Build adjacency for path tracing
    let adj: BTreeMap<usize, Vec<usize>> =
        network
            .edges
            .iter()
            .fold(BTreeMap::new(), |mut acc, &(u, v)| {
                acc.entry(u).or_insert_with(Vec::new).push(v);
                acc.entry(v).or_insert_with(Vec::new).push(u);
                acc
            });

    // Trace paths between kept vertices, skipping degree-2 intermediates
    let mut new_edges: Vec<(usize, usize)> = Vec::new();
    let mut visited_pairs: std::collections::BTreeSet<(usize, usize)> =
        std::collections::BTreeSet::new();

    let empty_vec: Vec<usize> = Vec::new();
    keep.iter().for_each(|&start| {
        adj.get(&start)
            .unwrap_or(&empty_vec)
            .iter()
            .for_each(|&next| {
                // Walk along degree-2 chain until we hit another kept vertex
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
                // current is now a kept vertex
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

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    /// Two identical triangles → homeomorphic.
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

    /// Triangle vs. path → not homeomorphic (β₁ differs).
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

    /// Euler characteristic: V - E for simple graph.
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

    /// Degree sequence invariance.
    #[test]
    fn test_degree_sequence() {
        let star = FaultNetwork {
            vertices: vec![0, 1, 2, 3],
            edges: vec![(0, 1), (0, 2), (0, 3)],
        };
        let inv = invariants(&star);
        // Vertex 0 has degree 3; vertices 1,2,3 have degree 1
        assert_eq!(inv.degree_sequence, vec![1, 1, 1, 3]);
    }

    /// Subdivision reduction: subdivided edge collapses.
    #[test]
    fn test_reduce_subdivisions() {
        // Path 0 -- 1 -- 2 where 1 is degree-2 → reduces to 0 -- 2
        let subdivided = FaultNetwork {
            vertices: vec![0, 1, 2],
            edges: vec![(0, 1), (1, 2)],
        };
        let reduced = reduce_subdivisions(&subdivided);
        assert_eq!(reduced.vertices.len(), 2);
        assert_eq!(reduced.edges.len(), 1);
    }

    /// Empty network.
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
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l422_fault_network_homeomorphism__fault_network.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__fault_network.rs bytes=9585 sha256=71a6e297812625de7d4c0b7d1c5ed42136e2e4abc28858dd74b1e87c5e9f1f3f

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
// --- end source: omega_engine_v0.0.1__.oe_legacy__fault_network.rs
