// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l424_betti_fracture_sets__fracture_sets.rs bytes=12106 sha256=dad52133830710b54b222e732dc89d68ede2cd8582798d487a7578229325872f
//! --- yaml
//! title: betti_fracture_sets
//! file_name: fracture_sets.rs
//! status: Coal
//! invariance_level: Tier 4
//! logic_system: Simplicial Topology — Percolation Threshold via Betti Collapse
//! substrate: Rust
//! version: 1
//! ---
//!
//! # L424 — Betti Numbers of Fracture Sets
//!
//! **Operator:** `VoronoiPavement → PercolationAnalysis`
//!
//! Compute the connected components (β₀) and independent fluid loops (β₁)
//! for a 2D map of polygonal cooling joints in a basalt column. Determine
//! the critical threshold of joint destruction required to cause macroscopic
//! flow isolation (β₁ = 0).
//!
//! The basalt columns form a Voronoi pavement — a 2D cellular complex.
//! β₀ counts the isolated fracture clusters, and β₁ counts the polygonal
//! faces enclosed by the joints. Flow isolation occurs at the percolation
//! threshold, corresponding precisely to the point where geometric deletion
//! of edges forces β₁ to collapse to 0, shifting the network from a globally
//! connected component (β₀ = 1) to shattered isolated sub-graphs (β₀ > 1).
//!
//! ## Tower bridges
//! ```text
//! down → L023 (Algebraic Topology — Betti numbers, simplicial complexes)
//!        L022 (Differential Geometry — Voronoi / metric geometry)
//! up   → L422 (Fault Network Homeomorphism — topological graph invariants)
//!        L423 (Persistent Homology Porous Media — persistence of voids)
//! ```

use serde::{Deserialize, Serialize};
use std::collections::BTreeSet;

// ============================================================================
// Types
// ============================================================================

/// A 2D cellular complex representing a Voronoi pavement of basalt columns.
///
/// Vertices are column triple-junction points, edges are cooling joints,
/// and faces are the polygonal column cross-sections.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct VoronoiPavement {
    /// Vertex indices (triple-junction points).
    pub vertices: Vec<usize>,
    /// Edges: cooling joint segments (u, v).
    pub edges: Vec<(usize, usize)>,
    /// Faces: polygonal cells as ordered vertex lists.
    pub faces: Vec<Vec<usize>>,
}

/// Betti-number snapshot of a fracture network.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct BettiNumbers {
    /// β₀: number of connected components.
    pub beta_0: usize,
    /// β₁: number of independent cycles (fluid loops).
    pub beta_1: usize,
    /// Euler characteristic χ = V - E + F.
    pub euler_char: i64,
}

/// Result of the percolation analysis: at what fraction of edge removal
/// does β₁ collapse to 0?
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct PercolationAnalysis {
    /// Betti numbers of the intact pavement.
    pub intact_betti: BettiNumbers,
    /// Critical edge-removal fraction p_c at which β₁ → 0.
    pub critical_fraction: f64,
    /// β₀ at the critical threshold.
    pub beta_0_at_critical: usize,
    /// Sequence of (fraction_removed, β₀, β₁) snapshots.
    pub betti_trajectory: Vec<(f64, usize, usize)>,
}

// ============================================================================
// Operators (pure morphisms)
// ============================================================================

/// Compute β₀ (connected components) of the edge subgraph via union-find.
///
/// ```text
/// compute_beta_0: (&[usize], &[(usize, usize)]) → usize
/// ```
fn compute_beta_0(vertices: &[usize], edges: &[(usize, usize)]) -> usize {
    match vertices.iter().max() {
        None => 0,
        Some(&max_v) => {
            let n = max_v + 1;
            let mut parent: Vec<usize> = (0..n).collect();

            let find = |parent: &mut Vec<usize>, mut x: usize| -> usize {
                let mut root = x;
                while parent[root] != root {
                    root = parent[root];
                }
                let mut current = x;
                while current != root {
                    let next = parent[current];
                    parent[current] = root;
                    current = next;
                }
                root
            };

            edges.iter().for_each(|&(u, v)| {
                let ru = find(&mut parent, u);
                let rv = find(&mut parent, v);
                match ru != rv {
                    true => {
                        parent[ru] = rv;
                    }
                    false => {}
                }
            });

            vertices
                .iter()
                .map(|&v| find(&mut parent, v))
                .collect::<BTreeSet<_>>()
                .len()
        }
    }
}

/// Compute Betti numbers of a 2D cellular complex.
///
/// ```text
/// betti_numbers: &VoronoiPavement → BettiNumbers
/// ```
///
/// Uses the Euler formula χ = V - E + F = β₀ - β₁ + β₂.
/// For a planar pavement with no holes, β₂ = 0 (or 1 if the
/// outer infinite face is counted, but we omit it).
pub fn betti_numbers(pavement: &VoronoiPavement) -> BettiNumbers {
    let v = pavement.vertices.len();
    let e = pavement.edges.len();
    let f = pavement.faces.len();
    let euler = v as i64 - e as i64 + f as i64;
    let b0 = compute_beta_0(&pavement.vertices, &pavement.edges);
    // From Euler: χ = β₀ - β₁ (assuming β₂ = 0 for planar)
    // β₁ = β₀ - χ = β₀ - (V - E + F)
    let b1 = (b0 as i64 - euler).max(0) as usize;

    BettiNumbers {
        beta_0: b0,
        beta_1: b1,
        euler_char: euler,
    }
}

/// Determine whether macroscopic flow isolation has occurred.
///
/// ```text
/// is_flow_isolated: &BettiNumbers → bool
/// ```
///
/// Flow isolation ≡ β₁ = 0 (no independent fluid loops remain).
pub fn is_flow_isolated(betti: &BettiNumbers) -> bool {
    betti.beta_1 == 0
}

/// Run a percolation analysis by progressively removing edges.
///
/// ```text
/// percolation_sweep: (&VoronoiPavement, &[usize]) → PercolationAnalysis
/// ```
///
/// `removal_order` is a permutation of edge indices specifying the order
/// in which joints are destroyed (e.g., by weathering). The analysis
/// tracks (β₀, β₁) at each removal step.
pub fn percolation_sweep(
    pavement: &VoronoiPavement,
    removal_order: &[usize],
) -> PercolationAnalysis {
    let intact_betti = betti_numbers(pavement);
    let total_edges = pavement.edges.len();

    // Build the set of active edges, progressively removing
    let mut active_edges: BTreeSet<usize> = (0..total_edges).collect();

    let mut trajectory: Vec<(f64, usize, usize)> = Vec::with_capacity(removal_order.len() + 1);
    trajectory.push((0.0, intact_betti.beta_0, intact_betti.beta_1));

    let mut critical_fraction = 1.0_f64;
    let mut beta_0_at_critical = intact_betti.beta_0;

    removal_order
        .iter()
        .enumerate()
        .for_each(|(step, &edge_idx)| {
            active_edges.remove(&edge_idx);
            let remaining: Vec<(usize, usize)> =
                active_edges.iter().map(|&i| pavement.edges[i]).collect();

            let b0 = compute_beta_0(&pavement.vertices, &remaining);
            // Recount faces that are still fully bounded
            let surviving_faces = pavement
                .faces
                .iter()
                .filter(|face| {
                    // A face survives iff all its boundary edges are still active
                    face.windows(2)
                        .map(|w| edge_index_of(pavement, w[0], w[1]))
                        .chain(std::iter::once(edge_index_of(
                            pavement,
                            *face.last().unwrap_or(&0),
                            *face.first().unwrap_or(&0),
                        )))
                        .all(|opt| opt.map_or(false, |idx| active_edges.contains(&idx)))
                })
                .count();

            let euler =
                pavement.vertices.len() as i64 - remaining.len() as i64 + surviving_faces as i64;
            let b1 = (b0 as i64 - euler).max(0) as usize;
            let frac = (step + 1) as f64 / total_edges as f64;

            trajectory.push((frac, b0, b1));

            // First time β₁ hits 0 is the critical threshold
            match b1 == 0 && critical_fraction > frac {
                true => {
                    critical_fraction = frac;
                    beta_0_at_critical = b0;
                }
                false => {}
            }
        });

    PercolationAnalysis {
        intact_betti,
        critical_fraction,
        beta_0_at_critical,
        betti_trajectory: trajectory,
    }
}

/// Find the index of an edge (u, v) in the pavement's edge list.
fn edge_index_of(pavement: &VoronoiPavement, u: usize, v: usize) -> Option<usize> {
    pavement
        .edges
        .iter()
        .position(|&(a, b)| (a == u && b == v) || (a == v && b == u))
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    /// A single hexagonal cell: 6 vertices, 6 edges, 1 face.
    fn hexagonal_cell() -> VoronoiPavement {
        VoronoiPavement {
            vertices: vec![0, 1, 2, 3, 4, 5],
            edges: vec![(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 0)],
            faces: vec![vec![0, 1, 2, 3, 4, 5]],
        }
    }

    /// Two adjacent hexagons sharing an edge.
    fn two_hexagons() -> VoronoiPavement {
        VoronoiPavement {
            vertices: vec![0, 1, 2, 3, 4, 5, 6, 7],
            edges: vec![
                // First hex: 0-1-2-3-4-5
                (0, 1),
                (1, 2),
                (2, 3),
                (3, 4),
                (4, 5),
                (5, 0),
                // Second hex shares edge (2,3), adds 6,7
                (3, 6),
                (6, 7),
                (7, 2),
            ],
            faces: vec![vec![0, 1, 2, 3, 4, 5], vec![2, 3, 6, 7]],
        }
    }

    #[test]
    fn test_hexagon_betti() {
        let hex = hexagonal_cell();
        let b = betti_numbers(&hex);
        // V=6, E=6, F=1 → χ=1. β₀=1 (connected). β₁ = 1 - 1 = 0.
        // Actually for a cycle graph: β₀=1, β₁= E-V+β₀ = 6-6+1 = 1
        // But with face filled: β₁ = β₀ - χ = 1 - 1 = 0
        assert_eq!(b.beta_0, 1);
        assert_eq!(b.euler_char, 1);
    }

    #[test]
    fn test_two_hexagons_betti() {
        let hex2 = two_hexagons();
        let b = betti_numbers(&hex2);
        assert_eq!(b.beta_0, 1); // still connected
    }

    #[test]
    fn test_flow_isolated_no_cycles() {
        let path = VoronoiPavement {
            vertices: vec![0, 1, 2],
            edges: vec![(0, 1), (1, 2)],
            faces: vec![],
        };
        let b = betti_numbers(&path);
        assert_eq!(b.beta_0, 1);
        // Tree: no cycles → β₁ = 0
        assert!(is_flow_isolated(&b));
    }

    #[test]
    fn test_empty_pavement() {
        let empty = VoronoiPavement {
            vertices: vec![],
            edges: vec![],
            faces: vec![],
        };
        let b = betti_numbers(&empty);
        assert_eq!(b.beta_0, 0);
        assert_eq!(b.beta_1, 0);
    }

    #[test]
    fn test_percolation_sweep_removes_all() {
        let hex = hexagonal_cell();
        let order: Vec<usize> = (0..hex.edges.len()).collect();
        let analysis = percolation_sweep(&hex, &order);
        // After removing all edges, β₁ must be 0
        let last = analysis.betti_trajectory.last().unwrap();
        assert_eq!(last.2, 0); // β₁ = 0
        assert!(analysis.critical_fraction <= 1.0);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l424_betti_fracture_sets__fracture_sets.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__fracture_sets.rs bytes=7116 sha256=23b6d117bc26afa79878bb831d8f1e323da7722f3c3f3e1099e629c816b73a18

use serde::{Deserialize, Serialize};
use std::collections::BTreeSet;

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct VoronoiPavement {
    pub vertices: Vec<usize>,
    pub edges: Vec<(usize, usize)>,
    pub faces: Vec<Vec<usize>>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct BettiNumbers {
    pub beta_0: usize,
    pub beta_1: usize,
    pub euler_char: i64,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct PercolationAnalysis {
    pub intact_betti: BettiNumbers,
    pub critical_fraction: f64,
    pub beta_0_at_critical: usize,
    pub betti_trajectory: Vec<(f64, usize, usize)>,
}

fn compute_beta_0(vertices: &[usize], edges: &[(usize, usize)]) -> usize {
    match vertices.iter().max() {
        None => 0,
        Some(&max_v) => {
            let n = max_v + 1;
            let mut parent: Vec<usize> = (0..n).collect();

            let find = |parent: &mut Vec<usize>, mut x: usize| -> usize {
                let mut root = x;
                while parent[root] != root {
                    root = parent[root];
                }
                let mut current = x;
                while current != root {
                    let next = parent[current];
                    parent[current] = root;
                    current = next;
                }
                root
            };

            edges.iter().for_each(|&(u, v)| {
                let ru = find(&mut parent, u);
                let rv = find(&mut parent, v);
                match ru != rv {
                    true => {
                        parent[ru] = rv;
                    }
                    false => {}
                }
            });

            vertices
                .iter()
                .map(|&v| find(&mut parent, v))
                .collect::<BTreeSet<_>>()
                .len()
        }
    }
}

pub fn betti_numbers(pavement: &VoronoiPavement) -> BettiNumbers {
    let v = pavement.vertices.len();
    let e = pavement.edges.len();
    let f = pavement.faces.len();
    let euler = v as i64 - e as i64 + f as i64;
    let b0 = compute_beta_0(&pavement.vertices, &pavement.edges);
    let b1 = (b0 as i64 - euler).max(0) as usize;

    BettiNumbers {
        beta_0: b0,
        beta_1: b1,
        euler_char: euler,
    }
}

pub fn is_flow_isolated(betti: &BettiNumbers) -> bool {
    betti.beta_1 == 0
}

pub fn percolation_sweep(
    pavement: &VoronoiPavement,
    removal_order: &[usize],
) -> PercolationAnalysis {
    let intact_betti = betti_numbers(pavement);
    let total_edges = pavement.edges.len();

    let mut active_edges: BTreeSet<usize> = (0..total_edges).collect();

    let mut trajectory: Vec<(f64, usize, usize)> = Vec::with_capacity(removal_order.len() + 1);
    trajectory.push((0.0, intact_betti.beta_0, intact_betti.beta_1));

    let mut critical_fraction = 1.0_f64;
    let mut beta_0_at_critical = intact_betti.beta_0;

    removal_order
        .iter()
        .enumerate()
        .for_each(|(step, &edge_idx)| {
            active_edges.remove(&edge_idx);
            let remaining: Vec<(usize, usize)> =
                active_edges.iter().map(|&i| pavement.edges[i]).collect();

            let b0 = compute_beta_0(&pavement.vertices, &remaining);
            let surviving_faces = pavement
                .faces
                .iter()
                .filter(|face| {
                    face.windows(2)
                        .map(|w| edge_index_of(pavement, w[0], w[1]))
                        .chain(std::iter::once(edge_index_of(
                            pavement,
                            *face.last().unwrap_or(&0),
                            *face.first().unwrap_or(&0),
                        )))
                        .all(|opt| opt.map_or(false, |idx| active_edges.contains(&idx)))
                })
                .count();

            let euler =
                pavement.vertices.len() as i64 - remaining.len() as i64 + surviving_faces as i64;
            let b1 = (b0 as i64 - euler).max(0) as usize;
            let frac = (step + 1) as f64 / total_edges as f64;

            trajectory.push((frac, b0, b1));

            match b1 == 0 && critical_fraction > frac {
                true => {
                    critical_fraction = frac;
                    beta_0_at_critical = b0;
                }
                false => {}
            }
        });

    PercolationAnalysis {
        intact_betti,
        critical_fraction,
        beta_0_at_critical,
        betti_trajectory: trajectory,
    }
}

fn edge_index_of(pavement: &VoronoiPavement, u: usize, v: usize) -> Option<usize> {
    pavement
        .edges
        .iter()
        .position(|&(a, b)| (a == u && b == v) || (a == v && b == u))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn hexagonal_cell() -> VoronoiPavement {
        VoronoiPavement {
            vertices: vec![0, 1, 2, 3, 4, 5],
            edges: vec![(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 0)],
            faces: vec![vec![0, 1, 2, 3, 4, 5]],
        }
    }

    fn two_hexagons() -> VoronoiPavement {
        VoronoiPavement {
            vertices: vec![0, 1, 2, 3, 4, 5, 6, 7],
            edges: vec![
                (0, 1),
                (1, 2),
                (2, 3),
                (3, 4),
                (4, 5),
                (5, 0),
                (3, 6),
                (6, 7),
                (7, 2),
            ],
            faces: vec![vec![0, 1, 2, 3, 4, 5], vec![2, 3, 6, 7]],
        }
    }

    #[test]
    fn test_hexagon_betti() {
        let hex = hexagonal_cell();
        let b = betti_numbers(&hex);
        assert_eq!(b.beta_0, 1);
        assert_eq!(b.euler_char, 1);
    }

    #[test]
    fn test_two_hexagons_betti() {
        let hex2 = two_hexagons();
        let b = betti_numbers(&hex2);
        assert_eq!(b.beta_0, 1); // still connected
    }

    #[test]
    fn test_flow_isolated_no_cycles() {
        let path = VoronoiPavement {
            vertices: vec![0, 1, 2],
            edges: vec![(0, 1), (1, 2)],
            faces: vec![],
        };
        let b = betti_numbers(&path);
        assert_eq!(b.beta_0, 1);
        assert!(is_flow_isolated(&b));
    }

    #[test]
    fn test_empty_pavement() {
        let empty = VoronoiPavement {
            vertices: vec![],
            edges: vec![],
            faces: vec![],
        };
        let b = betti_numbers(&empty);
        assert_eq!(b.beta_0, 0);
        assert_eq!(b.beta_1, 0);
    }

    #[test]
    fn test_percolation_sweep_removes_all() {
        let hex = hexagonal_cell();
        let order: Vec<usize> = (0..hex.edges.len()).collect();
        let analysis = percolation_sweep(&hex, &order);
        let last = analysis.betti_trajectory.last().unwrap();
        assert_eq!(last.2, 0); // β₁ = 0
        assert!(analysis.critical_fraction <= 1.0);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__fracture_sets.rs
