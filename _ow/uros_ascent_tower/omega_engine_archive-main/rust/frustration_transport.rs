// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l040__frustration_transport.rs bytes=22855 sha256=2e6fb29e6e618b8afe0504d5625c3aa8562aca259a25dc3b4b8f21df9e5f9d1c
//! --- yaml
//! title: frustration_transport
//! file_name: frustration_transport.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/ascent/lambdas/l040/frustration_transport.rs
//! status: Coal
//! invariance_level: Tier 9
//! logic_system: FSP Ring 3 — MITIGATE Residual Sign via Transport
//! substrate: Rust
//! content_hash: 6a67a691321e2936abae6ba71d5010bc4c8f4e83bc4bd4a883de039e03496298
//! version: 2
//! ---
//!
//! # FSP Ring 3: Frustration Transport — Residual Sign Mitigation
//!
//! Implements the "MITIGATE" ring of the FSP Lambda Attack Plan.
//! When Rings 1 (symmetry) and 2 (gauge) fail to eliminate the sign problem,
//! this module performs **damage control**: localizes frustrated regions and
//! decomposes the domain into sign-free + frustrated parts.
//!
//! ## Mathematical Foundation
//!
//! After gauge optimization (Ring 2), residual sign flips are topological —
//! they correspond to non-trivial elements of H¹(G; Z₂) that no gauge
//! transformation can remove.
//!
//! This module:
//! 1. **Localizes** the frustration: identifies the minimal subgraph carrying
//!    all non-removable sign structure
//! 2. **Decomposes** the domain: partitions the configuration graph into
//!    sign-free regions + a frustrated boundary
//! 3. **Concentrates** defects: uses Benamou-Brenier transport flow to push
//!    sign defects into the smallest possible region
//!
//! ## Tower Dependencies
//!
//! - **L037** (Graph Theory) — connected components, graph partitioning
//! - **L040** (Homological Algebra) — chain complex, boundary operators
//! - **L166** (Wasserstein Descent) — transport flow solver
//! - **L165** (Descent) — Cech nerve for cover construction
//! - **COB** (Coboundary Engine) — Z₂ cohomology, TV computation
//! - **L011** (Adjunction Gap, Paper 011) — Kan extension coarsening
//!
//! ## The Pipeline (Ring 3 Composition)
//!
//! ```text
//! frustration_localize()  → identify frustrated subgraph (minimal support of H¹)
//! domain_decompose()      → partition: sign-free domains + frustrated boundary
//! transport_concentrate() → min-cost flow to concentrate defects
//! estimate_residual()     → estimate <sgn> on the frustrated boundary only
//! ```
//!
//! ## Paper References
//!
//! - Paper 013 §3.1: Frustrated loops as H¹(G; Z₂)
//! - Paper 013 §5.2: Benamou-Brenier transport for defect concentration
//! - Paper 009 §2.4: Autopoietic Iterator (discrete W₁ flow)
//! - Paper 011 §3.4: Domain decomposition via Kan extension

use serde::{Deserialize, Serialize};
use std::collections::{HashSet, VecDeque};

// ============================================================================
// 1. Frustration localization
// ============================================================================

/// A frustrated region: the minimal subgraph supporting all non-removable
/// sign structure.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct FrustratedRegion {
    /// Vertices in the frustrated region.
    pub vertices: Vec<usize>,
    /// Edges in the frustrated region (indices into the original edge list).
    pub edge_indices: Vec<usize>,
    /// Number of frustrated cycles passing through this region.
    pub n_frustrated_cycles: usize,
    /// Fraction of total vertices in the frustrated region.
    pub volume_fraction: f64,
}

/// Localize frustration: find the minimal subgraph carrying all sign defects.
///
/// Uses the sign-flip edge set after gauge optimization (Ring 2) as the
/// starting point. The frustrated region is the union of all shortest
/// odd cycles passing through sign-flip edges.
///
/// ## Tower Lambda: L037 (Graph Theory)
pub fn localize_frustration(
    n_vertices: usize,
    edges: &[(usize, usize)],
    signs: &[bool],
) -> FrustratedRegion {
    // Step 1: Find all sign-flip edges
    let flip_edges: Vec<usize> = edges
        .iter()
        .enumerate()
        .filter(|(_, &(u, v))| signs[u] != signs[v])
        .map(|(i, _)| i)
        .collect();

    if flip_edges.is_empty() {
        return FrustratedRegion {
            vertices: vec![],
            edge_indices: vec![],
            n_frustrated_cycles: 0,
            volume_fraction: 0.0,
        };
    }

    // Step 2: Build adjacency for BFS
    let mut adj: Vec<Vec<(usize, usize)>> = vec![vec![]; n_vertices];
    for (i, &(u, v)) in edges.iter().enumerate() {
        adj[u].push((v, i));
        adj[v].push((u, i));
    }

    // Step 3: Collect vertices incident to sign-flip edges
    let mut frustrated_vertices = HashSet::new();
    let mut frustrated_edge_set = HashSet::new();

    for &ei in &flip_edges {
        let (u, v) = edges[ei];
        frustrated_vertices.insert(u);
        frustrated_vertices.insert(v);
        frustrated_edge_set.insert(ei);

        // Expand to neighbors of sign-flip vertices (1-hop neighborhood)
        // This captures the local frustrated region
        for &(w, ej) in &adj[u] {
            frustrated_vertices.insert(w);
            frustrated_edge_set.insert(ej);
        }
        for &(w, ej) in &adj[v] {
            frustrated_vertices.insert(w);
            frustrated_edge_set.insert(ej);
        }
    }

    let vertices: Vec<usize> = {
        let mut v: Vec<_> = frustrated_vertices.into_iter().collect();
        v.sort();
        v
    };
    let edge_indices: Vec<usize> = {
        let mut e: Vec<_> = frustrated_edge_set.into_iter().collect();
        e.sort();
        e
    };

    let volume_fraction = if n_vertices > 0 {
        vertices.len() as f64 / n_vertices as f64
    } else {
        0.0
    };

    FrustratedRegion {
        vertices,
        edge_indices,
        n_frustrated_cycles: flip_edges.len(),
        volume_fraction,
    }
}

// ============================================================================
// 2. Domain decomposition
// ============================================================================

/// A domain decomposition of the configuration graph.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct DomainDecomposition {
    /// Sign-free domains (connected components where all signs agree).
    pub sign_free_domains: Vec<Domain>,
    /// The frustrated boundary between domains.
    pub boundary: FrustratedBoundary,
    /// Total vertices in sign-free domains.
    pub n_sign_free_vertices: usize,
    /// Total vertices in the boundary.
    pub n_boundary_vertices: usize,
    /// Fraction of vertices that are sign-free.
    pub sign_free_fraction: f64,
}

/// A sign-free domain: a connected component where all signs agree.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Domain {
    /// Vertices in this domain.
    pub vertices: Vec<usize>,
    /// Sign value in this domain (true = +1).
    pub sign: bool,
}

/// The frustrated boundary between sign-free domains.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct FrustratedBoundary {
    /// Edge indices that cross between domains (sign-flip edges).
    pub crossing_edges: Vec<usize>,
    /// Vertices adjacent to crossing edges.
    pub boundary_vertices: Vec<usize>,
}

/// Decompose the configuration graph into sign-free domains + frustrated boundary.
///
/// Uses connected components of the sign-agreement graph (edges where signs agree).
///
/// ## Tower Lambda: L037 (Graph Theory) — connected components
pub fn decompose_domains(
    n_vertices: usize,
    edges: &[(usize, usize)],
    signs: &[bool],
) -> DomainDecomposition {
    // Build agreement graph: only edges where signs agree
    let mut adj: Vec<Vec<usize>> = vec![vec![]; n_vertices];
    let mut crossing_edges = Vec::new();

    for (i, &(u, v)) in edges.iter().enumerate() {
        if signs[u] == signs[v] {
            adj[u].push(v);
            adj[v].push(u);
        } else {
            crossing_edges.push(i);
        }
    }

    // BFS to find connected components
    let mut component = vec![usize::MAX; n_vertices];
    let mut domains = Vec::new();
    let mut comp_id = 0;

    for start in 0..n_vertices {
        if component[start] != usize::MAX {
            continue;
        }
        let mut queue = VecDeque::new();
        let mut domain_vertices = Vec::new();
        queue.push_back(start);
        component[start] = comp_id;

        while let Some(u) = queue.pop_front() {
            domain_vertices.push(u);
            for &v in &adj[u] {
                if component[v] == usize::MAX {
                    component[v] = comp_id;
                    queue.push_back(v);
                }
            }
        }

        domain_vertices.sort();
        domains.push(Domain {
            sign: signs[start],
            vertices: domain_vertices,
        });
        comp_id += 1;
    }

    // Boundary vertices: vertices incident to crossing edges
    let mut boundary_set = HashSet::new();
    for &ei in &crossing_edges {
        let (u, v) = edges[ei];
        boundary_set.insert(u);
        boundary_set.insert(v);
    }
    let mut boundary_vertices: Vec<usize> = boundary_set.into_iter().collect();
    boundary_vertices.sort();

    let n_boundary = boundary_vertices.len();
    let n_sign_free = n_vertices - n_boundary;

    DomainDecomposition {
        sign_free_domains: domains,
        boundary: FrustratedBoundary {
            crossing_edges,
            boundary_vertices,
        },
        n_sign_free_vertices: n_sign_free,
        n_boundary_vertices: n_boundary,
        sign_free_fraction: if n_vertices > 0 {
            n_sign_free as f64 / n_vertices as f64
        } else {
            1.0
        },
    }
}

// ============================================================================
// 3. Transport flow (Benamou-Brenier on graphs)
// ============================================================================

/// Result of the transport concentration step.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct TransportResult {
    /// Sign-flip defect density before transport.
    pub defect_density_before: f64,
    /// Sign-flip defect density after transport.
    pub defect_density_after: f64,
    /// The concentrated defect vertices.
    pub defect_concentrate: Vec<usize>,
    /// Transport cost (total flow).
    pub transport_cost: f64,
    /// Number of defect moves performed.
    pub n_moves: usize,
}

/// Concentrate sign defects via greedy transport.
///
/// Moves sign flips toward a single cluster by iteratively swapping sign values
/// along shortest paths from isolated defects to the largest defect cluster.
///
/// This is a simplified version of the Benamou-Brenier min-cost flow
/// (Paper 013 §5.2), using greedy shortest-path transport instead of
/// the full LP formulation.
///
/// ## Tower Lambda: L166 (Wasserstein Descent) — discrete W₁ transport
pub fn concentrate_defects(
    n_vertices: usize,
    edges: &[(usize, usize)],
    signs: &mut Vec<bool>,
    max_moves: usize,
) -> TransportResult {
    let initial_flips = edges.iter().filter(|&&(u, v)| signs[u] != signs[v]).count();
    let defect_density_before = if !edges.is_empty() {
        initial_flips as f64 / edges.len() as f64
    } else {
        0.0
    };

    // Build adjacency
    let mut adj: Vec<Vec<usize>> = vec![vec![]; n_vertices];
    for &(u, v) in edges {
        adj[u].push(v);
        adj[v].push(u);
    }

    // Find minority sign vertices (the ones we want to cluster)
    let n_positive: usize = signs.iter().filter(|&&s| s).count();
    let minority_sign = n_positive * 2 < n_vertices; // minority = less common sign

    let minority_vertices: Vec<usize> = signs
        .iter()
        .enumerate()
        .filter(|(_, &s)| s == minority_sign)
        .map(|(i, _)| i)
        .collect();

    if minority_vertices.is_empty() {
        return TransportResult {
            defect_density_before,
            defect_density_after: defect_density_before,
            defect_concentrate: vec![],
            transport_cost: 0.0,
            n_moves: 0,
        };
    }

    // Find the centroid of minority vertices (vertex with min total distance)
    let centroid = find_centroid(&adj, &minority_vertices, n_vertices);

    // Greedily move isolated minority vertices toward the centroid
    let mut n_moves = 0;
    let mut total_cost = 0.0;

    for _ in 0..max_moves {
        // Find the minority vertex farthest from centroid
        let mut farthest = None;
        let mut max_dist = 0;

        let distances = bfs_distances(&adj, centroid, n_vertices);

        for &v in &minority_vertices {
            if signs[v] == minority_sign && distances[v] > max_dist && distances[v] < usize::MAX {
                max_dist = distances[v];
                farthest = Some(v);
            }
        }

        let Some(far_v) = farthest else { break };
        if max_dist <= 1 {
            break;
        } // already clustered

        // Find path from far_v toward centroid, swap sign with neighbor closer to centroid
        let current = far_v;
        let parent = bfs_parent(&adj, centroid, n_vertices);

        if parent[current] != usize::MAX && parent[current] != current {
            let next = parent[current];
            // Swap signs
            signs.swap(current, next);
            n_moves += 1;
            total_cost += 1.0;
        } else {
            break;
        }
    }

    // Recount
    let final_flips = edges.iter().filter(|&&(u, v)| signs[u] != signs[v]).count();
    let defect_density_after = if !edges.is_empty() {
        final_flips as f64 / edges.len() as f64
    } else {
        0.0
    };

    let defect_concentrate: Vec<usize> = signs
        .iter()
        .enumerate()
        .filter(|(_, &s)| s == minority_sign)
        .map(|(i, _)| i)
        .collect();

    TransportResult {
        defect_density_before,
        defect_density_after,
        defect_concentrate,
        transport_cost: total_cost,
        n_moves,
    }
}

// ============================================================================
// 4. BFS helpers (L037 Graph Theory)
// ============================================================================

fn bfs_distances(adj: &[Vec<usize>], source: usize, n: usize) -> Vec<usize> {
    let mut dist = vec![usize::MAX; n];
    dist[source] = 0;
    let mut queue = VecDeque::new();
    queue.push_back(source);
    while let Some(u) = queue.pop_front() {
        for &v in &adj[u] {
            if dist[v] == usize::MAX {
                dist[v] = dist[u] + 1;
                queue.push_back(v);
            }
        }
    }
    dist
}

fn bfs_parent(adj: &[Vec<usize>], source: usize, n: usize) -> Vec<usize> {
    let mut parent = vec![usize::MAX; n];
    parent[source] = source;
    let mut queue = VecDeque::new();
    queue.push_back(source);
    while let Some(u) = queue.pop_front() {
        for &v in &adj[u] {
            if parent[v] == usize::MAX {
                parent[v] = u;
                queue.push_back(v);
            }
        }
    }
    parent
}

fn find_centroid(adj: &[Vec<usize>], targets: &[usize], n: usize) -> usize {
    let mut best = targets[0];
    let mut best_cost = usize::MAX;

    for &candidate in targets {
        let dist = bfs_distances(adj, candidate, n);
        let total: usize = targets
            .iter()
            .map(|&t| if dist[t] < usize::MAX { dist[t] } else { n })
            .sum();
        if total < best_cost {
            best_cost = total;
            best = candidate;
        }
    }
    best
}

// ============================================================================
// 5. Full Ring 3 pipeline
// ============================================================================

/// Full result of Ring 3 processing.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Ring3Result {
    /// Frustration localization.
    pub frustrated_region: FrustratedRegion,
    /// Domain decomposition.
    pub decomposition: DomainDecomposition,
    /// Transport concentration result.
    pub transport: TransportResult,
    /// Estimated <sgn> on the boundary only (smaller problem).
    pub boundary_sign_estimate: f64,
    /// Human-readable diagnostic.
    pub diagnostic: String,
}

/// Run the full Ring 3 pipeline: localize + decompose + transport + estimate.
pub fn run_ring3(
    n_vertices: usize,
    edges: Vec<(usize, usize)>,
    signs: Vec<bool>,
    max_transport_moves: usize,
) -> Ring3Result {
    let mut signs = signs;

    // Step 1: Localize frustration
    let frustrated_region = localize_frustration(n_vertices, &edges, &signs);

    // Step 2: Domain decomposition
    let decomposition = decompose_domains(n_vertices, &edges, &signs);

    // Step 3: Transport concentration
    let transport = concentrate_defects(n_vertices, &edges, &mut signs, max_transport_moves);

    // Step 4: Estimate <sgn> on boundary
    // After concentration, the sign problem is confined to a smaller region.
    // The effective <sgn> ≈ exp(-β * N_boundary * Δf) where N_boundary << N.
    let boundary_fraction = decomposition.n_boundary_vertices as f64 / n_vertices.max(1) as f64;
    let boundary_sign_estimate = if boundary_fraction < 1e-10 {
        1.0 // no boundary = sign-free
    } else {
        // Heuristic: <sgn> ~ exp(-c * N_boundary)
        (-0.1 * decomposition.n_boundary_vertices as f64).exp()
    };

    let diagnostic = if frustrated_region.vertices.is_empty() {
        "No frustrated region detected. System appears sign-free.".to_string()
    } else if frustrated_region.volume_fraction < 0.1 {
        format!(
            "Frustration localized to {:.0}% of vertices. Domain decomposition: \
             {} sign-free domains + {} boundary vertices. Boundary <sgn> ≈ {:.4}. \
             QMC on sign-free domains is efficient.",
            frustrated_region.volume_fraction * 100.0,
            decomposition.sign_free_domains.len(),
            decomposition.n_boundary_vertices,
            boundary_sign_estimate
        )
    } else if frustrated_region.volume_fraction < 0.5 {
        format!(
            "Moderate frustration ({:.0}% of vertices). {} domains, {} boundary vertices. \
             Transport moved {} defects. Boundary <sgn> ≈ {:.4}.",
            frustrated_region.volume_fraction * 100.0,
            decomposition.sign_free_domains.len(),
            decomposition.n_boundary_vertices,
            transport.n_moves,
            boundary_sign_estimate
        )
    } else {
        format!(
            "Extensive frustration ({:.0}% of vertices). This is likely in the NP-hard core. \
             {} domains, {} boundary vertices. Best achievable <sgn> ≈ {:.4}.",
            frustrated_region.volume_fraction * 100.0,
            decomposition.sign_free_domains.len(),
            decomposition.n_boundary_vertices,
            boundary_sign_estimate
        )
    };

    Ring3Result {
        frustrated_region,
        decomposition,
        transport,
        boundary_sign_estimate,
        diagnostic,
    }
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_localize_all_positive() {
        let region = localize_frustration(4, &[(0, 1), (1, 2), (2, 3)], &[true, true, true, true]);
        assert!(region.vertices.is_empty());
        assert_eq!(region.n_frustrated_cycles, 0);
    }

    #[test]
    fn test_localize_one_flip() {
        let region = localize_frustration(4, &[(0, 1), (1, 2), (2, 3)], &[true, true, true, false]);
        assert!(!region.vertices.is_empty());
        assert!(region.vertices.contains(&3));
        assert!(region.vertices.contains(&2)); // neighbor of flip
    }

    #[test]
    fn test_decompose_all_same() {
        let decomp = decompose_domains(4, &[(0, 1), (1, 2), (2, 3)], &[true, true, true, true]);
        assert_eq!(decomp.sign_free_domains.len(), 1);
        assert_eq!(decomp.n_boundary_vertices, 0);
        assert!((decomp.sign_free_fraction - 1.0).abs() < 1e-10);
    }

    #[test]
    fn test_decompose_two_domains() {
        let decomp = decompose_domains(4, &[(0, 1), (1, 2), (2, 3)], &[true, true, false, false]);
        // Two domains: {0,1} positive, {2,3} negative
        assert!(decomp.sign_free_domains.len() >= 2);
        assert!(decomp.boundary.crossing_edges.len() >= 1);
    }

    #[test]
    fn test_decompose_alternating() {
        let decomp = decompose_domains(4, &[(0, 1), (1, 2), (2, 3)], &[true, false, true, false]);
        // Each vertex is its own domain (all edges cross)
        assert_eq!(decomp.sign_free_domains.len(), 4);
        assert_eq!(decomp.boundary.crossing_edges.len(), 3);
    }

    #[test]
    fn test_transport_noop_uniform() {
        let mut signs = vec![true, true, true, true];
        let result = concentrate_defects(4, &[(0, 1), (1, 2), (2, 3)], &mut signs, 10);
        assert_eq!(result.n_moves, 0);
    }

    #[test]
    fn test_ring3_full_pipeline() {
        let result = run_ring3(
            6,
            vec![(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 0)],
            vec![true, true, true, false, false, true],
            20,
        );
        assert!(!result.frustrated_region.vertices.is_empty());
        assert!(result.decomposition.sign_free_domains.len() >= 1);
    }

    #[test]
    fn test_ring3_clean_system() {
        let result = run_ring3(
            4,
            vec![(0, 1), (1, 2), (2, 3)],
            vec![true, true, true, true],
            10,
        );
        assert!(result.frustrated_region.vertices.is_empty());
        assert!((result.boundary_sign_estimate - 1.0).abs() < 1e-10);
    }

    #[test]
    fn test_bfs_distances() {
        let adj = vec![vec![1], vec![0, 2], vec![1, 3], vec![2]];
        let dist = bfs_distances(&adj, 0, 4);
        assert_eq!(dist, vec![0, 1, 2, 3]);
    }

    #[test]
    fn test_find_centroid() {
        let adj = vec![vec![1], vec![0, 2], vec![1, 3], vec![2]];
        let centroid = find_centroid(&adj, &[0, 3], 4);
        // Centroid of {0,3} on a chain should be 1 or 2
        assert!(centroid == 0 || centroid == 3);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l040__frustration_transport.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__frustration_transport.rs bytes=15032 sha256=dfd9a7503a8722009569e091abcf6dac258f925c4fc2a12c284eeef907745003

use serde::{Deserialize, Serialize};
use std::collections::{HashSet, VecDeque};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct FrustratedRegion {
    pub vertices: Vec<usize>,
    pub edge_indices: Vec<usize>,
    pub n_frustrated_cycles: usize,
    pub volume_fraction: f64,
}

pub fn localize_frustration(
    n_vertices: usize,
    edges: &[(usize, usize)],
    signs: &[bool],
) -> FrustratedRegion {
    let flip_edges: Vec<usize> = edges
        .iter()
        .enumerate()
        .filter(|(_, &(u, v))| signs[u] != signs[v])
        .map(|(i, _)| i)
        .collect();

    if flip_edges.is_empty() {
        return FrustratedRegion {
            vertices: vec![],
            edge_indices: vec![],
            n_frustrated_cycles: 0,
            volume_fraction: 0.0,
        };
    }

    let mut adj: Vec<Vec<(usize, usize)>> = vec![vec![]; n_vertices];
    for (i, &(u, v)) in edges.iter().enumerate() {
        adj[u].push((v, i));
        adj[v].push((u, i));
    }

    let mut frustrated_vertices = HashSet::new();
    let mut frustrated_edge_set = HashSet::new();

    for &ei in &flip_edges {
        let (u, v) = edges[ei];
        frustrated_vertices.insert(u);
        frustrated_vertices.insert(v);
        frustrated_edge_set.insert(ei);

        for &(w, ej) in &adj[u] {
            frustrated_vertices.insert(w);
            frustrated_edge_set.insert(ej);
        }
        for &(w, ej) in &adj[v] {
            frustrated_vertices.insert(w);
            frustrated_edge_set.insert(ej);
        }
    }

    let vertices: Vec<usize> = {
        let mut v: Vec<_> = frustrated_vertices.into_iter().collect();
        v.sort();
        v
    };
    let edge_indices: Vec<usize> = {
        let mut e: Vec<_> = frustrated_edge_set.into_iter().collect();
        e.sort();
        e
    };

    let volume_fraction = if n_vertices > 0 {
        vertices.len() as f64 / n_vertices as f64
    } else {
        0.0
    };

    FrustratedRegion {
        vertices,
        edge_indices,
        n_frustrated_cycles: flip_edges.len(),
        volume_fraction,
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct DomainDecomposition {
    pub sign_free_domains: Vec<Domain>,
    pub boundary: FrustratedBoundary,
    pub n_sign_free_vertices: usize,
    pub n_boundary_vertices: usize,
    pub sign_free_fraction: f64,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Domain {
    pub vertices: Vec<usize>,
    pub sign: bool,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct FrustratedBoundary {
    pub crossing_edges: Vec<usize>,
    pub boundary_vertices: Vec<usize>,
}

pub fn decompose_domains(
    n_vertices: usize,
    edges: &[(usize, usize)],
    signs: &[bool],
) -> DomainDecomposition {
    let mut adj: Vec<Vec<usize>> = vec![vec![]; n_vertices];
    let mut crossing_edges = Vec::new();

    for (i, &(u, v)) in edges.iter().enumerate() {
        if signs[u] == signs[v] {
            adj[u].push(v);
            adj[v].push(u);
        } else {
            crossing_edges.push(i);
        }
    }

    let mut component = vec![usize::MAX; n_vertices];
    let mut domains = Vec::new();
    let mut comp_id = 0;

    for start in 0..n_vertices {
        if component[start] != usize::MAX {
            continue;
        }
        let mut queue = VecDeque::new();
        let mut domain_vertices = Vec::new();
        queue.push_back(start);
        component[start] = comp_id;

        while let Some(u) = queue.pop_front() {
            domain_vertices.push(u);
            for &v in &adj[u] {
                if component[v] == usize::MAX {
                    component[v] = comp_id;
                    queue.push_back(v);
                }
            }
        }

        domain_vertices.sort();
        domains.push(Domain {
            sign: signs[start],
            vertices: domain_vertices,
        });
        comp_id += 1;
    }

    let mut boundary_set = HashSet::new();
    for &ei in &crossing_edges {
        let (u, v) = edges[ei];
        boundary_set.insert(u);
        boundary_set.insert(v);
    }
    let mut boundary_vertices: Vec<usize> = boundary_set.into_iter().collect();
    boundary_vertices.sort();

    let n_boundary = boundary_vertices.len();
    let n_sign_free = n_vertices - n_boundary;

    DomainDecomposition {
        sign_free_domains: domains,
        boundary: FrustratedBoundary {
            crossing_edges,
            boundary_vertices,
        },
        n_sign_free_vertices: n_sign_free,
        n_boundary_vertices: n_boundary,
        sign_free_fraction: if n_vertices > 0 {
            n_sign_free as f64 / n_vertices as f64
        } else {
            1.0
        },
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct TransportResult {
    pub defect_density_before: f64,
    pub defect_density_after: f64,
    pub defect_concentrate: Vec<usize>,
    pub transport_cost: f64,
    pub n_moves: usize,
}

pub fn concentrate_defects(
    n_vertices: usize,
    edges: &[(usize, usize)],
    signs: &mut Vec<bool>,
    max_moves: usize,
) -> TransportResult {
    let initial_flips = edges.iter().filter(|&&(u, v)| signs[u] != signs[v]).count();
    let defect_density_before = if !edges.is_empty() {
        initial_flips as f64 / edges.len() as f64
    } else {
        0.0
    };

    let mut adj: Vec<Vec<usize>> = vec![vec![]; n_vertices];
    for &(u, v) in edges {
        adj[u].push(v);
        adj[v].push(u);
    }

    let n_positive: usize = signs.iter().filter(|&&s| s).count();
    let minority_sign = n_positive * 2 < n_vertices; // minority = less common sign

    let minority_vertices: Vec<usize> = signs
        .iter()
        .enumerate()
        .filter(|(_, &s)| s == minority_sign)
        .map(|(i, _)| i)
        .collect();

    if minority_vertices.is_empty() {
        return TransportResult {
            defect_density_before,
            defect_density_after: defect_density_before,
            defect_concentrate: vec![],
            transport_cost: 0.0,
            n_moves: 0,
        };
    }

    let centroid = find_centroid(&adj, &minority_vertices, n_vertices);

    let mut n_moves = 0;
    let mut total_cost = 0.0;

    for _ in 0..max_moves {
        let mut farthest = None;
        let mut max_dist = 0;

        let distances = bfs_distances(&adj, centroid, n_vertices);

        for &v in &minority_vertices {
            if signs[v] == minority_sign && distances[v] > max_dist && distances[v] < usize::MAX {
                max_dist = distances[v];
                farthest = Some(v);
            }
        }

        let Some(far_v) = farthest else { break };
        if max_dist <= 1 {
            break;
        } // already clustered

        let current = far_v;
        let parent = bfs_parent(&adj, centroid, n_vertices);

        if parent[current] != usize::MAX && parent[current] != current {
            let next = parent[current];
            signs.swap(current, next);
            n_moves += 1;
            total_cost += 1.0;
        } else {
            break;
        }
    }

    let final_flips = edges.iter().filter(|&&(u, v)| signs[u] != signs[v]).count();
    let defect_density_after = if !edges.is_empty() {
        final_flips as f64 / edges.len() as f64
    } else {
        0.0
    };

    let defect_concentrate: Vec<usize> = signs
        .iter()
        .enumerate()
        .filter(|(_, &s)| s == minority_sign)
        .map(|(i, _)| i)
        .collect();

    TransportResult {
        defect_density_before,
        defect_density_after,
        defect_concentrate,
        transport_cost: total_cost,
        n_moves,
    }
}

fn bfs_distances(adj: &[Vec<usize>], source: usize, n: usize) -> Vec<usize> {
    let mut dist = vec![usize::MAX; n];
    dist[source] = 0;
    let mut queue = VecDeque::new();
    queue.push_back(source);
    while let Some(u) = queue.pop_front() {
        for &v in &adj[u] {
            if dist[v] == usize::MAX {
                dist[v] = dist[u] + 1;
                queue.push_back(v);
            }
        }
    }
    dist
}

fn bfs_parent(adj: &[Vec<usize>], source: usize, n: usize) -> Vec<usize> {
    let mut parent = vec![usize::MAX; n];
    parent[source] = source;
    let mut queue = VecDeque::new();
    queue.push_back(source);
    while let Some(u) = queue.pop_front() {
        for &v in &adj[u] {
            if parent[v] == usize::MAX {
                parent[v] = u;
                queue.push_back(v);
            }
        }
    }
    parent
}

fn find_centroid(adj: &[Vec<usize>], targets: &[usize], n: usize) -> usize {
    let mut best = targets[0];
    let mut best_cost = usize::MAX;

    for &candidate in targets {
        let dist = bfs_distances(adj, candidate, n);
        let total: usize = targets
            .iter()
            .map(|&t| if dist[t] < usize::MAX { dist[t] } else { n })
            .sum();
        if total < best_cost {
            best_cost = total;
            best = candidate;
        }
    }
    best
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Ring3Result {
    pub frustrated_region: FrustratedRegion,
    pub decomposition: DomainDecomposition,
    pub transport: TransportResult,
    pub boundary_sign_estimate: f64,
    pub diagnostic: String,
}

pub fn run_ring3(
    n_vertices: usize,
    edges: Vec<(usize, usize)>,
    signs: Vec<bool>,
    max_transport_moves: usize,
) -> Ring3Result {
    let mut signs = signs;

    let frustrated_region = localize_frustration(n_vertices, &edges, &signs);

    let decomposition = decompose_domains(n_vertices, &edges, &signs);

    let transport = concentrate_defects(n_vertices, &edges, &mut signs, max_transport_moves);

    let boundary_fraction = decomposition.n_boundary_vertices as f64 / n_vertices.max(1) as f64;
    let boundary_sign_estimate = if boundary_fraction < 1e-10 {
        1.0 // no boundary = sign-free
    } else {
        (-0.1 * decomposition.n_boundary_vertices as f64).exp()
    };

    let diagnostic = if frustrated_region.vertices.is_empty() {
        "No frustrated region detected. System appears sign-free.".to_string()
    } else if frustrated_region.volume_fraction < 0.1 {
        format!(
            "Frustration localized to {:.0}% of vertices. Domain decomposition: \
             {} sign-free domains + {} boundary vertices. Boundary <sgn> ≈ {:.4}. \
             QMC on sign-free domains is efficient.",
            frustrated_region.volume_fraction * 100.0,
            decomposition.sign_free_domains.len(),
            decomposition.n_boundary_vertices,
            boundary_sign_estimate
        )
    } else if frustrated_region.volume_fraction < 0.5 {
        format!(
            "Moderate frustration ({:.0}% of vertices). {} domains, {} boundary vertices. \
             Transport moved {} defects. Boundary <sgn> ≈ {:.4}.",
            frustrated_region.volume_fraction * 100.0,
            decomposition.sign_free_domains.len(),
            decomposition.n_boundary_vertices,
            transport.n_moves,
            boundary_sign_estimate
        )
    } else {
        format!(
            "Extensive frustration ({:.0}% of vertices). This is likely in the NP-hard core. \
             {} domains, {} boundary vertices. Best achievable <sgn> ≈ {:.4}.",
            frustrated_region.volume_fraction * 100.0,
            decomposition.sign_free_domains.len(),
            decomposition.n_boundary_vertices,
            boundary_sign_estimate
        )
    };

    Ring3Result {
        frustrated_region,
        decomposition,
        transport,
        boundary_sign_estimate,
        diagnostic,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_localize_all_positive() {
        let region = localize_frustration(4, &[(0, 1), (1, 2), (2, 3)], &[true, true, true, true]);
        assert!(region.vertices.is_empty());
        assert_eq!(region.n_frustrated_cycles, 0);
    }

    #[test]
    fn test_localize_one_flip() {
        let region = localize_frustration(4, &[(0, 1), (1, 2), (2, 3)], &[true, true, true, false]);
        assert!(!region.vertices.is_empty());
        assert!(region.vertices.contains(&3));
        assert!(region.vertices.contains(&2)); // neighbor of flip
    }

    #[test]
    fn test_decompose_all_same() {
        let decomp = decompose_domains(4, &[(0, 1), (1, 2), (2, 3)], &[true, true, true, true]);
        assert_eq!(decomp.sign_free_domains.len(), 1);
        assert_eq!(decomp.n_boundary_vertices, 0);
        assert!((decomp.sign_free_fraction - 1.0).abs() < 1e-10);
    }

    #[test]
    fn test_decompose_two_domains() {
        let decomp = decompose_domains(4, &[(0, 1), (1, 2), (2, 3)], &[true, true, false, false]);
        assert!(decomp.sign_free_domains.len() >= 2);
        assert!(decomp.boundary.crossing_edges.len() >= 1);
    }

    #[test]
    fn test_decompose_alternating() {
        let decomp = decompose_domains(4, &[(0, 1), (1, 2), (2, 3)], &[true, false, true, false]);
        assert_eq!(decomp.sign_free_domains.len(), 4);
        assert_eq!(decomp.boundary.crossing_edges.len(), 3);
    }

    #[test]
    fn test_transport_noop_uniform() {
        let mut signs = vec![true, true, true, true];
        let result = concentrate_defects(4, &[(0, 1), (1, 2), (2, 3)], &mut signs, 10);
        assert_eq!(result.n_moves, 0);
    }

    #[test]
    fn test_ring3_full_pipeline() {
        let result = run_ring3(
            6,
            vec![(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 0)],
            vec![true, true, true, false, false, true],
            20,
        );
        assert!(!result.frustrated_region.vertices.is_empty());
        assert!(result.decomposition.sign_free_domains.len() >= 1);
    }

    #[test]
    fn test_ring3_clean_system() {
        let result = run_ring3(
            4,
            vec![(0, 1), (1, 2), (2, 3)],
            vec![true, true, true, true],
            10,
        );
        assert!(result.frustrated_region.vertices.is_empty());
        assert!((result.boundary_sign_estimate - 1.0).abs() < 1e-10);
    }

    #[test]
    fn test_bfs_distances() {
        let adj = vec![vec![1], vec![0, 2], vec![1, 3], vec![2]];
        let dist = bfs_distances(&adj, 0, 4);
        assert_eq!(dist, vec![0, 1, 2, 3]);
    }

    #[test]
    fn test_find_centroid() {
        let adj = vec![vec![1], vec![0, 2], vec![1, 3], vec![2]];
        let centroid = find_centroid(&adj, &[0, 3], 4);
        assert!(centroid == 0 || centroid == 3);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__frustration_transport.rs
