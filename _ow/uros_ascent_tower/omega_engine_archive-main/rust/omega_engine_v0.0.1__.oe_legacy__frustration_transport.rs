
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
