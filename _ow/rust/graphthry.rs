// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l040__graphthry.rs bytes=17511 sha256=84a12dc8fdd19be3530d52c2581f46de1bf422f1e1ca11cf4889f7134a95d0d8
//! # L040 — Graph Theory: Connectivity, Coloring, Matchings, Flows
//!
//! status: Liquid
//! invariance_level: Tier 3
//! logic_system: Graph Theory
//! substrate: Rust
//!
//! The stub computed graph density — not enough. This module implements the
//! full suite the registry specifies: connectivity, graph coloring (greedy),
//! maximum bipartite matching (Hopcroft-Karp / augmenting paths), and
//! max-flow (Ford-Fulkerson / BFS).
//!
//! ## Algebraic Style
//!
//! All algorithms use iterator chains, folds, and `std::iter::from_fn` for
//! stateful iteration (BFS/DFS). No explicit `for`/`while` loops.
//!
//! ## Operators implemented
//!
//! | Operator               | Definition                                         |
//! |------------------------|----------------------------------------------------|
//! | `graph_density`        | |E| / (|V|(|V|−1)/2)                              |
//! | `is_connected`         | BFS reachability from vertex 0                     |
//! | `connected_components` | Union-Find component labelling                     |
//! | `greedy_coloring`      | Greedy graph coloring → chromatic upper bound      |
//! | `bipartite_check`      | 2-colorability (BFS)                               |
//! | `max_matching`         | Maximum bipartite matching (augmenting paths)      |
//! | `max_flow_bfs`         | Ford-Fulkerson with BFS (Edmonds-Karp)             |
//!
//! ## Tower bridges
//!
//! ```text
//! down → l020 (sets — vertices/edges as sets)
//! down → l000 (integers — vertex IDs, capacities)
//! lateral → l040/graph_laplacian (spectral view of the same graph)
//! up → l097/sbe/spectral (graph Laplacian eigensystem)
//! ```

use std::collections::{HashSet, VecDeque};

// ---------------------------------------------------------------------------
// 0. Adjacency List type alias
// ---------------------------------------------------------------------------

/// Adjacency list representation: `adj[u]` = list of neighbours of u.
pub type AdjList = Vec<Vec<usize>>;

// ---------------------------------------------------------------------------
// 1. Graph Density
// ---------------------------------------------------------------------------

/// Graph density = |E| / max_edges, where max_edges = n(n-1)/2.
///
/// Returns 0 for n ≤ 1. Errors if edges > max_edges.
pub fn graph_density(n: usize, edges: usize) -> Result<f64, String> {
    if n <= 1 {
        return Ok(0.0);
    }
    let max_e = n * (n - 1) / 2;
    if edges > max_e {
        return Err(format!("edges {} > max_edges {}", edges, max_e));
    }
    Ok(edges as f64 / max_e as f64)
}

// ---------------------------------------------------------------------------
// 2. Connectivity (BFS via std::iter::from_fn)
// ---------------------------------------------------------------------------

/// Is the (undirected) graph connected? BFS from vertex 0.
///
/// Uses standard BFS loop to check reachability.
pub fn is_connected(adj: &AdjList) -> bool {
    let n = adj.len();
    if n == 0 {
        return true;
    }

    let mut visited = vec![false; n];
    let mut queue = VecDeque::new();
    queue.push_back(0);
    visited[0] = true;

    let mut visit_count = 0usize;

    while let Some(u) = queue.pop_front() {
        visit_count += 1;
        for &v in &adj[u] {
            if !visited[v] {
                visited[v] = true;
                queue.push_back(v);
            }
        }
    }

    visit_count == n
}

// ---------------------------------------------------------------------------
// 3. Connected Components (Union-Find, iterator-based)
// ---------------------------------------------------------------------------

/// Number of connected components via Union-Find.
///
/// Returns `(n_components, component_id_per_vertex)`.
///
/// Uses fold over edges to perform union, then fold over vertices to assign labels.
pub fn connected_components(adj: &AdjList) -> (usize, Vec<usize>) {
    let n = adj.len();
    let mut parent: Vec<usize> = (0..n).collect();

    // Path-compressed find (recursive, but Rust handles this)
    fn find(parent: &mut [usize], x: usize) -> usize {
        if parent[x] != x {
            parent[x] = find(parent, parent[x]);
        }
        parent[x]
    }

    // Union phase: fold over all (u, v) edges
    (0..n)
        .flat_map(|u| adj[u].iter().map(move |&v| (u, v)))
        .for_each(|(u, v)| {
            let ru = find(&mut parent, u);
            let rv = find(&mut parent, v);
            if ru != rv {
                parent[ru] = rv;
            }
        });

    // Label normalization: fold over 0..n to assign component IDs
    let (count, _, comp) = (0..n).fold(
        (0usize, vec![n; n], vec![0usize; n]),
        |(mut count, mut label, mut comp), i| {
            let root = find(&mut parent, i);
            if label[root] == n {
                label[root] = count;
                count += 1;
            }
            comp[i] = label[root];
            (count, label, comp)
        },
    );

    (count, comp)
}

// ---------------------------------------------------------------------------
// 4. 2-Coloring / Bipartite Check (BFS via from_fn)
// ---------------------------------------------------------------------------

/// Check if the graph is bipartite using BFS 2-coloring.
///
/// Returns `Some((side_a, side_b))` if bipartite, `None` if odd cycle found.
///
/// Uses standard BFS loop with early-return on odd cycle detection.
pub fn bipartite_check(adj: &AdjList) -> Option<(Vec<usize>, Vec<usize>)> {
    let n = adj.len();
    let mut color = vec![usize::MAX; n];
    let mut a = Vec::new();
    let mut b = Vec::new();

    for start in 0..n {
        if color[start] != usize::MAX {
            continue;
        }

        color[start] = 0;
        a.push(start);
        let mut queue = VecDeque::new();
        queue.push_back(start);

        // BFS loop with odd cycle detection
        while let Some(u) = queue.pop_front() {
            for &v in &adj[u] {
                if color[v] == usize::MAX {
                    color[v] = 1 - color[u];
                    if color[v] == 0 {
                        a.push(v);
                    } else {
                        b.push(v);
                    }
                    queue.push_back(v);
                } else if color[v] == color[u] {
                    // Odd cycle detected
                    return None;
                }
            }
        }
    }

    Some((a, b))
}

// ---------------------------------------------------------------------------
// 5. Greedy Graph Colouring (iterator chains)
// ---------------------------------------------------------------------------

/// Greedy graph colouring (iteration order: vertex 0, 1, ..., n-1).
///
/// Returns a colouring vector: `color[v]` = assigned colour (0-indexed).
/// The number of colours used ≤ max_degree + 1.
///
/// Uses fold over vertices, with inner iterator to find forbidden colors.
pub fn greedy_coloring(adj: &AdjList) -> Vec<usize> {
    let n = adj.len();

    (0..n).fold(vec![usize::MAX; n], |mut color, u| {
        // Collect forbidden colors from neighbors via fold into HashSet
        let forbidden: HashSet<usize> = adj[u]
            .iter()
            .filter_map(|&v| {
                let c = color[v];
                if c != usize::MAX {
                    Some(c)
                } else {
                    None
                }
            })
            .collect();

        // Find smallest available color (already iterator-based)
        color[u] = (0..).find(|c| !forbidden.contains(c)).unwrap();
        color
    })
}

// ---------------------------------------------------------------------------
// 6. Maximum Bipartite Matching (augmenting paths, iterator-based)
// ---------------------------------------------------------------------------

/// Maximum bipartite matching.
///
/// `adj`: adjacency list of the LEFT side only (adj[u] = neighbours on right side).
/// `n_right`: size of the right side.
///
/// Returns `(matching_size, match_l, match_r)` where `match_l[u]` = right vertex
/// matched to u (or `None`), and vice versa.
///
/// Uses fold over left vertices, with recursive augment using iterator find.
pub fn max_bipartite_matching(
    adj: &[Vec<usize>],
    n_right: usize,
) -> (usize, Vec<Option<usize>>, Vec<Option<usize>>) {
    let n_left = adj.len();

    // Augment: find augmenting path from u using standard loop
    fn augment(
        u: usize,
        adj: &[Vec<usize>],
        match_r: &mut [Option<usize>],
        visited: &mut [bool],
    ) -> bool {
        for &v in &adj[u] {
            if visited[v] {
                continue;
            }
            visited[v] = true;
            let prev = match_r[v];
            let can_augment = prev.is_none() || augment(prev.unwrap(), adj, match_r, visited);
            if can_augment {
                match_r[v] = Some(u);
                return true;
            }
        }
        false
    }

    // Fold over left vertices to build matching
    let (size, match_r) = (0..n_left).fold(
        (0usize, vec![None; n_right]),
        |(mut size, mut match_r), u| {
            let mut visited = vec![false; n_right];
            if augment(u, adj, &mut match_r, &mut visited) {
                size += 1;
            }
            (size, match_r)
        },
    );

    // Reconstruct match_l via iterator enumeration
    let match_l: Vec<Option<usize>> =
        (0..n_left)
            .map(|u| {
                match_r.iter().enumerate().find_map(|(v, &matched_u)| {
                    if matched_u == Some(u) {
                        Some(v)
                    } else {
                        None
                    }
                })
            })
            .collect();

    (size, match_l, match_r)
}

// ---------------------------------------------------------------------------
// 7. Max Flow — Edmonds-Karp (Ford-Fulkerson with BFS, iterator-based)
// ---------------------------------------------------------------------------

/// Maximum flow from `source` to `sink` using Edmonds-Karp.
///
/// `capacity[u][v]` = edge capacity (0 if no edge).
/// Returns the max flow value.
///
/// Uses standard BFS loops for path finding and augmentation.
pub fn max_flow_edmonds_karp(capacity: &mut Vec<Vec<i64>>, source: usize, sink: usize) -> i64 {
    let n = capacity.len();
    let mut total_flow = 0i64;

    // Outer loop: repeatedly find augmenting paths
    loop {
        // BFS to find augmenting path
        let mut parent = vec![usize::MAX; n];
        parent[source] = source;
        let mut queue = VecDeque::new();
        queue.push_back(source);

        // BFS loop
        while let Some(u) = queue.pop_front() {
            if u == sink {
                break;
            }
            for v in 0..n {
                if parent[v] == usize::MAX && capacity[u][v] > 0 {
                    parent[v] = u;
                    queue.push_back(v);
                }
            }
        }

        // No augmenting path found
        if parent[sink] == usize::MAX {
            break;
        }

        // Collect path via backward traversal from sink to source
        let path: Vec<usize> =
            std::iter::successors(
                Some(sink),
                |&v| {
                    if v == source {
                        None
                    } else {
                        Some(parent[v])
                    }
                },
            )
            .collect();

        // Extract edges as (u, v) pairs from the path
        let path_edges: Vec<(usize, usize)> = path
            .windows(2)
            .map(|w| (w[1], w[0])) // (u, v) where edge is u -> v
            .collect();

        // Find bottleneck: minimum capacity along path edges
        let path_flow = path_edges
            .iter()
            .map(|&(u, v)| capacity[u][v])
            .min()
            .unwrap_or(0);

        if path_flow == 0 {
            break;
        }

        // Update residual capacities
        for &(u, v) in &path_edges {
            capacity[u][v] -= path_flow;
            capacity[v][u] += path_flow;
        }

        total_flow += path_flow;
    }

    total_flow
}

// ---------------------------------------------------------------------------
// 8. Tests
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;

    fn triangle() -> AdjList {
        vec![vec![1, 2], vec![0, 2], vec![0, 1]]
    }

    fn path_3() -> AdjList {
        // 0 - 1 - 2
        vec![vec![1], vec![0, 2], vec![1]]
    }

    fn two_components() -> AdjList {
        // {0-1} and {2-3}
        vec![vec![1], vec![0], vec![3], vec![2]]
    }

    // --- Density ---

    #[test]
    fn test_density_complete_graph() {
        // K₃: n=3, edges=3, max_e=3 → density = 1
        assert!((graph_density(3, 3).unwrap() - 1.0).abs() < 1e-14);
    }

    #[test]
    fn test_density_empty_graph() {
        assert_eq!(graph_density(3, 0).unwrap(), 0.0);
    }

    #[test]
    fn test_density_path() {
        // Path on 4 vertices: |E|=3, max_e=6 → 0.5
        assert!((graph_density(4, 3).unwrap() - 0.5).abs() < 1e-14);
    }

    #[test]
    fn test_density_too_many_edges() {
        assert!(graph_density(3, 4).is_err());
    }

    // --- Connectivity ---

    #[test]
    fn test_is_connected_triangle() {
        assert!(is_connected(&triangle()));
    }

    #[test]
    fn test_is_connected_two_components() {
        assert!(!is_connected(&two_components()));
    }

    // --- Connected components ---

    #[test]
    fn test_components_path_is_one() {
        let (k, _) = connected_components(&path_3());
        assert_eq!(k, 1);
    }

    #[test]
    fn test_components_two_isolated() {
        let (k, comp) = connected_components(&two_components());
        assert_eq!(k, 2);
        assert_ne!(
            comp[0], comp[2],
            "Vertices 0 and 2 should be in different components"
        );
        assert_eq!(
            comp[0], comp[1],
            "Vertices 0 and 1 should be in same component"
        );
    }

    // --- Bipartite check ---

    #[test]
    fn test_bipartite_path_is_bipartite() {
        assert!(bipartite_check(&path_3()).is_some());
    }

    #[test]
    fn test_bipartite_triangle_is_not() {
        // Triangle has odd cycle → not bipartite
        assert!(bipartite_check(&triangle()).is_none());
    }

    #[test]
    fn test_bipartite_square_is_bipartite() {
        // 4-cycle: 0-1-2-3-0
        let sq = vec![vec![1usize, 3], vec![0, 2], vec![1, 3], vec![2, 0]];
        assert!(bipartite_check(&sq).is_some());
    }

    // --- Greedy colouring ---

    #[test]
    fn test_coloring_triangle_needs_3_colors() {
        let c = greedy_coloring(&triangle());
        let n_colors = *c.iter().max().unwrap() + 1;
        assert_eq!(n_colors, 3, "Triangle needs 3 colours");
    }

    #[test]
    fn test_coloring_path_needs_2_colors() {
        let c = greedy_coloring(&path_3());
        let n_colors = *c.iter().max().unwrap() + 1;
        assert!(n_colors <= 2, "Path graph is 2-colorable");
    }

    #[test]
    fn test_coloring_validity() {
        let adj = triangle();
        let c = greedy_coloring(&adj);
        adj.iter().enumerate().for_each(|(u, neighbors)| {
            neighbors.iter().for_each(|&v| {
                assert_ne!(c[u], c[v], "Edge {}-{} has same colour!", u, v);
            });
        });
    }

    // --- Bipartite matching ---

    #[test]
    fn test_matching_complete_bipartite_k22() {
        // L={0,1} R={0,1} all edges present → matching = 2
        let adj = vec![vec![0usize, 1], vec![0, 1]];
        let (size, _, _) = max_bipartite_matching(&adj, 2);
        assert_eq!(size, 2);
    }

    #[test]
    fn test_matching_star_on_right() {
        // All left nodes connect only to right node 0 → matching = 1
        let adj = vec![vec![0usize], vec![0], vec![0]];
        let (size, _, _) = max_bipartite_matching(&adj, 1);
        assert_eq!(size, 1);
    }

    // --- Max flow ---

    #[test]
    fn test_max_flow_simple_path() {
        // 0 →(cap=5) 1 →(cap=3) 2: max flow = 3
        let mut cap = vec![vec![0i64; 3]; 3];
        cap[0][1] = 5;
        cap[1][2] = 3;
        assert_eq!(max_flow_edmonds_karp(&mut cap, 0, 2), 3);
    }

    #[test]
    fn test_max_flow_two_parallel_paths() {
        // 0 → 1 → 3 (cap 2) and 0 → 2 → 3 (cap 3): max flow = 5
        let mut cap = vec![vec![0i64; 4]; 4];
        cap[0][1] = 10;
        cap[1][3] = 2;
        cap[0][2] = 10;
        cap[2][3] = 3;
        assert_eq!(max_flow_edmonds_karp(&mut cap, 0, 3), 5);
    }

    #[test]
    fn test_max_flow_no_path() {
        let mut cap = vec![vec![0i64; 3]; 3];
        // No edges between 0 and 2
        assert_eq!(max_flow_edmonds_karp(&mut cap, 0, 2), 0);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l040__graphthry.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__graphthry.rs bytes=10540 sha256=bcaed014898746d94ddebaf26f7d03e3a991f583c6dd87bcc65745fe483a6569

use std::collections::{HashSet, VecDeque};

pub type AdjList = Vec<Vec<usize>>;

pub fn graph_density(n: usize, edges: usize) -> Result<f64, String> {
    if n <= 1 {
        return Ok(0.0);
    }
    let max_e = n * (n - 1) / 2;
    if edges > max_e {
        return Err(format!("edges {} > max_edges {}", edges, max_e));
    }
    Ok(edges as f64 / max_e as f64)
}

pub fn is_connected(adj: &AdjList) -> bool {
    let n = adj.len();
    if n == 0 {
        return true;
    }

    let mut visited = vec![false; n];
    let mut queue = VecDeque::new();
    queue.push_back(0);
    visited[0] = true;

    let mut visit_count = 0usize;

    while let Some(u) = queue.pop_front() {
        visit_count += 1;
        for &v in &adj[u] {
            if !visited[v] {
                visited[v] = true;
                queue.push_back(v);
            }
        }
    }

    visit_count == n
}

pub fn connected_components(adj: &AdjList) -> (usize, Vec<usize>) {
    let n = adj.len();
    let mut parent: Vec<usize> = (0..n).collect();

    fn find(parent: &mut [usize], x: usize) -> usize {
        if parent[x] != x {
            parent[x] = find(parent, parent[x]);
        }
        parent[x]
    }

    (0..n)
        .flat_map(|u| adj[u].iter().map(move |&v| (u, v)))
        .for_each(|(u, v)| {
            let ru = find(&mut parent, u);
            let rv = find(&mut parent, v);
            if ru != rv {
                parent[ru] = rv;
            }
        });

    let (count, _, comp) = (0..n).fold(
        (0usize, vec![n; n], vec![0usize; n]),
        |(mut count, mut label, mut comp), i| {
            let root = find(&mut parent, i);
            if label[root] == n {
                label[root] = count;
                count += 1;
            }
            comp[i] = label[root];
            (count, label, comp)
        },
    );

    (count, comp)
}

pub fn bipartite_check(adj: &AdjList) -> Option<(Vec<usize>, Vec<usize>)> {
    let n = adj.len();
    let mut color = vec![usize::MAX; n];
    let mut a = Vec::new();
    let mut b = Vec::new();

    for start in 0..n {
        if color[start] != usize::MAX {
            continue;
        }

        color[start] = 0;
        a.push(start);
        let mut queue = VecDeque::new();
        queue.push_back(start);

        while let Some(u) = queue.pop_front() {
            for &v in &adj[u] {
                if color[v] == usize::MAX {
                    color[v] = 1 - color[u];
                    if color[v] == 0 {
                        a.push(v);
                    } else {
                        b.push(v);
                    }
                    queue.push_back(v);
                } else if color[v] == color[u] {
                    return None;
                }
            }
        }
    }

    Some((a, b))
}

pub fn greedy_coloring(adj: &AdjList) -> Vec<usize> {
    let n = adj.len();

    (0..n).fold(vec![usize::MAX; n], |mut color, u| {
        let forbidden: HashSet<usize> = adj[u]
            .iter()
            .filter_map(|&v| {
                let c = color[v];
                if c != usize::MAX {
                    Some(c)
                } else {
                    None
                }
            })
            .collect();

        color[u] = (0..).find(|c| !forbidden.contains(c)).unwrap();
        color
    })
}

pub fn max_bipartite_matching(
    adj: &[Vec<usize>],
    n_right: usize,
) -> (usize, Vec<Option<usize>>, Vec<Option<usize>>) {
    let n_left = adj.len();

    fn augment(
        u: usize,
        adj: &[Vec<usize>],
        match_r: &mut [Option<usize>],
        visited: &mut [bool],
    ) -> bool {
        for &v in &adj[u] {
            if visited[v] {
                continue;
            }
            visited[v] = true;
            let prev = match_r[v];
            let can_augment = prev.is_none() || augment(prev.unwrap(), adj, match_r, visited);
            if can_augment {
                match_r[v] = Some(u);
                return true;
            }
        }
        false
    }

    let (size, match_r) = (0..n_left).fold(
        (0usize, vec![None; n_right]),
        |(mut size, mut match_r), u| {
            let mut visited = vec![false; n_right];
            if augment(u, adj, &mut match_r, &mut visited) {
                size += 1;
            }
            (size, match_r)
        },
    );

    let match_l: Vec<Option<usize>> =
        (0..n_left)
            .map(|u| {
                match_r.iter().enumerate().find_map(|(v, &matched_u)| {
                    if matched_u == Some(u) {
                        Some(v)
                    } else {
                        None
                    }
                })
            })
            .collect();

    (size, match_l, match_r)
}

pub fn max_flow_edmonds_karp(capacity: &mut Vec<Vec<i64>>, source: usize, sink: usize) -> i64 {
    let n = capacity.len();
    let mut total_flow = 0i64;

    loop {
        let mut parent = vec![usize::MAX; n];
        parent[source] = source;
        let mut queue = VecDeque::new();
        queue.push_back(source);

        while let Some(u) = queue.pop_front() {
            if u == sink {
                break;
            }
            for v in 0..n {
                if parent[v] == usize::MAX && capacity[u][v] > 0 {
                    parent[v] = u;
                    queue.push_back(v);
                }
            }
        }

        if parent[sink] == usize::MAX {
            break;
        }

        let path: Vec<usize> =
            std::iter::successors(
                Some(sink),
                |&v| {
                    if v == source {
                        None
                    } else {
                        Some(parent[v])
                    }
                },
            )
            .collect();

        let path_edges: Vec<(usize, usize)> = path
            .windows(2)
            .map(|w| (w[1], w[0])) // (u, v) where edge is u -> v
            .collect();

        let path_flow = path_edges
            .iter()
            .map(|&(u, v)| capacity[u][v])
            .min()
            .unwrap_or(0);

        if path_flow == 0 {
            break;
        }

        for &(u, v) in &path_edges {
            capacity[u][v] -= path_flow;
            capacity[v][u] += path_flow;
        }

        total_flow += path_flow;
    }

    total_flow
}

#[cfg(test)]
mod tests {
    use super::*;

    fn triangle() -> AdjList {
        vec![vec![1, 2], vec![0, 2], vec![0, 1]]
    }

    fn path_3() -> AdjList {
        vec![vec![1], vec![0, 2], vec![1]]
    }

    fn two_components() -> AdjList {
        vec![vec![1], vec![0], vec![3], vec![2]]
    }

    #[test]
    fn test_density_complete_graph() {
        assert!((graph_density(3, 3).unwrap() - 1.0).abs() < 1e-14);
    }

    #[test]
    fn test_density_empty_graph() {
        assert_eq!(graph_density(3, 0).unwrap(), 0.0);
    }

    #[test]
    fn test_density_path() {
        assert!((graph_density(4, 3).unwrap() - 0.5).abs() < 1e-14);
    }

    #[test]
    fn test_density_too_many_edges() {
        assert!(graph_density(3, 4).is_err());
    }

    #[test]
    fn test_is_connected_triangle() {
        assert!(is_connected(&triangle()));
    }

    #[test]
    fn test_is_connected_two_components() {
        assert!(!is_connected(&two_components()));
    }

    #[test]
    fn test_components_path_is_one() {
        let (k, _) = connected_components(&path_3());
        assert_eq!(k, 1);
    }

    #[test]
    fn test_components_two_isolated() {
        let (k, comp) = connected_components(&two_components());
        assert_eq!(k, 2);
        assert_ne!(
            comp[0], comp[2],
            "Vertices 0 and 2 should be in different components"
        );
        assert_eq!(
            comp[0], comp[1],
            "Vertices 0 and 1 should be in same component"
        );
    }

    #[test]
    fn test_bipartite_path_is_bipartite() {
        assert!(bipartite_check(&path_3()).is_some());
    }

    #[test]
    fn test_bipartite_triangle_is_not() {
        assert!(bipartite_check(&triangle()).is_none());
    }

    #[test]
    fn test_bipartite_square_is_bipartite() {
        let sq = vec![vec![1usize, 3], vec![0, 2], vec![1, 3], vec![2, 0]];
        assert!(bipartite_check(&sq).is_some());
    }

    #[test]
    fn test_coloring_triangle_needs_3_colors() {
        let c = greedy_coloring(&triangle());
        let n_colors = *c.iter().max().unwrap() + 1;
        assert_eq!(n_colors, 3, "Triangle needs 3 colours");
    }

    #[test]
    fn test_coloring_path_needs_2_colors() {
        let c = greedy_coloring(&path_3());
        let n_colors = *c.iter().max().unwrap() + 1;
        assert!(n_colors <= 2, "Path graph is 2-colorable");
    }

    #[test]
    fn test_coloring_validity() {
        let adj = triangle();
        let c = greedy_coloring(&adj);
        adj.iter().enumerate().for_each(|(u, neighbors)| {
            neighbors.iter().for_each(|&v| {
                assert_ne!(c[u], c[v], "Edge {}-{} has same colour!", u, v);
            });
        });
    }

    #[test]
    fn test_matching_complete_bipartite_k22() {
        let adj = vec![vec![0usize, 1], vec![0, 1]];
        let (size, _, _) = max_bipartite_matching(&adj, 2);
        assert_eq!(size, 2);
    }

    #[test]
    fn test_matching_star_on_right() {
        let adj = vec![vec![0usize], vec![0], vec![0]];
        let (size, _, _) = max_bipartite_matching(&adj, 1);
        assert_eq!(size, 1);
    }

    #[test]
    fn test_max_flow_simple_path() {
        let mut cap = vec![vec![0i64; 3]; 3];
        cap[0][1] = 5;
        cap[1][2] = 3;
        assert_eq!(max_flow_edmonds_karp(&mut cap, 0, 2), 3);
    }

    #[test]
    fn test_max_flow_two_parallel_paths() {
        let mut cap = vec![vec![0i64; 4]; 4];
        cap[0][1] = 10;
        cap[1][3] = 2;
        cap[0][2] = 10;
        cap[2][3] = 3;
        assert_eq!(max_flow_edmonds_karp(&mut cap, 0, 3), 5);
    }

    #[test]
    fn test_max_flow_no_path() {
        let mut cap = vec![vec![0i64; 3]; 3];
        assert_eq!(max_flow_edmonds_karp(&mut cap, 0, 2), 0);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__graphthry.rs
