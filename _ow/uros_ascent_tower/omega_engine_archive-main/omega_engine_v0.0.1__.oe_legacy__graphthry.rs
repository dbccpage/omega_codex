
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
