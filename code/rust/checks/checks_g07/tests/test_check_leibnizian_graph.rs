//! Tests for the check_leibnizian_graph module. FINITE_COMPUTATION at the stated bounds.

use checks_g07::check_leibnizian_graph as m;
use std::sync::OnceLock;

fn res() -> &'static m::Report {
    static R: OnceLock<m::Report> = OnceLock::new();
    R.get_or_init(m::run)
}

// Numbers of graphs and of connected graphs on n vertices up to relabelling, n = 1..6.
const CLASSES: [u64; 6] = [1, 2, 4, 11, 34, 156];
const CONNECTED: [u64; 6] = [1, 1, 2, 6, 21, 112];

fn permutations(items: &[usize]) -> Vec<Vec<usize>> {
    if items.is_empty() {
        return vec![vec![]];
    }
    let mut out = Vec::new();
    for k in 0..items.len() {
        let mut rest = items.to_vec();
        let head = rest.remove(k);
        for mut tail in permutations(&rest) {
            tail.insert(0, head);
            out.push(tail);
        }
    }
    out
}

/// Independent rule: count the vertex permutations that keep adjacency.
fn symmetries_by_all_permutations(adj: &m::Adj) -> usize {
    let n = adj.len();
    let all: Vec<usize> = (0..n).collect();
    permutations(&all)
        .into_iter()
        .filter(|p| (0..n).all(|a| (0..n).all(|b| adj[p[a]][p[b]] == adj[a][b])))
        .count()
}

/// Independent rule: no bijection of the m-step neighbourhoods sends i to j and keeps
/// adjacency. Uses breadth-first distances and every permutation of the target.
fn told_apart_by_all_bijections(adj: &m::Adj, i: usize, j: usize, steps: usize) -> bool {
    let n = adj.len();
    let reach = |s: usize| -> Vec<usize> {
        let mut dist = vec![usize::MAX; n];
        dist[s] = 0;
        let mut frontier = vec![s];
        while !frontier.is_empty() {
            let mut nxt = Vec::new();
            for &u in &frontier {
                for v in 0..n {
                    if adj[u][v] && dist[v] == usize::MAX {
                        dist[v] = dist[u] + 1;
                        nxt.push(v);
                    }
                }
            }
            frontier = nxt;
        }
        (0..n).filter(|&v| dist[v] <= steps).collect()
    };
    let (src, dst) = (reach(i), reach(j));
    if src.len() != dst.len() {
        return true;
    }
    for image in permutations(&dst) {
        let mut f = vec![usize::MAX; n];
        for (a, b) in src.iter().zip(image.iter()) {
            f[*a] = *b;
        }
        if f[i] == j && src.iter().all(|&a| src.iter().all(|&b| adj[a][b] == adj[f[a]][f[b]])) {
            return false;
        }
    }
    true
}

#[test]
fn verdict() {
    assert_eq!(res().verdict, "PASS");
}

/// Review of 2026-11-12: the ends of 0 - 1 - 2 are exchanged by a symmetry, so the total
/// reading refuses them an absolute indifference; the partial reading did not.
#[test]
fn path3_ends_have_no_absolute_indifference() {
    let row = &res().path3_regression;
    assert!(row.ok, "{row:?}");
    assert_eq!(row.total_reading, vec![None, Some(1), None]);
    assert_eq!(row.partial_reading, vec![Some(1), Some(1), Some(1)]);
    assert_eq!(res().negative_cases["absolute_indifference_for_an_end_of_the_path_0_1_2"], "REFUSED");
    let adj = m::adjacency(3, &[(0, 1), (1, 2)]);
    for steps in 0..4 {
        assert!(!told_apart_by_all_bijections(&adj, 0, 2, steps));
    }
    assert!(told_apart_by_all_bijections(&adj, 0, 1, 1));
}

#[test]
fn class_counts() {
    for n in 1..7 {
        let row = &res().per_n[&n.to_string()];
        assert_eq!(row.classes, CLASSES[n - 1], "{n}");
        assert_eq!(row.connected, CONNECTED[n - 1], "{n}");
    }
}

#[test]
fn no_disagreement() {
    for n in 1..7 {
        let row = &res().per_n[&n.to_string()];
        assert_eq!(row.connected_disagreements, 0, "{n}");
        assert_eq!(row.all_disagreements, 0, "{n}");
        assert_eq!(row.reading_separates_but_symmetric, 0, "{n}");
    }
}

#[test]
fn asymmetric_against_all_permutations() {
    for n in 1..7 {
        let mut count = 0;
        for edges in m::class_representatives(n) {
            let adj = m::adjacency(n, &edges);
            let alone = symmetries_by_all_permutations(&adj) == 1;
            assert_eq!(alone, m::asymmetric(&adj), "{edges:?}");
            count += (alone && m::connected(&adj)) as u64;
        }
        assert_eq!(count, res().per_n[&n.to_string()].connected_asymmetric, "{n}");
    }
}

#[test]
fn told_apart_against_all_bijections_on_five_vertices() {
    for edges in m::class_representatives(5) {
        let adj = m::adjacency(5, &edges);
        for i in 0..5 {
            for j in 0..5 {
                if i == j {
                    continue;
                }
                let k = m::relative_indifference(&adj, i, j);
                let first = (0..6).find(|&s| told_apart_by_all_bijections(&adj, i, j, s));
                assert_eq!(k, first, "{edges:?} {i} {j}");
            }
        }
    }
}

#[test]
fn twelve_vertex_graph() {
    let t = &res().twelve_vertex_graph;
    assert_eq!((t.edges, t.neighbours_each.clone()), (18, vec![3]));
    assert!(t.connected && t.asymmetric && t.told_apart);
    assert_eq!(t.parts_reading_a, 1);
    assert!(t.parts_reading_b < 12);
}

#[test]
fn variety_bound_is_reached_only_at_six() {
    assert_eq!(res().per_n["6"].largest_variety.as_deref(), Some("6"));
    for n in 1..6 {
        assert!(res().per_n[&n.to_string()].largest_variety.is_none(), "{n}");
    }
}

/// A symmetric graph must not be reported as told apart; a broken edge list of the
/// 12-vertex graph must not pass its degree check.
#[test]
fn broken_inputs_are_noticed() {
    let square = m::adjacency(4, &[(0, 1), (1, 2), (2, 3), (3, 0)]);
    assert!(!m::asymmetric(&square));
    assert!(m::relative_indifference(&square, 0, 1).is_none());
    let broken = m::adjacency(12, &m::TWELVE[..17]);
    assert_ne!(m::degree_set(&broken), vec![3]);
}
