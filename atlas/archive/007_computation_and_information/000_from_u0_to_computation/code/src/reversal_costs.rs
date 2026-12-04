use std::collections::VecDeque;

type Edge = (usize, usize);

fn petersen() -> Vec<Edge> {
    (0..5)
        .flat_map(|v| [(v, (v + 1) % 5), (v, v + 5), (v + 5, (v + 2) % 5 + 5)])
        .collect()
}

fn cut(edges: &[Edge], mask: usize) -> usize {
    edges.iter().filter(|&&(u, v)| ((mask >> u) ^ (mask >> v)) & 1 != 0).count()
}

fn reachable(start: usize, width: usize, allowed: impl Fn(usize) -> bool) -> Vec<bool> {
    let mut seen = vec![false; 1 << width];
    let mut queue = VecDeque::new();
    if allowed(start) {
        queue.push_back(start);
        seen[start] = true;
    }
    while let Some(state) = queue.pop_front() {
        for bit in 0..width {
            let next = state ^ (1 << bit);
            if !seen[next] && allowed(next) {
                seen[next] = true;
                queue.push_back(next);
            }
        }
    }
    seen
}

#[test]
fn petersen_cut_threshold_is_six() {
    let edges = petersen();
    let mut minimum = [usize::MAX; 11];
    for mask in 0usize..1024 {
        let vertices = mask.count_ones() as usize;
        minimum[vertices] = minimum[vertices].min(cut(&edges, mask));
    }
    assert_eq!(minimum, [0, 3, 4, 5, 6, 5, 6, 5, 4, 3, 0]);
    let cost = |m| cut(&edges, m);
    assert!(!reachable(0, 10, |m| cost(m) <= 5)[1023]);
    assert!(reachable(0, 10, |m| cost(m) <= 6)[1023]);
}

// Endpoint labels occupy the two low bits. Each row requires at least two
// different values among its three positions.
const ROWS: [[usize; 3]; 10] = [
    [3, 4, 5], [6, 7, 8], [1, 4, 7], [2, 5, 8], [0, 4, 8],
    [1, 5, 6], [2, 3, 7], [0, 5, 7], [1, 3, 8], [2, 4, 6],
];

fn defect(state: usize) -> usize {
    let bit = |j: usize| (state >> j) & 1;
    ROWS.iter().filter(|&&[a, b, c]| bit(a) == bit(b) && bit(a) == bit(c)).count()
}

#[test]
fn optimal_private_choices_and_single_block_walk() {
    let mut hist = [[0; 11]; 4];
    for state in 0..512 {
        hist[state & 3][defect(state)] += 1;
    }
    for (ends, counts) in hist.iter().enumerate() {
        let unequal = (ends & 1) != (ends >> 1);
        let minimum = counts.iter().position(|&n| n > 0).unwrap();
        assert_eq!(minimum, usize::from(unequal));
        assert_eq!(counts[minimum], if unequal { 15 } else { 1 });
    }
    let poles: Vec<_> = (0..512).filter(|&x| defect(x) == 0).collect();
    assert_eq!(poles, [79, 432]);
    assert!(!reachable(79, 9, |m| defect(m) == 0)[432]);
    assert!(reachable(79, 9, |m| defect(m) <= 1)[432]);
    let mut m = 79;
    for bit in [1, 4, 2, 5, 0, 7, 3, 6, 8] {
        m ^= 1 << bit;
        assert!(defect(m) <= 1);
    }
    assert_eq!(m, 432);
}

fn lookup(store: &[(usize, bool)], key: usize, comparisons: &mut usize) -> Option<bool> {
    for &(stored, value) in store.iter().rev() {
        *comparisons += 1;
        if stored == key {
            return Some(value);
        }
    }
    None
}

fn closure_coloring_comparisons(vertices: usize, edges: &[Edge]) -> usize {
    let mut adj = vec![Vec::new(); vertices];
    for &(u, v) in edges {
        adj[u].push(v);
        adj[v].push(u);
    }
    let mut store = Vec::new();
    let mut cmp = 0;
    for root in 0..vertices {
        if lookup(&store, root, &mut cmp).is_some() {
            continue;
        }
        store.push((root, false));
        let mut stack = vec![(root, false)];
        while let Some((u, color)) = stack.pop() {
            for &v in &adj[u] {
                if lookup(&store, v, &mut cmp).is_none() {
                    store.push((v, !color));
                    stack.push((v, !color));
                }
            }
        }
    }
    for &(u, v) in edges {
        let left = lookup(&store, u, &mut cmp);
        let right = lookup(&store, v, &mut cmp);
        assert_ne!(left, right);
    }
    cmp
}

#[test]
fn closure_visits_and_key_comparisons() {
    for n in 0usize..=32 {
        assert_eq!(closure_coloring_comparisons(n, &[]), n * n.saturating_sub(1) / 2);
    }
    assert_eq!(closure_coloring_comparisons(8, &[(6, 7)]), 34);
}
