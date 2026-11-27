//! Finite controls for the stake menu and the two readings of graph neighbourhoods.
use checks_g07::check_leibnizian_graph::{
    absolute_indifference, adjacency, asymmetric, ball, class_representatives, connected, k_table,
    marked_iso, Adj, TWELVE,
};
use num_rational::BigRational;
use num_traits::Zero;
use std::collections::BTreeMap;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Label {
    Apart,
    Same,
    Free,
}

struct Observations {
    equal_profiles: bool,
    sizes: [usize; 2],
    one_orbit: bool,
    classes: usize,
    required: bool,
}

fn verdicts(o: &Observations) -> [Label; 9] {
    use Label::*;
    let [x, y] = o.sizes;
    [
        if o.equal_profiles { Same } else { Apart },
        if x == 0 && y == 0 { Same } else { Apart },
        if o.one_orbit { Same } else { Apart },
        if o.one_orbit { Apart } else { Same },
        if x == y { Same } else { Apart },
        if o.one_orbit && x == y { Same } else { Free },
        if (x == 0) != (y == 0) { Apart } else { Free },
        if o.required { Apart } else { Free },
        if o.classes == 1 { Same } else { Apart },
    ]
}

fn check_stakes() {
    use Label::*;
    let empty = Observations {
        equal_profiles: true,
        sizes: [0, 0],
        one_orbit: true,
        classes: 1,
        required: false,
    };
    assert_eq!(
        verdicts(&empty),
        [Same, Same, Same, Apart, Same, Same, Free, Free, Same]
    );
    let separated = Observations {
        equal_profiles: false,
        sizes: [0, 1],
        one_orbit: false,
        classes: 2,
        required: true,
    };
    assert_eq!(
        verdicts(&separated),
        [Apart, Apart, Apart, Same, Apart, Free, Apart, Apart, Apart]
    );
    assert_eq!(
        verdicts(&Observations {
            sizes: [1, 1],
            ..separated
        })[5],
        Free
    );
    assert_eq!(
        verdicts(&Observations {
            sizes: [1, 2],
            ..empty
        })[5],
        Free
    );
    let mut costs = Vec::new();
    for rule in 0..9 {
        for _measure in 0..2 {
            for validity in [1, 2] {
                for continuation in [0, 1, 1, 2] {
                    let observables = if rule == 5 { 2 } else { 1 };
                    costs.push(3 + observables + 1 + 1 + validity + continuation);
                }
            }
        }
    }
    assert_eq!(costs.len(), 144);
    assert_eq!(costs.iter().min(), Some(&7));
    assert_eq!(costs.iter().filter(|&&c| c == 7).count(), 16);
}

// Two disjoint copies allow the existing marked isomorphism checker to compare
// edge sets that depend on different roots. Only a walk's last edge can reach
// radius m from radius m-1. Edges joining two frontier vertices are excluded.
fn traversed_iso(graph: &Adj, i: usize, j: usize, radius: usize) -> bool {
    let n = graph.len();
    assert!(n <= 15);
    let mut copies = vec![vec![false; 2 * n]; 2 * n];
    for (offset, root) in [(0, i), (n, j)] {
        let inner = if radius == 0 {
            0
        } else {
            ball(graph, root, radius - 1)
        };
        for (a, row) in graph.iter().enumerate() {
            for (b, &edge) in row.iter().enumerate() {
                copies[offset + a][offset + b] = edge && inner & ((1 << a) | (1 << b)) != 0;
            }
        }
    }
    marked_iso(
        &copies,
        ball(graph, i, radius),
        ball(graph, j, radius) << n,
        i,
        n + j,
    )
}

fn variety(graph: &Adj) -> Option<BigRational> {
    let n = graph.len();
    let k = k_table(graph);
    (0..n).try_fold(BigRational::zero(), |sum, i| {
        let r = absolute_indifference(&k, n, i, true)?;
        Some(sum + BigRational::new(1.into(), r.into()))
    })
}

// Count individual walks ending at each vertex, including repeated visits.
fn count_walks(graph: &Adj, vertex: usize, remaining: usize, counts: &mut [usize]) {
    if remaining == 0 {
        counts[vertex] += 1;
        return;
    }
    for (next, &edge) in graph[vertex].iter().enumerate() {
        if edge {
            count_walks(graph, next, remaining - 1, counts);
        }
    }
}

// Compute the view at powers one and two from adjacency and common neighbours.
// For each power p, symmetry gives <row_i, row_j> = (A^(2p))[i,j].
fn first_varieties(graph: &Adj) -> [BTreeMap<usize, usize>; 2] {
    let adjacency: Vec<Vec<usize>> = graph
        .iter()
        .map(|row| row.iter().map(|&edge| usize::from(edge)).collect())
        .collect();
    let common: Vec<Vec<usize>> = graph
        .iter()
        .map(|row| {
            graph
                .iter()
                .map(|other| row.iter().zip(other).filter(|(a, b)| **a && **b).count())
                .collect()
        })
        .collect();
    [(1, adjacency), (2, common)].map(|(power, view)| {
        let mut walks = vec![vec![0; graph.len()]; graph.len()];
        for (root, counts) in walks.iter_mut().enumerate() {
            count_walks(graph, root, 2 * power, counts);
        }
        let mut terms = BTreeMap::new();
        for (i, row) in view.iter().enumerate() {
            for (j, other) in view.iter().enumerate() {
                if i != j {
                    let squared: usize = row
                        .iter()
                        .zip(other)
                        .map(|(a, b)| a.abs_diff(*b).pow(2))
                        .sum();
                    assert_eq!(squared + 2 * walks[i][j], walks[i][i] + walks[j][j]);
                    *terms.entry(squared).or_default() += 1;
                }
            }
        }
        terms
    })
}

fn main() {
    check_stakes();
    let fixture = adjacency(5, &[(0, 1), (1, 2), (2, 0), (2, 3), (3, 4)]);
    assert!(!marked_iso(
        &fixture,
        ball(&fixture, 0, 1),
        ball(&fixture, 3, 1),
        0,
        3
    ));
    assert!(traversed_iso(&fixture, 0, 3, 1));
    assert_eq!(
        first_varieties(&adjacency(3, &[(0, 1), (1, 2)])),
        [
            BTreeMap::from([(0, 2), (3, 4)]),
            BTreeMap::from([(0, 2), (6, 4)])
        ]
    );
    for (n, expected_classes, expected_ordered_changes, expected_eligible) in [
        (2, 2, 0, 0),
        (3, 4, 0, 0),
        (4, 11, 0, 0),
        (5, 34, 20, 0),
        (6, 156, 276, 8),
    ] {
        let mut changed_pairs = 0;
        let mut eligible = 0;
        let mut best = None;
        let mut best_graph = None;
        let representatives = class_representatives(n);
        assert_eq!(representatives.len(), expected_classes);
        for edges in &representatives {
            let graph = adjacency(n, edges);
            for terms in first_varieties(&graph) {
                assert_eq!(terms.values().sum::<usize>(), n * (n - 1));
            }
            let k = k_table(&graph);
            assert_eq!(asymmetric(&graph), k.values().all(Option::is_some));
            for (&(i, j), &induced) in &k {
                assert!(induced.is_none_or(|m| m < n));
                let traversed = (1..=n).find(|&m| !traversed_iso(&graph, i, j, m));
                assert_eq!(induced.is_some(), traversed.is_some());
                changed_pairs += usize::from(induced != traversed);
            }
            if connected(&graph) {
                if let Some(v) = variety(&graph) {
                    eligible += 1;
                    assert!(v >= BigRational::new(n.into(), (n - 1).into()));
                    assert!(v <= BigRational::from_integer(n.into()));
                    if best.as_ref().is_none_or(|b| v > *b) {
                        best = Some(v);
                        best_graph = Some(edges);
                    }
                }
            }
        }
        assert_eq!(changed_pairs, expected_ordered_changes);
        assert_eq!(eligible, expected_eligible);
        if n < 6 {
            assert!(best.is_none());
        } else {
            assert_eq!(best, Some(BigRational::from_integer(6.into())));
        }
        println!(
            "n={n} classes={} changed_pairs={changed_pairs} eligible={eligible} maximum={best:?} graph={best_graph:?}",
            representatives.len()
        );
    }
    // All seven vertices are distinguished at radius one, so the general
    // upper bound V' <= n is sharp here without a seven-vertex census.
    let seven = adjacency(
        7,
        &[
            (0, 4),
            (0, 5),
            (1, 3),
            (1, 4),
            (1, 6),
            (2, 6),
            (3, 4),
            (3, 5),
            (3, 6),
            (4, 5),
            (4, 6),
        ],
    );
    assert!(connected(&seven));
    assert!(k_table(&seven).values().all(|&r| r == Some(1)));
    assert_eq!(variety(&seven), Some(BigRational::from_integer(7.into())));

    // These two distinct roots of the rigid Frucht graph always give the
    // same within-radius counts. By radius four both balls cover the graph.
    let frucht = adjacency(12, &TWELVE);
    assert!(k_table(&frucht).values().all(Option::is_some));
    for (radius, count) in [1, 4, 8, 11, 12].into_iter().enumerate() {
        assert_eq!(ball(&frucht, 0, radius).count_ones(), count);
        assert_eq!(ball(&frucht, 4, radius).count_ones(), count);
    }
}
