//! Finite controls for the stake menu and the two readings of graph neighbourhoods.
use checks_g07::check_leibnizian_graph::{
    absolute_indifference, adjacency, asymmetric, ball, class_representatives, connected, k_table,
    marked_iso, Adj,
};
use num_rational::BigRational;
use num_traits::Zero;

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

// Equations (1), (2) and (4): coefficient d counts ordered summands sqrt(d)
// in the first variety. For binary rows, squared Euclidean distance is Hamming distance.
fn first_variety(graph: &Adj) -> Vec<usize> {
    let mut terms = vec![0; graph.len() + 1];
    for (i, row) in graph.iter().enumerate() {
        for (j, other) in graph.iter().enumerate() {
            if i != j {
                terms[row.iter().zip(other).filter(|(a, b)| a != b).count()] += 1;
            }
        }
    }
    terms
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
        first_variety(&adjacency(3, &[(0, 1), (1, 2)])),
        vec![2, 0, 0, 4]
    );
    for n in 2..=6 {
        let mut changed_pairs = 0;
        let mut best = None;
        let mut best_graph = None;
        let representatives = class_representatives(n);
        for edges in &representatives {
            let graph = adjacency(n, edges);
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
                    assert!(v >= BigRational::new(n.into(), (n - 1).into()));
                    assert!(v <= BigRational::from_integer(n.into()));
                    if best.as_ref().is_none_or(|b| v > *b) {
                        best = Some(v);
                        best_graph = Some(edges);
                    }
                }
            }
        }
        if n < 6 {
            assert!(best.is_none());
        } else {
            assert_eq!(best, Some(BigRational::from_integer(6.into())));
        }
        println!(
            "n={n} classes={} changed_pairs={changed_pairs} maximum={best:?} graph={best_graph:?}",
            representatives.len()
        );
    }
}
