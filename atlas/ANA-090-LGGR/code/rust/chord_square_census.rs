//! Volume IX. Enumerate vertex labelings to find all admissible repairs.
//! With --rows, emit the table checked against the Lean face-parity search.
use std::env;

const EDGES: [(u8, u8); 5] = [(0, 1), (1, 3), (0, 2), (2, 3), (0, 3)];

fn induced_edges(vertices: u8) -> u8 {
    EDGES.iter().enumerate().fold(0, |edges, (i, &(a, b))| {
        let parity = ((vertices >> a) ^ (vertices >> b)) & 1;
        edges | (parity << i)
    })
}

fn min_flips(labels: u8, mask: u8) -> Option<u32> {
    (0..16)
        .map(|vertices| labels ^ induced_edges(vertices))
        .filter(|edit| edit & !mask == 0)
        .map(u8::count_ones)
        .min()
}

fn main() {
    let rows = env::args().nth(1).as_deref() == Some("--rows");
    let mut costs = [0; 4]; // zero, one, two, infeasible
    let mut hidden = [0; 4]; // equal finite costs, unequal finite, one feasible, neither
    for labels in 0..32 {
        for mask in 0..32 {
            let cost = min_flips(labels, mask);
            let bucket = match cost {
                Some(n @ 0..=2) => n as usize,
                None => 3,
                Some(n) => panic!("unexpected repair cost {n}"),
            };
            costs[bucket] += 1;
            if rows {
                let value = cost.map_or_else(|| "-".to_string(), |n| n.to_string());
                println!("{labels} {mask} {value}");
            }
            if labels < 16 {
                let other = min_flips(labels | 16, mask);
                hidden[match (cost, other) {
                    (Some(a), Some(b)) if a == b => { assert_eq!(a, 1); 0 }
                    (Some(_), Some(_)) => 1,
                    (None, None) => 3,
                    _ => 2,
                }] += 1;
            }
        }
    }
    assert_eq!(costs, [256, 512, 120, 136]);
    assert_eq!(hidden, [144, 248, 104, 16]);
    if !rows {
        println!("repair census {costs:?}\nhidden-chord pairs {hidden:?}");
    }
}
