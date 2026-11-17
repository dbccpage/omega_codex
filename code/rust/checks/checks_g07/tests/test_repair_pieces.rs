//! Checks for DER-11030 (`WitnessedDifference.RepairPieces`, Rust module
//! `omega_codex_kernels::spine::information::repair_pieces`).
//!
//! What is compared with what:
//! - the number of conserved labellings in `{-1, 0, 1}` with acyclic zero set, found here with
//!   a cycle test that needs no cycle list, against the Lean fixture counts (2, 6, 6, 4, 14)
//!   and against the further counts stated in the synthesis table (12, 26, 28, 30, 24, and
//!   `2^k` for `k` cycles through one vertex);
//! - on every load with entries in `-2..=2` on the five Lean fixtures: the least repair cost,
//!   found by search over a box of potentials, against the largest piece value;
//! - on every fixture: for each piece `y`, the value of `y` on the load `y` against the value
//!   of every other piece there (strictly smaller), so no piece can be left out of the list;
//! - for sign lists of length up to 6: `sum_abs` against the largest sign piece, and the strict
//!   gap on the load `s` (Lean `sumAbs_is_max_of_sign_pieces`, `sign_piece_needed`).
//!
//! That the listed labellings are the pieces on every graph is the open statement OWE-9030.
//! The agreement here is evidence on the graphs and loads run.

use omega_codex_kernels::spine::information::repair_pieces::{
    bouquet, complete, diamond, diamond_with_pendant_triangle, dot, figure_eight, k33, least_cost, max_piece, pieces,
    prism, sum_abs, theta, triangle, wheel4, words, Graph,
};

fn lean_fixtures() -> Vec<(&'static str, Graph, usize)> {
    vec![
        ("triangle", triangle(), 2),
        ("theta", theta(), 6),
        ("diamond", diamond(), 6),
        ("figure_eight", figure_eight(), 4),
        ("k4", complete(4), 14),
    ]
}

#[test]
fn lean_fixture_counts() {
    for (name, g, want) in lean_fixtures() {
        assert_eq!(pieces(&g).len(), want, "{name}");
    }
    let mut tri = pieces(&triangle());
    tri.sort();
    assert_eq!(tri, vec![vec![-1, -1, -1], vec![1, 1, 1]]);
}

#[test]
fn further_counts_of_the_synthesis_table() {
    assert_eq!(pieces(&diamond_with_pendant_triangle()).len(), 12);
    assert_eq!(pieces(&wheel4()).len(), 26);
    assert_eq!(pieces(&prism()).len(), 28);
    assert_eq!(pieces(&k33()).len(), 30);
    assert_eq!(pieces(&complete(5)).len(), 24);
    // k cycles through one vertex: 2^k, whatever the cycle length.
    for k in 1..=4usize {
        assert_eq!(pieces(&bouquet(k, 3)).len(), 1 << k, "bouquet of {k} triangles");
    }
    assert_eq!(pieces(&bouquet(2, 4)).len(), 4);
    // Subdividing the three parallel edges into paths of lengths 1, 2, 2 keeps the count.
    assert_eq!(pieces(&theta()).len(), pieces(&diamond()).len());
    // The count multiplies over blocks: diamond 6, triangle 2.
    assert_eq!(pieces(&diamond_with_pendant_triangle()).len(), pieces(&diamond()).len() * pieces(&triangle()).len());
}

#[test]
fn count_is_not_a_function_of_the_cycle_rank() {
    let rank = |g: &Graph| g.edges.len() + 1 - g.n; // connected graphs
    assert_eq!((rank(&theta()), rank(&figure_eight())), (2, 2));
    assert_ne!(pieces(&theta()).len(), pieces(&figure_eight()).len());
    assert_eq!((rank(&wheel4()), rank(&prism()), rank(&k33())), (4, 4, 4));
    assert_eq!(rank(&complete(5)), 6);
    assert!(pieces(&complete(5)).len() < pieces(&wheel4()).len());
}

#[test]
fn least_cost_is_the_largest_piece_on_every_small_load() {
    for (name, g, _) in lean_fixtures() {
        let ps = pieces(&g);
        let mut loads = 0;
        for w in words(&[-2, -1, 0, 1, 2], g.edges.len()) {
            // Keep the search box small: total load at most 4.
            if sum_abs(&w) > 4 {
                continue;
            }
            loads += 1;
            assert_eq!(least_cost(&g, &w).unwrap(), max_piece(&ps, &w).unwrap(), "{name} {w:?}");
        }
        assert!(loads > 30, "{name}: {loads} loads");
    }
}

#[test]
fn every_piece_is_needed() {
    let mut graphs: Vec<Graph> = lean_fixtures().into_iter().map(|(_, g, _)| g).collect();
    graphs.extend([diamond_with_pendant_triangle(), wheel4(), prism(), k33(), complete(5)]);
    for g in graphs {
        let ps = pieces(&g);
        for y in &ps {
            let top = dot(y, y);
            for z in &ps {
                if z != y {
                    assert!(dot(z, y) < top, "{y:?} is not alone on its own load: {z:?}");
                }
            }
        }
    }
}

#[test]
fn sum_of_absolute_values_is_the_largest_sign_piece() {
    for k in 0..=6usize {
        let signs = words(&[1, -1], k);
        assert_eq!(signs.len(), 1 << k);
        for h in words(&[-2, 0, 3], k) {
            assert_eq!(signs.iter().map(|s| dot(s, &h)).max().unwrap(), sum_abs(&h), "{h:?}");
        }
        for s in &signs {
            assert_eq!(dot(s, s), k as i64);
            for t in &signs {
                if t != s {
                    assert!(dot(t, s) < dot(s, s));
                }
            }
        }
    }
}

#[test]
fn a_bouquet_costs_the_sum_over_its_cycles() {
    // Two triangles through one vertex: least cost is |h1| + |h2|, the cycle sums of the load.
    let g = figure_eight();
    for w in words(&[-1, 0, 2], 6) {
        if sum_abs(&w) > 5 {
            continue;
        }
        let (h1, h2) = (w[0] + w[1] + w[2], w[3] + w[4] + w[5]);
        assert_eq!(least_cost(&g, &w).unwrap(), h1.abs() + h2.abs(), "{w:?}");
    }
}

#[test]
fn bad_inputs_are_refused() {
    assert!(least_cost(&triangle(), &[1, 0]).is_err());
    assert!(least_cost(&complete(5), &[9; 10]).is_err());
    // A labelling that is conserved but has a cycle among its zero edges is not a piece.
    assert!(!pieces(&figure_eight()).contains(&vec![1, 1, 1, 0, 0, 0]));
}
