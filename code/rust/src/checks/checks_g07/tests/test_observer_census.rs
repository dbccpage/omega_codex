//! Checks for DER-11021: the observer census on carriers of size 2, 3 and 4, and the five
//! state observers and one change observer on the eight graphs on three labelled nodes.
//! Discharges OWE-3634.
//!
//! Legacy source: CW@eb1089653539be9ea14c7c86426487ab1cfceb72,
//! `atlas/archive/007_mathematics_without_a_human_container/code/obs_factor.py` and
//! `code/architectures.py` (Python, not carried). Their recorded outputs are in this repository
//! under `dag/derivations/cw_migration/source/atlas/archive/007_mathematics_without_a_human_container/receipts/`.
//!
//! What is compared with what:
//! - every number recomputed here in Rust, with the kernel-join functions of
//!   `omega_codex_kernels::presentation::observers::kernels` (the mirror of DER-158), against
//!   the recorded legacy output, field by field;
//! - for every pair of partitions of a carrier of size 2, 3 or 4: the existence of a
//!   non-constant common invariant, by search over every partition, against the join not being
//!   total (Lean `nonconstant_common_iff_join_not_total` in `WitnessedDifference.KernelJoin`);
//! - for every pair: kernel inclusion against the existence of a map between the images.
//!
//! The statement for every carrier is DER-158. This file is a finite census and a comparison
//! with a recorded output. The observers on graphs are supplied; nothing is said about any
//! system that is not one of these finite tables.

use omega_codex_kernels::presentation::observers::finite::canonical;
use omega_codex_kernels::presentation::observers::kernels::{is_common_invariant, is_constant, join_observer, kernel_le};
use serde_json::{json, Value};
use std::collections::BTreeMap;
use std::path::Path;

const RECEIPTS: &str =
    "dag/derivations/cw_migration/source/atlas/archive/007_mathematics_without_a_human_container/receipts";

fn recorded(name: &str) -> Value {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../../..").join(RECEIPTS).join(name);
    let text = std::fs::read_to_string(&path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
    serde_json::from_str(&text).expect("recorded output parses")
}

/// Every set partition of `0..n` as a restricted growth string, in the order of the legacy script.
fn partitions(n: usize) -> Vec<Vec<usize>> {
    fn rec(n: usize, labels: &mut Vec<usize>, blocks: usize, out: &mut Vec<Vec<usize>>) {
        if labels.len() == n {
            out.push(labels.clone());
            return;
        }
        for b in 0..=blocks {
            labels.push(b);
            rec(n, labels, blocks.max(b + 1), out);
            labels.pop();
        }
    }
    let mut out = Vec::new();
    rec(n, &mut Vec::new(), 0, &mut out);
    out
}

fn blocks<T: Ord + Clone>(q: &[T]) -> usize {
    canonical(q).iter().max().map_or(0, |m| m + 1)
}

fn refines<A: Eq, B: Eq>(a: &[A], b: &[B]) -> bool {
    kernel_le(a, b).unwrap()
}

/// A map `t` on the image of `a` with `b = t . a`, by direct construction.
fn exists_map(a: &[usize], b: &[usize]) -> bool {
    let mut t: BTreeMap<usize, usize> = BTreeMap::new();
    a.iter().zip(b).all(|(x, y)| *t.entry(*x).or_insert(*y) == *y)
}

/// Least number of extra two-valued readouts that, read with `a`, determine `b`.
fn min_extra_bits(a: &[usize], b: &[usize]) -> usize {
    let n = a.len();
    if refines(a, b) {
        return 0;
    }
    for k in 1..=n {
        // `code` runs over every choice of k two-valued readouts: n bits each.
        for code in 0u64..(1u64 << (n * k)) {
            let joint: Vec<(usize, u64)> =
                (0..n).map(|s| (a[s], (0..k).fold(0, |acc, j| acc << 1 | (code >> (j * n + s)) & 1))).collect();
            if refines(&joint, b) {
                return k;
            }
        }
    }
    panic!("the identity is reached with n readouts");
}

fn census(n: usize) -> Value {
    let ps = partitions(n);
    let mut nonconstant_pairs = 0u64;
    let mut no_common: Vec<(Vec<usize>, Vec<usize>)> = Vec::new();
    let mut mutual_loss = 0u64;
    let mut sharp: Vec<(Vec<usize>, Vec<usize>)> = Vec::new();
    let mut extra: BTreeMap<usize, u64> = BTreeMap::new();
    for a in &ps {
        for b in &ps {
            // Kernel inclusion is the existence of a map between the images.
            assert_eq!(refines(a, b), exists_map(a, b), "{a:?} {b:?}");
            // A non-constant common invariant exists exactly when the join is not total.
            let join = join_observer(a, b).unwrap();
            let has_common = ps.iter().any(|r| !is_constant(r) && is_common_invariant(a, b, r).unwrap());
            assert_eq!(has_common, !is_constant(&join), "{a:?} {b:?}");
            // The join observer is itself a common invariant.
            assert!(is_common_invariant(a, b, &join).unwrap());
            if is_constant(a) || is_constant(b) {
                continue;
            }
            nonconstant_pairs += 1;
            if is_constant(&join) {
                no_common.push((a.clone(), b.clone()));
            }
            if !refines(a, b) && !refines(b, a) {
                mutual_loss += 1;
                let pair: Vec<(usize, usize)> = a.iter().cloned().zip(b.iter().cloned()).collect();
                if blocks(&pair) == n {
                    sharp.push((a.clone(), b.clone()));
                }
            }
            *extra.entry(min_extra_bits(a, b)).or_insert(0) += 1;
        }
    }
    let first = |v: &Vec<(Vec<usize>, Vec<usize>)>| v.first().map_or(Value::Null, |(a, b)| json!([a, b]));
    json!({
        "partitions": ps.len(),
        "nonconstant_pairs": nonconstant_pairs,
        "pairs_with_no_nonconstant_common_invariant": no_common.len(),
        "example_no_common": first(&no_common),
        "mutual_information_loss_pairs": mutual_loss,
        "mutual_loss_but_joint_injective": sharp.len(),
        "example_mutual_loss_joint_injective": first(&sharp),
        "min_extra_bits_histogram": extra.iter().map(|(k, v)| (k.to_string(), json!(v))).collect::<serde_json::Map<_, _>>(),
    })
}

#[test]
fn census_on_carriers_of_size_two_three_and_four_matches_the_recorded_output() {
    let rec = recorded("obs_factor_output.json");
    for n in [2usize, 3, 4] {
        assert_eq!(census(n), rec[n.to_string()], "carrier size {n}");
    }
    // Pinned here as well, so the test does not rest on the recorded file alone.
    assert_eq!(census(3)["pairs_with_no_nonconstant_common_invariant"], 6);
    let four = census(4);
    assert_eq!((four["partitions"].clone(), four["nonconstant_pairs"].clone()), (json!(15), json!(196)));
    assert_eq!(four["pairs_with_no_nonconstant_common_invariant"], 90);
    assert_eq!(four["mutual_loss_but_joint_injective"], 84);
    assert_eq!(four["min_extra_bits_histogram"], json!({"0": 45, "1": 135, "2": 16}));
}

#[test]
fn every_referent_partition_fits_the_presentation_table() {
    // The legacy entry counts partitions and nothing else: the table it names does not
    // depend on the referent assignment. Recomputed as the partition count.
    let rec = recorded("obs_factor_output.json");
    for n in [2usize, 3] {
        let row = &rec["mirror_underdetermination"]["by_carrier_size"][n.to_string()];
        assert_eq!(row["referent_assignments"], partitions(n).len());
        assert_eq!(row["compatible_with_xor_presentation_table"], partitions(n).len());
    }
}

// ---- five state observers and one change observer on graphs on three labelled nodes ----------

/// A graph is three edge bits, in the order (0,1), (0,2), (1,2).
type G = [bool; 3];

fn world() -> Vec<G> {
    let mut out = Vec::new();
    for a in [false, true] {
        for b in [false, true] {
            for c in [false, true] {
                out.push([a, b, c]);
            }
        }
    }
    out
}

fn edge_count(g: &G) -> usize {
    g.iter().filter(|x| **x).count()
}

/// Least edge list over the six relabellings of the nodes.
fn iso_class(g: &G) -> Vec<(usize, usize)> {
    const EDGES: [(usize, usize); 3] = [(0, 1), (0, 2), (1, 2)];
    const PERMS: [[usize; 3]; 6] = [[0, 1, 2], [0, 2, 1], [1, 0, 2], [1, 2, 0], [2, 0, 1], [2, 1, 0]];
    PERMS
        .iter()
        .map(|p| {
            let mut es: Vec<(usize, usize)> = EDGES
                .iter()
                .zip(g)
                .filter(|(_, on)| **on)
                .map(|(&(a, b), _)| (p[a].min(p[b]), p[a].max(p[b])))
                .collect();
            es.sort();
            es
        })
        .min()
        .unwrap()
}

fn observers() -> Vec<(&'static str, Vec<usize>)> {
    let w = world();
    let table = |f: &dyn Fn(&G) -> Vec<(usize, usize)>| canonical(&w.iter().map(f).collect::<Vec<_>>());
    vec![
        ("A_count_objects_and_edges", table(&|g| vec![(3, edge_count(g))])),
        ("B_relations_only", table(&iso_class)),
        ("D_equivalence_class_only", table(&|g| vec![(0, usize::from(edge_count(g) >= 2))])),
        ("E_labelled_edge_witness", table(&|g| vec![(0, usize::from(g[0]))])),
        ("A2_edge_parity", table(&|g| vec![(0, edge_count(g) % 2)])),
    ]
}

#[test]
fn observers_on_three_node_graphs_match_the_recorded_output() {
    let rec = recorded("architectures_output.json");
    let obs = observers();
    assert_eq!(rec["world_size"], world().len());
    assert_eq!(world().len(), 8);
    let mut pairs = 0;
    for (a, qa) in &obs {
        assert_eq!(rec["blocks"][*a], blocks(qa), "{a}");
        for (b, qb) in &obs {
            if a == b {
                continue;
            }
            pairs += 1;
            assert_eq!(rec["factors_through"][format!("{b} <= {a}")], refines(qa, qb), "{b} <= {a}");
            let join = join_observer(qa, qb).unwrap();
            assert_eq!(rec["common_invariant_blocks"][format!("{a} & {b}")], blocks(&join), "{a} & {b}");
        }
    }
    assert_eq!(pairs, 20);
    assert_eq!(rec["factors_through"].as_object().unwrap().len(), 20);
    assert_eq!(rec["common_invariant_blocks"].as_object().unwrap().len(), 20);
}

#[test]
fn observers_on_three_node_graphs_pinned_values() {
    let obs: BTreeMap<_, _> = observers().into_iter().collect();
    let (a, b, d, e, p) = (
        &obs["A_count_objects_and_edges"],
        &obs["B_relations_only"],
        &obs["D_equivalence_class_only"],
        &obs["E_labelled_edge_witness"],
        &obs["A2_edge_parity"],
    );
    assert_eq!([blocks(a), blocks(b), blocks(d), blocks(e), blocks(p)], [4, 4, 2, 2, 2]);
    // On three nodes the edge count and the unlabelled graph have the same kernel.
    assert!(refines(a, b) && refines(b, a));
    // The labelled edge is determined by neither, and determines neither.
    assert!(!refines(a, e) && !refines(b, e) && !refines(e, a) && !refines(e, d) && !refines(e, p));
    // The labelled edge shares only constants with each of the other four.
    for other in [a, b, d, p] {
        assert!(is_constant(&join_observer(e, other).unwrap()));
    }
    // The coarse class and the parity are each non-constant and share only constants.
    assert!(is_constant(&join_observer(d, p).unwrap()));
}

#[test]
fn the_change_observer_keeps_the_parity_and_loses_the_sign() {
    let rec = recorded("architectures_output.json");
    let w = world();
    let mut size = Vec::new();
    let mut signed = Vec::new();
    let mut parity = Vec::new();
    for g in &w {
        for h in &w {
            if g == h {
                continue;
            }
            // Number of edges on which the two graphs differ; no before and after is read.
            size.push(g.iter().zip(h).filter(|(x, y)| x != y).count());
            let delta = edge_count(h) as i64 - edge_count(g) as i64;
            signed.push(delta);
            parity.push(delta.rem_euclid(2));
        }
    }
    assert_eq!(size.len(), 56);
    assert_eq!(rec["C_change_observer_blocks_on_changes"], blocks(&size));
    assert_eq!(blocks(&size), 3);
    assert_eq!(rec["C_recovers_signed_edge_change"], refines(&size, &signed));
    assert!(!refines(&size, &signed));
    assert_eq!(rec["C_recovers_unsigned_edge_change_parity"], refines(&size, &parity));
    assert!(refines(&size, &parity));
}
