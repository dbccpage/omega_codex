//! Tests for the check_tree_dominant_chord binary. FINITE_COMPUTATION, PFP@8050c66.

use checks_g06::pyjson::J;
use checks_g06::tree_dominant_chord as m;
use num_bigint::BigInt;
use std::sync::OnceLock;

fn result() -> &'static J {
    static RESULT: OnceLock<J> = OnceLock::new();
    RESULT.get_or_init(|| m::run_checks(&m::expected()).expect("run_checks"))
}

fn rat(i: i64) -> m::Rat {
    m::Rat::from_integer(BigInt::from(i))
}

fn rats(v: &[i64]) -> Vec<m::Rat> {
    v.iter().map(|&x| rat(x)).collect()
}

#[test]
fn pass() {
    assert_eq!(result()["ok"], J::Bool(true), "{:?}", result()["mismatches"]);
}

#[test]
fn spanning_tree_counts() {
    let graphs = result()["results"]["graphs"].as_obj().unwrap();
    let counts: Vec<(&str, i128)> = graphs.iter().map(|(g, r)| (g.as_str(), r["spanning_trees"].as_i128().unwrap())).collect();
    assert_eq!(counts, vec![("K4", 16), ("K33", 81), ("Q3", 384), ("K5", 125), ("Petersen", 2000)]);
}

#[test]
fn dual_certificate_on_one_instance() {
    let inst = m::instances().unwrap().swap_remove(0);
    let cert = m::chord_repair(inst.n, &inst.edges, &inst.tree, &m::nums(&inst.w), &m::nums(&inst.c), None).unwrap();
    let (w, c) = (rats(&inst.w), rats(&inst.c));
    assert_eq!(m::check_dual(inst.n, &inst.edges, &w, &c, &cert.dual, &cert.value), Ok(true));
    assert_eq!(cert.value, m::enumerated_minimum(inst.n, &inst.edges, &w, &c).0);
    // values printed by the Python original for this instance
    assert_eq!(cert.value, rat(59));
    assert_eq!(cert.residuals, rats(&[8, 5, 4]));
    assert_eq!(cert.dual, rats(&[7, -1, -6, 4, 3, 3]));
}

#[test]
fn hypothesis_needed() {
    let (n, edges, tree, w, c) = m::nondominant_k4();
    let refusal = m::chord_repair(n, &edges, &tree, &m::nums(&w), &m::nums(&c), None).unwrap_err();
    assert_eq!(refusal.code, "R_NOT_TREE_DOMINANT");
    let nd = &result()["results"]["nondominant_k4"];
    assert_eq!(nd.len(), 3);
    for (key, value) in [("chord_only_cost", "6"), ("enumerated_minimum", "1"), ("reference_minimum", "1")] {
        assert_eq!(nd[key].dumps(None, false), value, "{key}");
    }
}

#[test]
fn reference_minimum_independent_of_shared_helpers() {
    for (g, row) in result()["results"]["graphs"].as_obj().unwrap() {
        assert_eq!(row["reference_agree"], J::from(m::TRIALS + 1), "{g}");
    }
    let inst = m::instances().unwrap().swap_remove(0);
    let cert = m::chord_repair(inst.n, &inst.edges, &inst.tree, &m::nums(&inst.w), &m::nums(&inst.c), None).unwrap();
    assert_eq!(m::simplex_minimum(inst.n, &inst.edges, &rats(&inst.w), &rats(&inst.c)), Ok(cert.value));
}

#[test]
fn simplex_minimum_on_hand_computed_cases() {
    // triangle, unit weights, claims with holonomy c01 + c12 - c02 = 3: the minimum is 3
    let edges = [(0, 1), (0, 2), (1, 2)];
    assert_eq!(m::simplex_minimum(3, &edges, &rats(&[1, 1, 1]), &rats(&[1, -1, 1])), Ok(rat(3)));
    // the cheapest edge pays: weights 5, 2, 7
    assert_eq!(m::simplex_minimum(3, &edges, &rats(&[5, 2, 7]), &rats(&[1, -1, 1])), Ok(rat(6)));
    // a coboundary costs nothing
    assert_eq!(m::simplex_minimum(3, &edges, &rats(&[1, 1, 1]), &rats(&[2, 5, 3])), Ok(rat(0)));
    // a single edge can always be met
    assert_eq!(m::simplex_minimum(2, &[(0, 1)], &rats(&[4]), &rats(&[-7])), Ok(rat(0)));
    assert_eq!(m::simplex_minimum(3, &edges, &rats(&[1, 0, 1]), &rats(&[1, 1, 1])).unwrap_err().code, "R_REFERENCE_REFUSED");
}

#[test]
fn a_wrong_reference_is_reported() {
    let off_by_one = |n: usize, edges: &[m::Edge], w: &[m::Rat], c: &[m::Rat]| m::simplex_minimum(n, edges, w, c).map(|v| v + rat(1));
    let r = m::run_checks_with(&m::expected(), &off_by_one).unwrap();
    assert_eq!(r["ok"], J::Bool(false));
    let named: Vec<&str> = r["mismatches"].as_arr().unwrap().iter().map(|x| x["count"].as_str().unwrap()).collect();
    assert_eq!(named, vec!["K4.reference_agree", "K33.reference_agree", "Q3.reference_agree", "K5.reference_agree", "Petersen.reference_agree", "nondominant_k4"]);
}

#[test]
fn generator_and_instances_match_the_python_original() {
    // random.Random(20261111): six randint(1, 5), six randint(0, 3), six randint(-9, 9)
    let mut rng = m::PyRandom::new(m::SEED);
    assert_eq!((0..6).map(|_| rng.randint(1, 5)).collect::<Vec<_>>(), vec![4, 3, 3, 2, 4, 3]);
    assert_eq!((0..6).map(|_| rng.randint(0, 3)).collect::<Vec<_>>(), vec![0, 1, 0, 0, 3, 3]);
    assert_eq!((0..6).map(|_| rng.randint(-9, 9)).collect::<Vec<_>>(), vec![-1, -5, 0, 2, -6, -1]);
    // random.Random(0).getrandbits(32), three times
    let mut zero = m::PyRandom::new(0);
    assert_eq!([zero.next_u32(), zero.next_u32(), zero.next_u32()], [3626764237, 1654615998, 3255389356]);

    let all = m::instances().unwrap();
    assert_eq!(all.len(), 55);
    let first = &all[0];
    assert_eq!((first.name, first.trial, first.n), ("K4", 0, 4));
    assert_eq!(first.tree, vec![0, 1, 2]);
    assert_eq!(first.w, vec![8, 10, 8, 4, 3, 3]);
    assert_eq!(first.c, vec![9, -6, -4, -7, -8, 6]);
    let last = &all[54];
    assert_eq!((last.name, last.trial, last.n), ("Petersen", 10, 10));
    assert_eq!(last.edges, vec![(0, 1), (0, 4), (0, 5), (1, 2), (1, 6), (2, 3), (2, 7), (3, 4), (3, 8), (4, 9), (5, 7), (5, 8), (6, 8), (6, 9), (7, 9)]);
    assert_eq!(last.tree, vec![0, 1, 2, 3, 4, 7, 9, 10, 11]);
    assert_eq!(last.w, vec![7, 10, 9, 3, 4, 1, 1, 3, 1, 8, 6, 2, 1, 3, 4]);
    assert_eq!(last.c, vec![7, -1, 12, -13, -10, 3, 16, 2, 6, 12, -2, -9, 6, 14, 1]);
    // position-weighted sums over all weights and all claims, as computed by the Python original
    let weighted = |pick: fn(&m::Instance) -> &Vec<i64>| all.iter().flat_map(pick).enumerate().map(|(k, &x)| (k as i64 + 1) * x).sum::<i64>();
    assert_eq!(weighted(|i| &i.w), 1043678);
    assert_eq!(weighted(|i| &i.c), -52121);
}

#[test]
fn refusals() {
    let rows = result()["results"]["refusals"].as_arr().unwrap();
    assert_eq!(rows.len(), 9);
    for row in rows {
        assert_eq!(row["raised"], row["expected"], "{:?}", row["name"]);
    }
    assert_eq!(rows.iter().filter(|r| r["expected"] != J::Null).count(), 8);
}

#[test]
fn mutated_expectation_fails() {
    let mut mutated = m::expected();
    let petersen = mutated.graphs.iter_mut().find(|(g, _)| *g == "Petersen").unwrap();
    petersen.1.iter_mut().find(|(k, _)| *k == "spanning_trees").unwrap().1 = 2001;
    let r = m::run_checks(&mutated).unwrap();
    assert_eq!(r["ok"], J::Bool(false));
    assert!(r["mismatches"].as_arr().unwrap().iter().any(|x| x["count"] == J::s("Petersen.spanning_trees")));
}

#[test]
fn main_prints_pass() {
    let mut buf: Vec<u8> = Vec::new();
    let code = m::main_with(&mut buf);
    assert_eq!(code, 0);
    assert!(String::from_utf8(buf).unwrap().contains("PASS"));
}
