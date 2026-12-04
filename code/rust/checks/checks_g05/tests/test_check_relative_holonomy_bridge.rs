#![cfg(feature = "grp_c")]
//! Tests for `check_relative_holonomy_bridge`. FINITE_COMPUTATION at the stated bounds.
//! Ported from tests/test_check_relative_holonomy_bridge.py; every test is kept.

use checks_g05::jsonw::J;
use checks_g05::relative_holonomy_bridge as m;
use num_rational::Ratio;
use std::collections::{BTreeMap, BTreeSet};
use std::sync::OnceLock;

fn res() -> &'static m::RunResult {
    static R: OnceLock<m::RunResult> = OnceLock::new();
    R.get_or_init(|| m::run_checks(&m::expected()))
}

fn ji(x: i64) -> J {
    J::i(x)
}
fn jl(xs: &[i64]) -> J {
    J::arr(xs.iter().map(|&x| ji(x)))
}

/// Independent rule for the minimum cost: for fixed lifts the best common value is a
/// median, so the cost of three labels is max - min; the shortest window that holds one
/// lift of each residue uses lifts in 0..1.
fn span_cost(ks: [i64; 3], n: i64) -> i64 {
    let rs = ks.map(|k| k.rem_euclid(n));
    let mut best = i64::MAX;
    for s in 0..8 {
        let xs: Vec<i64> = (0..3).map(|i| rs[i] + n * ((s >> i) & 1)).collect();
        best = best.min(xs.iter().max().unwrap() - xs.iter().min().unwrap());
    }
    best
}

/// Second independent rule: sort the residues and take n minus the largest gap.
fn sorted_gap_cost(ks: [i64; 3], n: i64) -> i64 {
    let mut pts = ks.map(|k| k.rem_euclid(n));
    pts.sort();
    n - (pts[1] - pts[0]).max(pts[2] - pts[1]).max(pts[0] + n - pts[2])
}

type Fr = Ratio<i64>;

/// |1 + u^d1 + u^d2|^2 = 3 + 2 (cos d1 + cos d2 + cos (d2 - d1)), u a sixth root.
fn cosine_intensity6(d1: i64, d2: i64) -> Fr {
    let cos6 = [Fr::new(1, 1), Fr::new(1, 2), Fr::new(-1, 2), Fr::new(-1, 1), Fr::new(-1, 2), Fr::new(1, 2)];
    let c = |d: i64| cos6[d.rem_euclid(6) as usize];
    Fr::from_integer(3) + Fr::from_integer(2) * (c(d1) + c(d2) + c(d2 - d1))
}

#[test]
fn overall() {
    assert!(res().ok, "{:?}", res().mismatches);
    assert_eq!(m::LABEL, "FINITE_COMPUTATION");
}

#[test]
fn counts_match_expected() {
    for (k, v) in m::expected() {
        assert_eq!(res().counts.get(&k), Some(&v), "{k}");
    }
}

#[test]
fn gap_formula_against_two_independent_rules() {
    for n in 1..13 {
        for d1 in 0..n {
            for d2 in 0..n {
                let want = span_cost([0, d1, d2], n);
                assert_eq!(m::gap_cost(n, d1, d2), want, "{n} {d1} {d2}");
                assert_eq!(sorted_gap_cost([0, d1, d2], n), want, "{n} {d1} {d2}");
                assert_eq!(m::lifted_cost_search(&[0, d1, d2], n, &mut 0, None), want);
            }
        }
    }
}

#[test]
fn gap_formula_is_a_lower_bound_and_not_the_minimum_outside_the_range() {
    let (mut above, mut below) = (0, 0);
    for d1 in -6..12i64 {
        for d2 in -6..12i64 {
            let true_min = span_cost([0, d1, d2], 6);
            let g = m::gap_cost(6, d1, d2);
            above += (g > true_min) as i64;
            below += (g < true_min) as i64;
            if (0..6).contains(&d1) && (0..6).contains(&d2) {
                assert_eq!(g, true_min);
            }
        }
    }
    assert_eq!(above, 0);
    assert_eq!(ji(below), m::expected()["order6_wide_formula_below_minimum"]);
    // the named point of the third refused claim
    assert_eq!((m::gap_cost(6, 3, 9), span_cost([0, 3, 9], 6)), (0, 3));
}

fn triples(n: i64) -> Vec<[i64; 3]> {
    (0..n).flat_map(|a| (0..n).flat_map(move |b| (0..n).map(move |c| [a, b, c]))).collect()
}

#[test]
fn relative_holonomy_is_the_pair_of_differences_modulo_six() {
    let mut image = BTreeSet::new();
    for k in triples(12) {
        let h = m::rel_hol6(k);
        assert_eq!(h, ((k[1] - k[0]).rem_euclid(6), (k[2] - k[0]).rem_euclid(6)));
        image.insert(h);
    }
    let all: BTreeSet<(i64, i64)> = (0..6).flat_map(|a| (0..6).map(move |b| (a, b))).collect();
    assert_eq!(image, all);
    // unchanged by a common shift and by whole turns on single edges
    for k in triples(6) {
        for s in 1..7 {
            assert_eq!(m::rel_hol6(k.map(|x| x + s)), m::rel_hol6(k));
        }
        assert_eq!(m::rel_hol6([k[0] + 6, k[1], k[2] + 12]), m::rel_hol6(k));
    }
}

#[test]
fn fibres_are_the_orbits_of_a_common_shift() {
    let mut fibres: BTreeMap<(i64, i64), BTreeSet<[i64; 3]>> = BTreeMap::new();
    for k in triples(6) {
        fibres.entry(m::rel_hol6(k)).or_default().insert(k);
    }
    assert_eq!(fibres.len(), 36);
    for (h, members) in &fibres {
        assert_eq!(members.len(), 6, "{h:?}");
        let base = [0, h.0, h.1];
        let orbit: BTreeSet<[i64; 3]> = (0..6).map(|s| base.map(|x| (x + s) % 6)).collect();
        assert_eq!(*members, orbit);
    }
    assert_eq!(res().counts["order6_fibre_vs_orbit_disagreements"], ji(0));
    assert_eq!(res().counts["order6_residue_triple_pairs"], ji(216 * 216));
}

#[test]
fn table_against_cosines_and_the_span_rule() {
    let mut rows: BTreeMap<(i64, i64), i64> = BTreeMap::new();
    for d1 in 0..6 {
        for d2 in 0..6 {
            let i = cosine_intensity6(d1, d2);
            assert!(i.is_integer());
            assert_eq!(Fr::from_integer(m::intensity6([0, d1, d2])), i);
            *rows.entry((span_cost([0, d1, d2], 6), i.to_integer())).or_insert(0) += 1;
        }
    }
    let table: Vec<[i64; 3]> = rows.iter().map(|(&(c, i), &n)| [c, i, n]).collect();
    assert_eq!(J::arr(table.iter().map(|r| jl(r))), m::expected()["order6_table"]);
    assert_eq!(table.iter().map(|r| r[2]).sum::<i64>(), 36);
    // the cost is a function of the intensity; the intensity is one except at cost 2
    let by_int: BTreeMap<i64, i64> = table.iter().map(|r| (r[1], r[0])).collect();
    assert_eq!(by_int, BTreeMap::from([(9, 0), (7, 1), (4, 2), (3, 2), (1, 3), (0, 4)]));
    let mut by_cost: BTreeMap<i64, BTreeSet<i64>> = BTreeMap::new();
    for r in &table {
        by_cost.entry(r[0]).or_default().insert(r[1]);
    }
    by_cost.retain(|_, v| v.len() > 1);
    assert_eq!(by_cost, BTreeMap::from([(2, BTreeSet::from([3, 4]))]));
}

#[test]
fn cyclotomic_arithmetic() {
    assert_eq!(m::cyclotomic(1), vec![-1, 1]);
    assert_eq!(m::cyclotomic(6), vec![1, -1, 1]);
    assert_eq!(m::cyclotomic(12), vec![1, 0, -1, 0, 1]);
    assert_eq!(m::cyclotomic(24), vec![1, 0, 0, 0, -1, 0, 0, 0, 1]);
    for n in 1..25usize {
        // Euler's totient: k coprime to n
        let phi = (1..=n).filter(|k| (2..=n).all(|p| k % p != 0 || n % p != 0)).count();
        assert_eq!(m::cyclotomic(n).len() - 1, phi, "{n}");
        // x^n = 1 modulo the n-th cyclotomic polynomial
        let mut xn = vec![0i64; n + 1];
        xn[0] = -1;
        xn[n] = 1;
        assert_eq!(m::reduce_mod(&xn, &m::cyclotomic(n)), vec![0i64; phi], "{n}");
    }
    // order 6: the cyclotomic intensity is the Eisenstein integer of the Lean carrier
    for d1 in 0..6 {
        for d2 in 0..6 {
            assert_eq!(m::intensity_cyclotomic([0, d1, d2], 6), vec![m::intensity6([0, d1, d2]), 0]);
        }
    }
}

#[test]
fn order_24_pair() {
    // 3 + 2 (cos 0 + cos 120 + cos 120) = 3 and 3 + 2 (cos 45 + cos 135 + cos 90) = 3
    let three = vec![3, 0, 0, 0, 0, 0, 0, 0];
    assert_eq!(m::intensity_cyclotomic([0, 0, 8], 24), three);
    assert_eq!(m::intensity_cyclotomic([0, 3, 9], 24), three);
    assert_eq!((span_cost([0, 0, 8], 24), span_cost([0, 3, 9], 24)), (8, 9));
    assert_eq!(res().counts["orders_cost_not_a_function_of_intensity"], jl(&[24]));
}

#[test]
fn readout_statements_on_named_pairs() {
    let p = ((3, 4), (5, 0));
    let ((w1, w2), mx, qd) = m::readouts(p);
    assert_eq!(((w1, w2), mx, qd), ((25, 25), 80, 90));
    assert_eq!(m::rel(p), (15, -20));
    assert_eq!(((mx - w1 - w2).div_euclid(2), (w1 + w2 - qd).div_euclid(2)), m::rel(p));
    assert!(m::coherent(w1, w2, mx, qd));
    // refused tuple: 0^2 + (-1)^2 is not 4; and no pair of units has these readouts
    assert!(!m::coherent(1, 1, 2, 3));
    assert_eq!(res().counts["unit_pairs_with_readouts_1_1_2_3"], ji(0));
    // a tuple that the identity accepts and a pair produces
    assert_eq!(m::readouts(((1, 0), (0, -1))), ((1, 1), 2, 4));
    // a tuple that the identity accepts and no pair produces: 3 is not a^2 + b^2
    assert!(m::coherent(3, 3, 12, 6));
    assert!(!(-2..3i64).any(|a| (-2..3i64).any(|b| a * a + b * b == 3)));
}

#[test]
fn fixed_lift_minima() {
    for (labels, want) in [([6i64, 0, 2], 6i64), ([6, 1, 2], 5)] {
        let mut s = labels;
        s.sort();
        let med = s[1];
        assert_eq!(labels.iter().map(|x| (x - med).abs()).sum::<i64>(), want);
        assert_eq!(m::fixed_lift_minimum(&labels, &mut 0), want);
    }
    assert_eq!(res().counts["fixed_lift_minima_first_phase_one_turn"], jl(&[6, 5]));
}

#[test]
fn definitions_agree_with_the_lean_source() {
    let path = codex_check_common::repo_path("fm/lean/Math/WitnessedDifference/RelativeHolonomyBridge.lean");
    let src = std::fs::read_to_string(&path).unwrap().replace("\r\n", "\n");
    for line in [
        "  max (max (min d1 d2) (max d1 d2 - min d1 d2)) (N - max d1 d2)\n",
        "def gapCostN (N d1 d2 : Int) : Int := N - largestGap N d1 d2\n",
        "  (⟨(k.2.1 + 6 - k.1 % 6) % 6, Nat.mod_lt _ (by decide)⟩,\n",
        "   ⟨(k.2.2 + 6 - k.1 % 6) % 6, Nat.mod_lt _ (by decide)⟩)\n",
        "abbrev RelativeHolonomy6 := Fin 6 × Fin 6\n",
        "      ∃ s : Int, ((k'.1 : Int) - k.1 - s) % 6 = 0 ∧ ((k'.2.1 : Int) - k.2.1 - s) % 6 = 0 ∧\n",
        "def hCost (h : RelativeHolonomy6) : Int := gapCostN 6 h.1.val h.2.val\n",
        "def hIntensity (h : RelativeHolonomy6) : Int := intensity3 (0, h.1.val, h.2.val)\n",
        "    (hCost (relHol6 k) = 0 ∧ intensity3 k = 9) ∨\n",
        "    (hCost (relHol6 k) = 1 ∧ intensity3 k = 7) ∨\n",
        "    (hCost (relHol6 k) = 2 ∧ (intensity3 k = 3 ∨ intensity3 k = 4)) ∨\n",
        "    (hCost (relHol6 k) = 3 ∧ intensity3 k = 1) ∨\n",
        "    (hCost (relHol6 k) = 4 ∧ intensity3 k = 0) := by\n",
    ] {
        assert_eq!(src.matches(line).count(), 1, "{line}");
    }
}

#[test]
fn negatives() {
    assert!(res().negatives_refused);
    assert_eq!(res().counts["refused_claims"], ji(11));
    assert_ne!(m::gap_cost_without_wrap(6, 0, 0), 0);
    assert_eq!(m::lifted_cost_search(&[0, 0, 2], 6, &mut 0, Some(3)), 1);
    assert!(m::is_function([(1, "a"), (2, "a"), (1, "a")]));
    assert!(!m::is_function([(1, "a"), (1, "b")]));
}

#[test]
fn main_report() {
    let (out, rc) = m::report(res());
    assert_eq!(rc, 0);
    assert!(out.contains("PASS"));
    assert!(out.contains("FINITE_COMPUTATION"));
    let first = out.lines().next().unwrap();
    let parsed: serde_json::Value = serde_json::from_str(first).unwrap();
    assert_eq!(parsed["cost"], 854397);
    assert_eq!(parsed["ok"], true);
}

#[test]
fn binary_exit_status() {
    let p = std::process::Command::new(env!("CARGO_BIN_EXE_check_relative_holonomy_bridge")).output().unwrap();
    assert_eq!(p.status.code(), Some(0));
    assert!(String::from_utf8(p.stdout).unwrap().trim_end().ends_with("PASS"));
}

#[test]
fn mutation() {
    for key in [
        "gap_formula_vs_search_disagreements",
        "order6_classes",
        "order6_table",
        "order6_fibre_vs_orbit_disagreements",
        "orders_cost_not_a_function_of_intensity",
        "order24_named_pair",
        "halved_decoder_disagreements",
        "tuple_3_3_12_6",
        "fixed_lift_minima_first_phase_one_turn",
        "refused_claims",
    ] {
        let mut m_exp = m::expected();
        let new = match &m_exp[key] {
            J::Int(i) => J::Int(i + 1),
            J::Arr(a) => {
                let mut a = a.clone();
                a.push(ji(0));
                J::Arr(a)
            }
            other => panic!("unexpected expectation {other:?}"),
        };
        m_exp.insert(key.to_string(), new);
        let r = m::run_checks(&m_exp);
        assert!(!r.ok);
        assert!(r.mismatch_names().contains(&key.to_string()), "{key}");
    }
}
