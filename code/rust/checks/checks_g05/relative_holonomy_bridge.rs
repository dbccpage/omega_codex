//! Finite computation: the relative holonomy of three parallel edges, the minimum repair
//! cost and the intensity as functions of it, and what the cost loses.
//!
//! Port of the former `scripts/check_relative_holonomy_bridge.py`.
//!
//! What is computed (exact integers throughout, no floating point).
//!  1. Gap formula. For every order N in 1..12 and every class (d1, d2) with
//!     0 <= d1, d2 < N: the minimum of the three-edge repair cost of the phases (0, d1, d2)
//!     by exhaustive search, against N minus the largest cyclic gap of the points 0, d1, d2.
//!     At order 6, for d1, d2 in -6..11: how often the formula exceeds the searched minimum
//!     (it must never), and how often it is strictly below it outside the residue range.
//!  2. The space at order 6. For all phase triples k in 0..11 (two periods, 1728 triples):
//!     the class relHol6(k) as the Lean module defines it; whether the searched minimum cost
//!     and the Eisenstein intensity are constant on each fibre; the number of classes; the
//!     table of (cost, intensity) over the 36 classes; whether the cost is a function of the
//!     intensity, and the intensity of the cost. For all pairs of residue triples (46656
//!     pairs): whether equal classes and "one common shift modulo 6 relates the triples"
//!     agree.
//!  3. Orders 1..24, exact arithmetic in Z[x] modulo the cyclotomic polynomial of the order:
//!     for each order, whether the minimum cost (gap formula) is a function of the intensity
//!     over the N^2 classes. The orders at which it is not are listed.
//!  4. Readouts of Gaussian-integer pairs on the box -3..3 (2401 pairs): the halves
//!     (mix - w1 - w2) / 2 and (w1 + w2 - quad) / 2 against Re and Im of conj(z1) z2; the
//!     norm identity; the coherence identity; the tuple (1, 1, 2, 3) against all 16 pairs of
//!     Gaussian units; the tuple (3, 3, 12, 6).
//!  5. Fixed lift: minima over the common value alone for the labels (6, 0, 2), (6, 1, 2).
//!
//! Task, comparison class, cost measure of the repair cost. Task: on three parallel paths
//! with integer phase labels, minimise the sum of the distances |x_i - a| of the labels from
//! one common value, over the admitted common values and lifts. Comparison class: all
//! integer common values a, and all lifts x_i = k_i + N n_i of the phase labels. Searched:
//! n_i in -1..1 and a in -N..2N. Written argument that this covers every integer lift and
//! common value for labels 0 <= k_i < N (not a Lean statement): adding N to a and 1 to
//! every n_i changes no residual, so 0 <= a < N can be assumed; then -N < k_i - a < N, so
//! each |k_i + N n_i - a| is smallest at some n_i in -1..1. For labels outside 0..N-1 the
//! search is run on their residues. Cost measure: sum over edges of |x_i - a| in units of
//! one N-th of a turn.
//!
//! Negative cases, each must be refused: equal minima of the two named triples under the
//! named fixed lift; the gap formula without the wrap-around gap; the gap formula as an
//! attained value outside the residue range; a decoder from the minimum cost to the
//! intensity at order 6; a decoder from the intensity to the class at order 6; a decoder
//! from the first difference alone to the intensity; the minimum cost as a function of the
//! intensity at order 24; equal minimum with lifts by half turns; a decoder from the three
//! readouts to Re z1; the coherence identity as a sufficient condition; a refusal of the
//! tuple (1, 1, 2, 4), which a pair produces.
//!
//! Bound: orders 1..12 for the gap formula against search; labels -6..11 at order 6 for the
//! range control; triples in 0..11 at order 6; orders 1..24 for the cyclotomic comparison;
//! Gaussian box -3..3; lifts n_i in -1..1; common values a in -N..2N.
//!
//! Cost of this check: "work units" = classes, triples, pairs and search steps performed (a
//! count of loop steps, reported in "cost"); it is not a bound for other sizes.
//!
//! A pass shows, at the stated bounds: zero disagreements between the gap formula and the
//! search, constancy of cost and intensity on the 36 fibres at order 6, fibres equal to the
//! orbits of a common shift, the six rows of the table, the minimum cost as a function of
//! the intensity at every order below 24 and not at order 24, zero disagreements for the
//! halved decoder and the two identities, and the eleven refusals. A pass does not show:
//! the gap formula at orders above 12, the comparison of cost and intensity above order 24,
//! anything about amplitudes that are not Gaussian integers or roots of unity of these
//! orders, any statement about a continuum, or that the cost is a physical action.
//!
//! Lean module: WitnessedDifference.RelativeHolonomyBridge. The Lean statements hold for
//! every order, every integer phase triple, every integer lift and every Gaussian-integer
//! pair; here they are counted at the bounds above. The census over orders 1..24 is not a
//! Lean statement.
//!
//! AuthorityEffect: None; finite integer check. Arithmetic is `i64` only (every value here
//! is far below the overflow range).

use crate::jsonw::{self, J};
use std::collections::{BTreeMap, BTreeSet};

pub const LABEL: &str = "FINITE_COMPUTATION";
pub const BOX: i64 = 3;
pub const MAX_SEARCH_ORDER: i64 = 12;
pub const MAX_CYCLOTOMIC_ORDER: i64 = 24;
pub const BOUND: &str = "orders 1..12, gap formula against search; labels -6..11 at order 6; triples \
0..11 at order 6; orders 1..24, cyclotomic; Gaussian box -3..3 (2401 pairs); \
lifts -1..1; common values -N..2N";

pub type Counts = BTreeMap<String, J>;

fn ji(x: i64) -> J {
    J::i(x)
}
fn jl(xs: &[i64]) -> J {
    J::arr(xs.iter().map(|&x| ji(x)))
}

/// The counts a pass must reproduce.
pub fn expected() -> Counts {
    let table = J::arr([[0, 9, 1], [1, 7, 6], [2, 3, 6], [2, 4, 6], [3, 1, 15], [4, 0, 2]].iter().map(|r| jl(r)));
    let items: Vec<(&str, J)> = vec![
        ("gap_classes_searched", ji(650)),
        ("gap_formula_vs_search_disagreements", ji(0)),
        ("order6_wide_labels", ji(324)),
        ("order6_wide_formula_above_minimum", ji(0)),
        ("order6_wide_formula_below_minimum", ji(273)),
        ("order6_wide_formula_below_minimum_inside_range", ji(0)),
        ("order6_triples", ji(1728)),
        ("order6_classes", ji(36)),
        ("order6_fibres_cost_not_constant", ji(0)),
        ("order6_fibres_intensity_not_constant", ji(0)),
        ("order6_residue_triple_pairs", ji(46656)),
        ("order6_fibre_vs_orbit_disagreements", ji(0)),
        ("order6_table", table),
        ("order6_cost_values_with_several_intensities", ji(1)),
        ("order6_intensity_values_with_several_costs", ji(0)),
        ("orders_cost_not_a_function_of_intensity", jl(&[24])),
        ("order24_named_pair", J::arr([jl(&[8, 9]), ji(1)])),
        ("box_pairs", ji(2401)),
        ("halved_decoder_disagreements", ji(0)),
        ("norm_identity_disagreements", ji(0)),
        ("coherence_identity_disagreements", ji(0)),
        ("unit_pairs_with_readouts_1_1_2_3", ji(0)),
        ("tuple_3_3_12_6", jl(&[1, 0])),
        ("fixed_lift_minima_first_phase_one_turn", jl(&[6, 5])),
        ("refused_claims", ji(11)),
        ("cost", ji(854397)),
    ];
    items.into_iter().map(|(k, v)| (k.to_string(), v)).collect()
}

// ---------------------------------------------------------------- repair cost
pub fn edge_cost(xs: &[i64], a: i64) -> i64 {
    xs.iter().map(|x| (x - a).abs()).sum()
}

/// Minimum of sum |k_i + step*n_i - a| over n_i in -1..1 and a in -n..2n, where step is
/// `lift` when given and n otherwise. `tally` counts the search steps.
pub fn lifted_cost_search(ks: &[i64], n: i64, tally: &mut u64, lift: Option<i64>) -> i64 {
    let step = lift.unwrap_or(n);
    let mut best: Option<i64> = None;
    let mut shifts = vec![-1i64; ks.len()];
    loop {
        let xs: Vec<i64> = ks.iter().zip(&shifts).map(|(k, m)| k + step * m).collect();
        for a in -n..=2 * n {
            *tally += 1;
            let c = edge_cost(&xs, a);
            if best.map_or(true, |b| c < b) {
                best = Some(c);
            }
        }
        let mut pos = shifts.len();
        loop {
            if pos == 0 {
                return best.expect("at least one common value is searched");
            }
            pos -= 1;
            if shifts[pos] < 1 {
                shifts[pos] += 1;
                break;
            }
            shifts[pos] = -1;
        }
    }
}

/// Minimum of sum |x_i - a| over every integer a, for fixed labels xs. Outside the
/// interval from min(xs) to max(xs) the sum only grows, so that interval is searched.
pub fn fixed_lift_minimum(xs: &[i64], tally: &mut u64) -> i64 {
    let (lo, hi) = (*xs.iter().min().expect("labels"), *xs.iter().max().expect("labels"));
    let mut best = i64::MAX;
    for a in lo..=hi {
        *tally += 1;
        best = best.min(edge_cost(xs, a));
    }
    best
}

/// As the Lean definition largestGap, for any integers d1, d2.
pub fn largest_gap(n: i64, d1: i64, d2: i64) -> i64 {
    let (lo, hi) = (d1.min(d2), d1.max(d2));
    lo.max(hi - lo).max(n - hi)
}

/// As the Lean definition gapCostN: n minus the largest cyclic gap.
pub fn gap_cost(n: i64, d1: i64, d2: i64) -> i64 {
    n - largest_gap(n, d1, d2)
}

/// A wrong formula: the gap across the turn is left out.
pub fn gap_cost_without_wrap(n: i64, d1: i64, d2: i64) -> i64 {
    let (lo, hi) = (d1.min(d2), d1.max(d2));
    n - lo.max(hi - lo)
}

/// As the Lean definition relHol6, in natural-number arithmetic (k must be non-negative).
pub fn rel_hol6(k: [i64; 3]) -> (i64, i64) {
    ((k[1] + 6 - k[0] % 6) % 6, (k[2] + 6 - k[0] % 6) % 6)
}

// ------------------------------------------------------ Eisenstein basis (1, omega)
pub const SIXTH: [(i64, i64); 6] = [(1, 0), (1, 1), (0, 1), (-1, 0), (-1, -1), (0, -1)];

pub fn intensity6(ks: [i64; 3]) -> i64 {
    let a: i64 = ks.iter().map(|k| SIXTH[k.rem_euclid(6) as usize].0).sum();
    let b: i64 = ks.iter().map(|k| SIXTH[k.rem_euclid(6) as usize].1).sum();
    a * a - a * b + b * b
}

// ------------------------------------------- Z[x] modulo the cyclotomic polynomial
/// Quotient of integer polynomials (coefficient lists, lowest degree first) by a monic
/// divisor; panics if the remainder is not zero.
pub fn poly_divide_exact(num: &[i64], den: &[i64]) -> Vec<i64> {
    let mut num = num.to_vec();
    let mut out = vec![0i64; num.len() - den.len() + 1];
    for i in (0..out.len()).rev() {
        let q = num[i + den.len() - 1];
        out[i] = q;
        for (j, c) in den.iter().enumerate() {
            num[i + j] -= q * c;
        }
    }
    assert!(num.iter().all(|&x| x == 0), "division is not exact");
    out
}

/// The n-th cyclotomic polynomial: x^n - 1 divided by the polynomials of the proper
/// divisors of n.
pub fn cyclotomic(n: usize) -> Vec<i64> {
    let mut poly = vec![0i64; n + 1];
    poly[0] = -1;
    poly[n] = 1;
    for d in 1..n {
        if n % d == 0 {
            poly = poly_divide_exact(&poly, &cyclotomic(d));
        }
    }
    poly
}

/// Remainder of an integer polynomial modulo the monic polynomial phi.
pub fn reduce_mod(poly: &[i64], phi: &[i64]) -> Vec<i64> {
    let mut poly = poly.to_vec();
    let deg = phi.len() - 1;
    for i in (deg..poly.len()).rev() {
        let q = poly[i];
        if q != 0 {
            for (j, c) in phi.iter().enumerate() {
                poly[i - deg + j] -= q * c;
            }
        }
    }
    poly.resize(deg, 0);
    poly
}

fn intensity_mod(ks: [i64; 3], n: i64, phi: &[i64]) -> Vec<i64> {
    let mut poly = vec![0i64; n as usize];
    for ki in ks {
        for kj in ks {
            poly[(ki - kj).rem_euclid(n) as usize] += 1;
        }
    }
    reduce_mod(&poly, phi)
}

/// |sum of zeta_n^k|^2 = sum over ordered pairs of zeta_n^(k_i - k_j), as an element
/// of Z[x] modulo the n-th cyclotomic polynomial. Two such elements are equal exactly
/// when their reduced coefficient tuples are equal.
pub fn intensity_cyclotomic(ks: [i64; 3], n: i64) -> Vec<i64> {
    intensity_mod(ks, n, &cyclotomic(n as usize))
}

// ------------------------------------------------------------- Gaussian integers
pub type G = (i64, i64);
pub type Pair = (G, G);

pub fn gnorm(z: G) -> i64 {
    z.0 * z.0 + z.1 * z.1
}
pub fn gadd(z: G, w: G) -> G {
    (z.0 + w.0, z.1 + w.1)
}
pub fn gmul(z: G, w: G) -> G {
    (z.0 * w.0 - z.1 * w.1, z.0 * w.1 + z.1 * w.0)
}
pub fn gconj(z: G) -> G {
    (z.0, -z.1)
}

pub const GI: G = (0, 1);
pub const UNITS: [G; 4] = [(1, 0), (0, 1), (-1, 0), (0, -1)];

pub fn weights(p: Pair) -> (i64, i64) {
    (gnorm(p.0), gnorm(p.1))
}
pub fn mix(p: Pair) -> i64 {
    gnorm(gadd(p.0, p.1))
}
pub fn quad(p: Pair) -> i64 {
    gnorm(gadd(p.0, gmul(GI, p.1)))
}
/// (c, s) = (Re, Im) of conj(z1) z2.
pub fn rel(p: Pair) -> G {
    gmul(gconj(p.0), p.1)
}
pub type Readouts = ((i64, i64), i64, i64);
pub fn readouts(p: Pair) -> Readouts {
    (weights(p), mix(p), quad(p))
}
pub fn coherent(w1: i64, w2: i64, m: i64, q: i64) -> bool {
    (m - w1 - w2).pow(2) + (w1 + w2 - q).pow(2) == 4 * w1 * w2
}

/// pairs: (report, decision). True when each report has one decision.
pub fn is_function<R: Ord, D: PartialEq>(pairs: impl IntoIterator<Item = (R, D)>) -> bool {
    let mut seen: BTreeMap<R, D> = BTreeMap::new();
    for (r, d) in pairs {
        match seen.get(&r) {
            Some(old) if *old != d => return false,
            Some(_) => {}
            None => {
                seen.insert(r, d);
            }
        }
    }
    true
}

// ----------------------------------------------------------------- the censuses
fn put(c: &mut Counts, k: &str, v: J) {
    c.insert(k.to_string(), v);
}

pub fn gap_census(tally: &mut u64) -> Counts {
    let (mut classes, mut bad) = (0, 0);
    for n in 1..=MAX_SEARCH_ORDER {
        for d1 in 0..n {
            for d2 in 0..n {
                classes += 1;
                if lifted_cost_search(&[0, d1, d2], n, tally, None) != gap_cost(n, d1, d2) {
                    bad += 1;
                }
            }
        }
    }
    let (mut wide, mut above, mut below, mut below_inside) = (0, 0, 0, 0);
    for d1 in -6..12i64 {
        for d2 in -6..12i64 {
            wide += 1;
            let true_min = lifted_cost_search(&[0, d1.rem_euclid(6), d2.rem_euclid(6)], 6, tally, None);
            let g = gap_cost(6, d1, d2);
            if g > true_min {
                above += 1;
            }
            if g < true_min {
                below += 1;
                if (0..6).contains(&d1) && (0..6).contains(&d2) {
                    below_inside += 1;
                }
            }
        }
    }
    let mut c = Counts::new();
    put(&mut c, "gap_classes_searched", ji(classes));
    put(&mut c, "gap_formula_vs_search_disagreements", ji(bad));
    put(&mut c, "order6_wide_labels", ji(wide));
    put(&mut c, "order6_wide_formula_above_minimum", ji(above));
    put(&mut c, "order6_wide_formula_below_minimum", ji(below));
    put(&mut c, "order6_wide_formula_below_minimum_inside_range", ji(below_inside));
    c
}

/// Class -> the set of (searched minimum cost, intensity) seen on its fibre.
pub type ByClass = BTreeMap<(i64, i64), BTreeSet<(i64, i64)>>;

pub fn order6_census(tally: &mut u64) -> (ByClass, Counts) {
    let mut by_class = ByClass::new();
    let mut cost_cache: BTreeMap<[i64; 3], i64> = BTreeMap::new();
    let mut triples = 0;
    for a in 0..12 {
        for b in 0..12 {
            for c in 0..12 {
                let k = [a, b, c];
                triples += 1;
                *tally += 1;
                let res = [a % 6, b % 6, c % 6];
                let cost = match cost_cache.get(&res) {
                    Some(&v) => v,
                    None => {
                        let v = lifted_cost_search(&res, 6, tally, None);
                        cost_cache.insert(res, v);
                        v
                    }
                };
                by_class.entry(rel_hol6(k)).or_default().insert((cost, intensity6(k)));
            }
        }
    }
    let residues: Vec<[i64; 3]> =
        (0..6).flat_map(|a| (0..6).flat_map(move |b| (0..6).map(move |c| [a, b, c]))).collect();
    let (mut pair_count, mut orbit_bad) = (0, 0);
    for k in &residues {
        for kk in &residues {
            pair_count += 1;
            *tally += 1;
            let shifted = (0..6).any(|s| k.iter().zip(kk).all(|(x, y)| (y - x - s).rem_euclid(6) == 0));
            if (rel_hol6(*k) == rel_hol6(*kk)) != shifted {
                orbit_bad += 1;
            }
        }
    }
    let distinct = |v: &BTreeSet<(i64, i64)>, first: bool| {
        v.iter().map(|&(c, i)| if first { c } else { i }).collect::<BTreeSet<i64>>().len()
    };
    let cost_bad = by_class.values().filter(|v| distinct(v, true) > 1).count() as i64;
    let int_bad = by_class.values().filter(|v| distinct(v, false) > 1).count() as i64;
    let mut rows: BTreeMap<(i64, i64), i64> = BTreeMap::new();
    for v in by_class.values() {
        for pair in v {
            *rows.entry(*pair).or_insert(0) += 1;
        }
    }
    let table = J::arr(rows.iter().map(|(&(c, i), &cnt)| jl(&[c, i, cnt])));
    let mut by_cost: BTreeMap<i64, BTreeSet<i64>> = BTreeMap::new();
    let mut by_int: BTreeMap<i64, BTreeSet<i64>> = BTreeMap::new();
    for &(c, i) in rows.keys() {
        by_cost.entry(c).or_default().insert(i);
        by_int.entry(i).or_default().insert(c);
    }
    let several = |m: &BTreeMap<i64, BTreeSet<i64>>| m.values().filter(|v| v.len() > 1).count() as i64;
    let mut c = Counts::new();
    put(&mut c, "order6_triples", ji(triples));
    put(&mut c, "order6_classes", ji(by_class.len() as i64));
    put(&mut c, "order6_fibres_cost_not_constant", ji(cost_bad));
    put(&mut c, "order6_fibres_intensity_not_constant", ji(int_bad));
    put(&mut c, "order6_residue_triple_pairs", ji(pair_count));
    put(&mut c, "order6_fibre_vs_orbit_disagreements", ji(orbit_bad));
    put(&mut c, "order6_table", table);
    put(&mut c, "order6_cost_values_with_several_intensities", ji(several(&by_cost)));
    put(&mut c, "order6_intensity_values_with_several_costs", ji(several(&by_int)));
    (by_class, c)
}

pub fn cyclotomic_census(tally: &mut u64) -> Counts {
    let mut failing = Vec::new();
    for n in 1..=MAX_CYCLOTOMIC_ORDER {
        let phi = cyclotomic(n as usize);
        let mut pairs = Vec::new();
        for d1 in 0..n {
            for d2 in 0..n {
                *tally += 1;
                pairs.push((intensity_mod([0, d1, d2], n, &phi), gap_cost(n, d1, d2)));
            }
        }
        if !is_function(pairs) {
            failing.push(n);
        }
    }
    let same = (intensity_cyclotomic([0, 0, 8], 24) == intensity_cyclotomic([0, 3, 9], 24)) as i64;
    let mut c = Counts::new();
    put(&mut c, "orders_cost_not_a_function_of_intensity", jl(&failing));
    put(&mut c, "order24_named_pair", J::arr([jl(&[gap_cost(24, 0, 8), gap_cost(24, 3, 9)]), ji(same)]));
    c
}

pub fn readout_census(tally: &mut u64) -> (Vec<Pair>, Counts) {
    let mut pts: Vec<Pair> = Vec::new();
    for a in -BOX..=BOX {
        for b in -BOX..=BOX {
            for c in -BOX..=BOX {
                for d in -BOX..=BOX {
                    pts.push(((a, b), (c, d)));
                }
            }
        }
    }
    *tally += pts.len() as u64;
    let (mut bad_half, mut bad_norm, mut bad_coh) = (0, 0, 0);
    for &p in &pts {
        let ((w1, w2), m, q) = readouts(p);
        let (c, s) = rel(p);
        let (x, y) = (m - w1 - w2, w1 + w2 - q);
        if x.rem_euclid(2) != 0 || y.rem_euclid(2) != 0 || (x.div_euclid(2), y.div_euclid(2)) != (c, s) {
            bad_half += 1;
        }
        if c * c + s * s != w1 * w2 {
            bad_norm += 1;
        }
        if !coherent(w1, w2, m, q) {
            bad_coh += 1;
        }
    }
    let unit_pairs: Vec<Pair> = UNITS.iter().flat_map(|&u| UNITS.iter().map(move |&v| (u, v))).collect();
    *tally += unit_pairs.len() as u64;
    let hits = unit_pairs.iter().filter(|&&p| readouts(p) == ((1, 1), 2, 3)).count() as i64;
    let norm3 = (-1..2i64).flat_map(|a| (-1..2i64).map(move |b| a * a + b * b)).filter(|&v| v == 3).count() as i64;
    let mut c = Counts::new();
    put(&mut c, "box_pairs", ji(pts.len() as i64));
    put(&mut c, "halved_decoder_disagreements", ji(bad_half));
    put(&mut c, "norm_identity_disagreements", ji(bad_norm));
    put(&mut c, "coherence_identity_disagreements", ji(bad_coh));
    put(&mut c, "unit_pairs_with_readouts_1_1_2_3", ji(hits));
    put(&mut c, "tuple_3_3_12_6", jl(&[coherent(3, 3, 12, 6) as i64, norm3]));
    (pts, c)
}

/// Outcome of the valid controls and of the eleven negative cases.
pub struct Controls {
    pub control_ok: bool,
    pub fixed_lift_minima: [i64; 2],
    pub refused_claims: i64,
    pub negatives_refused: bool,
}

pub fn controls(pts: &[Pair], by_class: &ByClass, tally: &mut u64) -> Controls {
    let mut refused = 0;
    let (a_triple, b_triple) = ([0, 0, 2], [0, 1, 2]);
    let ca = lifted_cost_search(&a_triple, 6, tally, None);
    let cb = lifted_cost_search(&b_triple, 6, tally, None);
    // valid controls: the values the Lean statements name
    let control_ok = ca == 2
        && cb == 2
        && gap_cost(6, 0, 2) == 2
        && gap_cost(6, 1, 2) == 2
        && intensity6(a_triple) == 3
        && intensity6(b_triple) == 4
        && rel_hol6(a_triple) == (0, 2)
        && rel_hol6(b_triple) == (1, 2)
        && readouts(((1, 0), (0, -1))) == ((1, 1), 2, 4)
        && is_function(pts.iter().map(|&p| (readouts(p), rel(p))));
    *tally += pts.len() as u64;
    // negative 1: equal minima under the fixed lift (first phase lifted by one turn)
    let fa = fixed_lift_minimum(&[6, 0, 2], tally);
    let fb = fixed_lift_minimum(&[6, 1, 2], tally);
    if ca == cb && fa != fb {
        refused += 1;
    }
    // negative 2: the gap formula without the wrap-around gap, at the class (0, 0)
    if gap_cost_without_wrap(6, 0, 0) != lifted_cost_search(&[0, 0, 0], 6, tally, None) {
        refused += 1;
    }
    // negative 3: the gap formula as an attained value outside the residue range
    if gap_cost(6, 3, 9) != lifted_cost_search(&[0, 3, 9 % 6], 6, tally, None) {
        refused += 1;
    }
    // One (cost, intensity) per class: the least recorded pair (the fibres are constant
    // when the order-6 census passes, so the choice does not matter then).
    let classes: BTreeMap<(i64, i64), (i64, i64)> =
        by_class.iter().filter_map(|(h, v)| v.iter().next().map(|p| (*h, *p))).collect();
    // negative 4: a decoder from the minimum cost to the intensity, on the named classes
    if let (Some(x), Some(y)) = (classes.get(&(0, 2)), classes.get(&(1, 2))) {
        if x.0 == y.0 && x.1 != y.1 && !is_function(classes.values().copied()) {
            refused += 1;
        }
    }
    // negative 5: a decoder from the intensity to the class
    if !is_function(classes.iter().map(|(h, &(_, i))| (i, *h))) {
        refused += 1;
    }
    // negative 6: a decoder from the first difference alone to the intensity
    if !is_function(classes.iter().map(|(h, &(_, i))| (h.0, i))) {
        refused += 1;
    }
    // negative 7: the minimum cost as a function of the intensity at order 24
    if intensity_cyclotomic([0, 0, 8], 24) == intensity_cyclotomic([0, 3, 9], 24)
        && gap_cost(24, 0, 8) != gap_cost(24, 3, 9)
        && lifted_cost_search(&[0, 0, 8], 24, tally, None) == gap_cost(24, 0, 8)
        && lifted_cost_search(&[0, 3, 9], 24, tally, None) == gap_cost(24, 3, 9)
    {
        refused += 1;
    }
    // negative 8: the same minimum with lifts by half turns
    if lifted_cost_search(&a_triple, 6, tally, Some(3)) != ca {
        refused += 1;
    }
    // negative 9: a decoder from the three readouts to Re z1, on (1, 1) and (i, i)
    let (p, q): (Pair, Pair) = (((1, 0), (1, 0)), ((0, 1), (0, 1)));
    if readouts(p) == readouts(q) && (p.0).0 != (q.0).0 && !is_function(pts.iter().map(|&t| (readouts(t), (t.0).0))) {
        refused += 1;
    }
    *tally += pts.len() as u64;
    // negative 10: the coherence identity as a sufficient condition, on (3, 3, 12, 6)
    if coherent(3, 3, 12, 6) && !(-1..2i64).any(|a| (-1..2i64).any(|b| a * a + b * b == 3)) {
        refused += 1;
    }
    // negative 11: a refusal of the tuple (1, 1, 2, 4), which the pair (1, -i) produces
    if coherent(1, 1, 2, 4) && readouts(((1, 0), (0, -1))) == ((1, 1), 2, 4) {
        refused += 1;
    }
    Controls { control_ok, fixed_lift_minima: [fa, fb], refused_claims: refused, negatives_refused: refused == 11 }
}

/// The result of one run.
pub struct RunResult {
    pub ok: bool,
    /// Entries `{"count", "expected", "got"}`.
    pub mismatches: Vec<J>,
    pub bound: &'static str,
    pub control_ok: bool,
    pub negatives_refused: bool,
    pub counts: Counts,
}

impl RunResult {
    /// Compare the counts with the expectation. `ok` holds exactly when every count is
    /// expected with the same value and both control flags hold.
    pub fn compare(counts: Counts, expected: &Counts, control_ok: bool, negatives_refused: bool, bound: &'static str) -> Self {
        let mismatch = |k: &str, e: J, g: J| J::obj([("count", J::s(k)), ("expected", e), ("got", g)]);
        let mut mismatches: Vec<J> = counts
            .iter()
            .filter(|(k, v)| expected.get(*k) != Some(*v))
            .map(|(k, v)| mismatch(k, expected.get(k).cloned().unwrap_or(J::Null), v.clone()))
            .collect();
        let ok = mismatches.is_empty() && control_ok && negatives_refused;
        if !control_ok {
            mismatches.push(mismatch("control", J::Bool(true), J::Bool(false)));
        }
        if !negatives_refused {
            mismatches.push(mismatch("negatives_refused", J::Bool(true), J::Bool(false)));
        }
        RunResult { ok, mismatches, bound, control_ok, negatives_refused, counts }
    }

    /// The names of the counts that disagree with the expectation.
    pub fn mismatch_names(&self) -> Vec<String> {
        self.mismatches
            .iter()
            .filter_map(|m| match m {
                J::Obj(items) => items.iter().find(|(k, _)| k == "count").and_then(|(_, v)| match v {
                    J::Str(s) => Some(s.clone()),
                    _ => None,
                }),
                _ => None,
            })
            .collect()
    }

    pub fn to_json(&self) -> J {
        let mut items: Vec<(String, J)> = vec![
            ("ok".into(), J::Bool(self.ok)),
            ("mismatches".into(), J::Arr(self.mismatches.clone())),
            ("label".into(), J::s(LABEL)),
            ("bound".into(), J::s(self.bound)),
            ("control_ok".into(), J::Bool(self.control_ok)),
            ("negatives_refused".into(), J::Bool(self.negatives_refused)),
        ];
        items.extend(self.counts.iter().map(|(k, v)| (k.clone(), v.clone())));
        J::Obj(items)
    }
}

pub fn run_checks(expected: &Counts) -> RunResult {
    let mut tally = 0u64;
    let mut counts = gap_census(&mut tally);
    let (by_class, c6) = order6_census(&mut tally);
    counts.extend(c6);
    counts.extend(cyclotomic_census(&mut tally));
    let (pts, cr) = readout_census(&mut tally);
    counts.extend(cr);
    let ctl = controls(&pts, &by_class, &mut tally);
    put(&mut counts, "fixed_lift_minima_first_phase_one_turn", jl(&ctl.fixed_lift_minima));
    put(&mut counts, "refused_claims", ji(ctl.refused_claims));
    put(&mut counts, "cost", J::i(tally));
    RunResult::compare(counts, expected, ctl.control_ok, ctl.negatives_refused, BOUND)
}

/// The two output lines (JSON with sorted keys, then PASS or FAIL) and the exit status.
pub fn report(res: &RunResult) -> (String, i32) {
    let opts = jsonw::Opts { indent: None, ensure_ascii: true, sort_keys: true };
    let text = format!("{}\n{}", jsonw::dumps(&res.to_json(), opts), if res.ok { "PASS" } else { "FAIL" });
    (text, if res.ok { 0 } else { 1 })
}

/// Takes no flags (arguments are ignored, as in the Python script).
pub fn main(_args: &[String]) -> i32 {
    let (text, code) = report(&run_checks(&expected()));
    println!("{text}");
    code
}
