//! Finite computation: sections, outer-blind countermodel, gauge classes and repair price of
//! the chord square over Z_N for N in {2, 3, 4}.
//!
//! What is computed. Four vertices v0..v3, five arrows in the order e01, e13, e32, e20, e03
//! (the outer cycle v0 v1 v3 v2 plus the chord v0 v3), a value in Z_N on each arrow (N^5
//! assignments for each N). Two faces: T1 = v0 v1 v3 (face sum w01 + w13 - w03) and
//! T2 = v0 v3 v2 (face sum w03 + w32 + w20); outer sum = w01 + w13 + w32 + w20. A section is a
//! labelling theta of the vertices with w_e = theta(head) - theta(tail) on every arrow.
//!  1. Section existence by brute force over all N^4 labellings, against the two-face flatness
//!     test; the number of disagreements is reported.
//!  2. The outer-blind criterion "outer sum is zero" against the brute-force search: count of
//!     assignments where it is wrong, and the smallest one (lexicographic on the arrow order).
//!  3. Gauge classes: orbits under w -> w + d0(theta), by union-find on the four unit
//!     relabellings, against the invariant (T1 sum, T2 sum); class count and sizes.
//!  4. Repair price. Task: reach an assignment that has a section. Comparison class: all
//!     assignments over the same Z_N on the same five arrows. Cost measure: number of arrows
//!     whose value changes (Hamming distance). Computed by exhaustive search over all targets
//!     that have a section, against the closed rule (0 if both face sums vanish; 1 if one
//!     vanishes or they are opposite; else 2); distribution per N.
//!
//! Negative cases: the outer-blind criterion must disagree with the search on the named
//! smallest assignment; a claimed one-arrow repair of a price-2 assignment is refused.
//!
//! Source: 19L57G1 at revision 217130a61a1c591d42f746f7508ffa27b6f7b03b
//! (research/natural_sections/...). The code is written anew.
//!
//! Bound: N in {2, 3, 4}. Cost measure "work units" = labelling checks + assignment-target
//! comparisons performed (a count of loop steps); it is not a bound on work for other N.
//!
//! A pass shows the counts at N = 2, 3, 4. It does not show anything for N > 4, for other
//! groups, any general statement about the price, or anything about other cost measures.
//! Lean module: WitnessedDifference.ChordSquareRepairPrice (DAG node DER-133); this check does
//! not read it. Arithmetic is integer only.

use crate::pyjson::J;
use std::collections::{BTreeMap, BTreeSet};

pub const LABEL: &str = "FINITE_COMPUTATION";
pub const MODULI: [usize; 3] = [2, 3, 4];
pub const BOUND: &str = "N in {2,3,4}; all N^5 assignments, N^4 labellings, N^5 targets each";
/// e01 e13 e32 e20 e03 as (tail, head).
pub const ARROWS: [(usize, usize); 5] = [(0, 1), (1, 3), (3, 2), (2, 0), (0, 3)];

pub type W = [usize; 5];

fn ints(v: &[i64]) -> J {
    J::Arr(v.iter().map(|x| J::from(*x)).collect())
}

/// The expected counts, as a key-sorted map.
pub fn expected() -> BTreeMap<String, J> {
    let mut e = BTreeMap::new();
    let mut put = |k: &str, v: J| {
        e.insert(k.to_string(), v);
    };
    for (n, total, sections, outer_zero, wrong, classes, size) in [
        (2, 32, 8, 16, 8, 4, 8),
        (3, 243, 27, 81, 54, 9, 27),
        (4, 1024, 64, 256, 192, 16, 64),
    ] {
        put(&format!("n{n}_total"), J::from(total));
        put(&format!("n{n}_sections"), J::from(sections));
        put(&format!("n{n}_search_vs_flat_disagreements"), J::from(0));
        put(&format!("n{n}_outer_zero"), J::from(outer_zero));
        put(&format!("n{n}_outer_blind_wrong"), J::from(wrong));
        put(&format!("n{n}_smallest_outer_blind"), ints(&[0, 0, 0, 0, 1]));
        put(&format!("n{n}_classes"), J::from(classes));
        put(&format!("n{n}_class_size"), J::from(size));
        put(&format!("n{n}_union_find_vs_invariant_disagreements"), J::from(0));
        put(&format!("n{n}_price_vs_rule_disagreements"), J::from(0));
    }
    put("n2_price_counts", ints(&[8, 24, 0]));
    put("n3_price_counts", ints(&[27, 162, 54]));
    put("n4_price_counts", ints(&[64, 576, 384]));
    put("n2_price_class_counts", ints(&[1, 3, 0]));
    put("n3_price_class_counts", ints(&[1, 6, 2]));
    put("n4_price_class_counts", ints(&[1, 9, 6]));
    put("refused_one_arrow_claims_n3", J::from(10));
    put("cost", J::from(339461));
    e
}

/// All N^5 assignments in lexicographic order.
pub fn all_assignments(n: usize) -> Vec<W> {
    let mut out = Vec::with_capacity(n.pow(5));
    for a in 0..n {
        for b in 0..n {
            for c in 0..n {
                for d in 0..n {
                    for e in 0..n {
                        out.push([a, b, c, d, e]);
                    }
                }
            }
        }
    }
    out
}

pub fn face_sums(w: &W, n: usize) -> (usize, usize) {
    ((w[0] + w[1] + n - w[4]) % n, (w[4] + w[2] + w[3]) % n)
}

pub fn outer_sum(w: &W, n: usize) -> usize {
    (w[0] + w[1] + w[2] + w[3]) % n
}

/// Path A: search all N^4 labellings in lexicographic order; `tally` counts labellings tried.
pub fn has_section_search(w: &W, n: usize, tally: &mut u64) -> bool {
    for t0 in 0..n {
        for t1 in 0..n {
            for t2 in 0..n {
                for t3 in 0..n {
                    let theta = [t0, t1, t2, t3];
                    *tally += 1;
                    if ARROWS.iter().enumerate().all(|(i, (t, h))| (theta[*h] + n - theta[*t]) % n == w[i]) {
                        return true;
                    }
                }
            }
        }
    }
    false
}

/// Path B: the two-face flatness test.
pub fn has_section_faces(w: &W, n: usize) -> bool {
    face_sums(w, n) == (0, 0)
}

/// The outer-blind criterion; it is wrong, and the census counts where.
pub fn wrong_outer_criterion(w: &W, n: usize) -> bool {
    outer_sum(w, n) == 0
}

pub fn hamming(u: &W, v: &W) -> usize {
    u.iter().zip(v).filter(|(a, b)| a != b).count()
}

pub fn price_rule(w: &W, n: usize) -> usize {
    let (f1, f2) = face_sums(w, n);
    if f1 == 0 && f2 == 0 {
        0
    } else if f1 == 0 || f2 == 0 || (f1 + f2) % n == 0 {
        1
    } else {
        2
    }
}

/// Accept a claimed repair only if the target has a section (search) and differs from `w` on
/// at most `claimed_cost` arrows.
pub fn verify_repair(w: &W, target: &W, n: usize, claimed_cost: usize, tally: &mut u64) -> bool {
    has_section_search(target, n, tally) && hamming(w, target) <= claimed_cost
}

fn find(parent: &mut [usize], mut x: usize) -> usize {
    while parent[x] != x {
        parent[x] = parent[parent[x]];
        x = parent[x];
    }
    x
}

pub fn census_for(n: usize, tally: &mut u64) -> BTreeMap<String, J> {
    let assigns = all_assignments(n);
    let mut sections: Vec<W> = Vec::new();
    let mut dis = 0i64;
    for w in &assigns {
        let s = has_section_search(w, n, tally);
        if s != has_section_faces(w, n) {
            dis += 1;
        }
        if s {
            sections.push(*w);
        }
    }
    let sec_set: BTreeSet<W> = sections.iter().copied().collect();
    let outer_zero: Vec<W> = assigns.iter().copied().filter(|w| wrong_outer_criterion(w, n)).collect();
    let wrong: Vec<W> = outer_zero.iter().copied().filter(|w| !sec_set.contains(w)).collect();
    let wrong_other = sec_set.iter().filter(|w| !wrong_outer_criterion(w, n)).count();
    let smallest = wrong.iter().min().copied();

    // gauge classes by union-find on unit relabellings
    let index: BTreeMap<W, usize> = assigns.iter().enumerate().map(|(i, w)| (*w, i)).collect();
    let mut parent: Vec<usize> = (0..assigns.len()).collect();
    for w in &assigns {
        for v in 0..4 {
            let mut u = *w;
            for (i, (t, h)) in ARROWS.iter().enumerate() {
                if *h == v {
                    u[i] = (u[i] + 1) % n;
                }
                if *t == v {
                    u[i] = (u[i] + n - 1) % n;
                }
            }
            let a = find(&mut parent, index[w]);
            let b = find(&mut parent, index[&u]);
            if a != b {
                parent[a] = b;
            }
        }
    }
    let mut comps: BTreeMap<usize, BTreeSet<W>> = BTreeMap::new();
    for w in &assigns {
        let root = find(&mut parent, index[w]);
        comps.entry(root).or_default().insert(*w);
    }
    let mut inv: BTreeMap<(usize, usize), BTreeSet<W>> = BTreeMap::new();
    for w in &assigns {
        inv.entry(face_sums(w, n)).or_default().insert(*w);
    }
    let uf_part: BTreeSet<&BTreeSet<W>> = comps.values().collect();
    let inv_part: BTreeSet<&BTreeSet<W>> = inv.values().collect();
    let uf_dis = uf_part.symmetric_difference(&inv_part).count();
    let sizes: BTreeSet<usize> = comps.values().map(|c| c.len()).collect();

    // repair price by exhaustive search over all targets that have a section
    let mut price_counts = [0i64; 3];
    let mut class_price: BTreeMap<(usize, usize), usize> = BTreeMap::new();
    let mut price_dis = 0i64;
    for w in &assigns {
        let best = sections.iter().map(|t| hamming(w, t)).min().expect("the zero assignment has a section");
        *tally += sections.len() as u64;
        if best != price_rule(w, n) {
            price_dis += 1;
        }
        // A price above 2 has no slot in the report; it is counted as a disagreement with the
        // rule above and left out of the distribution.
        if best < 3 {
            price_counts[best] += 1;
        }
        class_price.insert(face_sums(w, n), best);
    }
    let class_counts: Vec<i64> =
        (0..3).map(|k| class_price.values().filter(|v| **v == k).count() as i64).collect();

    let mut out = BTreeMap::new();
    let mut put = |k: &str, v: J| {
        out.insert(format!("n{n}_{k}"), v);
    };
    put("total", J::from(assigns.len()));
    put("sections", J::from(sections.len()));
    put("search_vs_flat_disagreements", J::from(dis));
    put("outer_zero", J::from(outer_zero.len()));
    put("outer_blind_wrong", J::from(wrong.len() + wrong_other));
    put("smallest_outer_blind", match smallest {
        Some(w) => J::Arr(w.iter().map(|x| J::from(*x)).collect()),
        None => J::Null,
    });
    put("classes", J::from(comps.len()));
    put("class_size", if sizes.len() == 1 { J::from(*sizes.iter().next().unwrap()) } else { J::from(-1) });
    put("union_find_vs_invariant_disagreements", J::from(uf_dis));
    put("price_counts", ints(&price_counts));
    put("price_class_counts", ints(&class_counts));
    put("price_vs_rule_disagreements", J::from(price_dis));
    out
}

pub struct Controls {
    pub control_ok: bool,
    pub negatives_refused: bool,
    pub refused_one_arrow_claims_n3: i64,
}

/// Valid control and negative cases, all over Z_3.
pub fn controls(tally: &mut u64) -> Controls {
    let n = 3;
    let mut negatives_refused = true;
    // valid: (1,0,0,0,0) has price 1; change arrow e01 to 0, verified independently.
    let w = [1, 0, 0, 0, 0];
    let control_ok = verify_repair(&w, &[0; 5], n, 1, tally)
        && !has_section_search(&w, n, tally)
        && price_rule(&w, n) == 1;
    // negative 1: the outer-blind criterion on the smallest named instance
    let blind = [0, 0, 0, 0, 1];
    if !(wrong_outer_criterion(&blind, n) && !has_section_search(&blind, n, tally)) {
        negatives_refused = false;
    }
    // negative 2: price-2 instance, every one-arrow claim must be refused
    let p2 = [1, 0, 1, 0, 0];
    let mut refused = 0;
    if price_rule(&p2, n) != 2 {
        negatives_refused = false;
    }
    for i in 0..5 {
        for val in 0..n {
            if val == p2[i] {
                continue;
            }
            let mut t = p2;
            t[i] = val;
            if verify_repair(&p2, &t, n, 1, tally) {
                negatives_refused = false;
            } else {
                refused += 1;
            }
        }
    }
    // the same instance has an honest cost-2 repair (e01 -> 0, e32 -> 0)
    if !verify_repair(&p2, &[0; 5], n, 2, tally) {
        negatives_refused = false;
    }
    Controls { control_ok, negatives_refused, refused_one_arrow_claims_n3: refused }
}

/// Run the census and compare it with `expected`. The result is an object; print it with
/// sorted keys.
pub fn run_checks(expected: &BTreeMap<String, J>) -> J {
    let mut tally = 0u64;
    let mut counts: BTreeMap<String, J> = BTreeMap::new();
    for n in MODULI {
        counts.extend(census_for(n, &mut tally));
    }
    let ctl = controls(&mut tally);
    counts.insert("refused_one_arrow_claims_n3".into(), J::from(ctl.refused_one_arrow_claims_n3));
    counts.insert("cost".into(), J::from(tally));
    let mut mismatches: Vec<J> = counts
        .iter()
        .filter(|(k, v)| expected.get(*k) != Some(v))
        .map(|(k, v)| {
            crate::jobj! { "count" => k, "expected" => expected.get(k).cloned().unwrap_or(J::Null), "got" => v.clone() }
        })
        .collect();
    let ok = mismatches.is_empty() && ctl.control_ok && ctl.negatives_refused;
    if !ctl.control_ok {
        mismatches.push(crate::jobj! { "count" => "control", "expected" => true, "got" => false });
    }
    if !ctl.negatives_refused {
        mismatches.push(crate::jobj! { "count" => "negatives_refused", "expected" => true, "got" => false });
    }
    let mut res = crate::jobj! {
        "ok" => ok, "mismatches" => J::Arr(mismatches), "label" => LABEL, "bound" => BOUND,
        "cost" => tally, "control_ok" => ctl.control_ok, "negatives_refused" => ctl.negatives_refused,
    };
    for (k, v) in counts {
        res.set(&k, v);
    }
    res
}

/// Print the report and the verdict; return the exit code.
pub fn main() -> i32 {
    let res = run_checks(&expected());
    println!("{}", res.dumps(None, true));
    let ok = res["ok"] == J::Bool(true);
    println!("{}", if ok { "PASS" } else { "FAIL" });
    if ok {
        0
    } else {
        1
    }
}
