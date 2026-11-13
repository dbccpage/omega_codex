//! Finite computation: sharp-observer census on 3 and 4 points, family-knowledge census,
//! and a window-distinct colouring constructor for k <= 4, d <= 2.
//!
//! Port of the former `scripts/check_sharp_observer_census.py`.
//!
//! What is computed, on which objects.
//! - Carrier: the points 0..n-1 with n = 3 or 4. An actor is a table D -> range(n) (all n^n
//!   of them; every fibre partition occurs). A view is a subset of the carrier, written as a
//!   bit mask; an observer is a tuple of m views (m = 1 or 2). The observer separates two
//!   points when some view holds exactly one of them. The observer is SHARP for an actor
//!   when "observer separates x, y" holds exactly when the actor gives x, y different values.
//!   It is SUFFICIENT when points it merges are merged by the actor, CONSISTENT when points it
//!   separates are separated by the actor. It is ABSOLUTE when, for every table on the
//!   carrier, points it merges get equal values (adequate for every question).
//! - Part 1 (sharp observers): resolution census (an actor has a sharp m-view observer exactly
//!   when it has at most 2^m fibres, against exhaustive search over observers; the bit
//!   observer of the fibre index), absolute-observer census (adequacy over every table
//!   against "all distinct pairs are separated"), the sufficient/consistent split of sharp
//!   (over-informative and under-informative counts), and the partition census (actors
//!   sharply observed by one observer share a partition).
//! - Part 2 (knowledge): over the eleven families of at most two questions drawn from a
//!   four-question pool (parity, half, indicator of 1, constant 0) on 4 points and on 3
//!   points, and over all 27 tables on 3 points as questions: knowledge as determination by
//!   the joint signature, information as the number of distinct joint signatures, and the
//!   statements of the Lean module listed below (counts of cases, known cases, violations).
//! - Part 3 (capacity): for each k <= 4, d <= 2 with k^(2d+1) <= 1100 (twelve pairs), a
//!   coloured linear arrangement of n = k^(2d+1) + 2d + 1 positions built from a cyclic de
//!   Bruijn sequence (Lyndon-word concatenation, written here), checked by an independent
//!   function that slices every radius-d window of the interior positions d < i, i + d < n and
//!   requires them pairwise distinct. Exhaustive forced collision at n = k^(2d+1) + 2d + 2 for
//!   the pairs (k, d) with k^n <= 4096.
//!
//! Source: 19L57G1 at revision 217130a61a1c591d42f746f7508ffa27b6f7b03b, paths
//! research/two_theorems/model.py and research/two_theorems/CLAIMS.md (cells TT-05, TT-06,
//! TT-07c, TT-08 to TT-13, TT-15c, TT-42c, TT-44c). The code is written anew from what those
//! files check; the legacy model was run read-only only to obtain reference numbers.
//!
//! Bound: carriers of 3 and 4 points; observers of 1 view (3 points) and 2 views (3 and 4
//! points); every table on the carrier; families of at most 2 questions from a pool of 4;
//! (k, d) with k <= 4, d <= 2; forced collision exhaustive for k^n <= 4096.
//!
//! Cost measure: the number of (object, object) cases examined, summed over the censuses
//! (observer-by-actor pairs, family-by-question pairs, colourings, windows). It is a count of
//! cases looked at, not a bound on work.
//!
//! A pass shows: at these carriers, view counts, families and (k, d), the recomputed counts
//! equal the stored counts, the criterion and the exhaustive search never disagree, and each
//! constructed colouring has pairwise distinct windows at the stated length. The negative
//! cases (a colouring with one repeated window, a one-view observer on three points) are
//! refused. A pass does not show: any statement for other carriers, other view counts, other
//! (k, d), or the general exactness of the capacity size k^(2d+1) + 2d + 2 (legacy cell
//! TT-07o, not claimed here). The constructions are finite evidence at the tested sizes only.
//!
//! Lean modules used. WitnessedDifference.FamilyKnowledge (DER-101): the knowledge counts
//! instantiate knows_member, knows_mono, knows_comp, not_knows_iff_witness,
//! knows_iff_information_eq, information_append_of_knows, information_lt_of_not_knows,
//! information_mono, information_le_carrier, aggregates_inert_knows. LocalStrategyCapacity
//! (DER-100): the capacity counts instantiate colour_window_collision and the finite
//! tightness fixture radius_one_separates_below_threshold; capacity_bound adds a window-local
//! view, which the census does not have, so it is related and not instantiated. Lean
//! quantifies over all n and all colourings; here only the stated sizes. The sharp-observer
//! counts (Part 1) have no merged Lean counterpart found.
//!
//! AuthorityEffect: None; finite check. Arithmetic is machine integers only (all counts are
//! far below the overflow range).

use crate::jsonw::{self, J};
use std::collections::{BTreeMap, BTreeSet};

pub const LABEL: &str = "FINITE_COMPUTATION";
pub const BOUND: &str = "carriers of 3 and 4 points; 1-2 views; all tables; families of <= 2 from a pool of 4; \
(k, d) with k <= 4, d <= 2; forced collision for k^n <= 4096";

pub type Table = Vec<usize>;
pub type Observer = Vec<u32>;
pub type Counts = BTreeMap<String, i64>;

/// All tuples of length `len` over 0..base, in lexicographic order (`itertools.product`).
fn product(base: usize, len: usize) -> Vec<Vec<usize>> {
    let mut out = Vec::new();
    let mut cur = vec![0usize; len];
    if base == 0 && len > 0 {
        return out;
    }
    loop {
        out.push(cur.clone());
        let mut pos = len;
        loop {
            if pos == 0 {
                return out;
            }
            pos -= 1;
            cur[pos] += 1;
            if cur[pos] < base {
                break;
            }
            cur[pos] = 0;
        }
    }
}

// ------------------------------------------------------------------ carriers and observers

/// Every table on the carrier 0..n-1 into range(n).
pub fn tables(n: usize) -> Vec<Table> {
    product(n, n)
}

pub fn observers(n: usize, m: usize) -> Vec<Observer> {
    product(1 << n, m).into_iter().map(|e| e.into_iter().map(|v| v as u32).collect()).collect()
}

/// For each point, the tuple of 0/1 membership in the views of E.
pub fn obs_signature(e: &[u32], n: usize) -> Vec<Vec<u32>> {
    (0..n).map(|x| e.iter().map(|v| (v >> x) & 1).collect()).collect()
}

pub fn pairs_of(n: usize) -> Vec<(usize, usize)> {
    (0..n).flat_map(|x| (x + 1..n).map(move |y| (x, y))).collect()
}

/// Bit mask over unordered pairs: the entries at the two points differ.
fn pair_mask<T: PartialEq>(vals: &[T], n: usize) -> u32 {
    pairs_of(n).iter().enumerate().fold(0, |out, (t, &(x, y))| if vals[x] != vals[y] { out | (1 << t) } else { out })
}

/// Bit mask over unordered pairs: observer separates the pair.
pub fn separation_mask(sigs: &[Vec<u32>], n: usize) -> u32 {
    pair_mask(sigs, n)
}

pub fn table_mask(p: &[usize], n: usize) -> u32 {
    pair_mask(p, n)
}

pub fn fibre_count(p: &[usize]) -> usize {
    p.iter().collect::<BTreeSet<_>>().len()
}

/// Index of the fibre in order of first occurrence.
pub fn fibre_index(p: &[usize]) -> Vec<usize> {
    let mut order: Vec<usize> = Vec::new();
    p.iter()
        .map(|v| match order.iter().position(|o| o == v) {
            Some(i) => i,
            None => {
                order.push(*v);
                order.len() - 1
            }
        })
        .collect()
}

pub fn bit_observer(p: &[usize], m: usize) -> Observer {
    let idx = fibre_index(p);
    (0..m).map(|b| (0..p.len()).filter(|&x| (idx[x] >> b) & 1 == 1).map(|x| 1u32 << x).sum()).collect()
}

fn counts_of(items: &[(&str, i64)]) -> Counts {
    items.iter().map(|&(k, v)| (k.to_string(), v)).collect()
}

// ------------------------------------------------------------------ Part 1: sharp observers

/// An actor has a sharp m-view observer iff it has at most 2^m fibres.
pub fn resolution_census(n: usize, m: usize) -> Counts {
    let kernels: BTreeSet<u32> = observers(n, m).iter().map(|e| separation_mask(&obs_signature(e, n), n)).collect();
    let (mut agree, mut disagree, mut attained) = (0, 0, 0);
    for p in tables(n) {
        let by_search = kernels.contains(&table_mask(&p, n));
        let by_count = fibre_count(&p) <= 1 << m;
        if by_search == by_count {
            agree += 1;
        } else {
            disagree += 1;
        }
        if by_count {
            let e = bit_observer(&p, m);
            if separation_mask(&obs_signature(&e, n), n) == table_mask(&p, n) {
                attained += 1;
            }
        }
    }
    counts_of(&[
        ("presentations", agree + disagree),
        ("agree", agree),
        ("disagree", disagree),
        ("bit_observer_sharp", attained),
    ])
}

/// Adequate for every table: points the observer merges get equal values.
pub fn is_absolute(n: usize, e: &[u32]) -> bool {
    let sigs = obs_signature(e, n);
    for q in tables(n) {
        for x in 0..n {
            for y in 0..n {
                if sigs[x] == sigs[y] && q[x] != q[y] {
                    return false;
                }
            }
        }
    }
    true
}

pub fn separates_all(n: usize, e: &[u32]) -> bool {
    let sigs = obs_signature(e, n);
    pairs_of(n).iter().all(|&(x, y)| sigs[x] != sigs[y])
}

pub fn absolute_census(n: usize, m: usize) -> Counts {
    let (mut cases, mut violations, mut count) = (0, 0, 0);
    for e in observers(n, m) {
        cases += 1;
        let a = is_absolute(n, &e);
        count += a as i64;
        violations += (a != separates_all(n, &e)) as i64;
    }
    counts_of(&[("cases", cases), ("violations", violations), ("absolute", count)])
}

/// sharp iff sufficient and consistent, with the two one-sided counts.
pub fn sufficiency_census(n: usize, m: usize) -> Counts {
    let acts = tables(n);
    let prs = pairs_of(n);
    let (mut cases, mut violations, mut over, mut under) = (0, 0, 0, 0);
    for e in observers(n, m) {
        let sigs = obs_signature(&e, n);
        let kmask = separation_mask(&sigs, n);
        for p in &acts {
            cases += 1;
            let sharp = kmask == table_mask(p, n);
            let sufficient = prs.iter().filter(|&&(x, y)| sigs[x] == sigs[y]).all(|&(x, y)| p[x] == p[y]);
            let consistent = prs.iter().filter(|&&(x, y)| sigs[x] != sigs[y]).all(|&(x, y)| p[x] != p[y]);
            if sharp != (sufficient && consistent) {
                violations += 1;
            }
            if sufficient && !sharp {
                over += 1;
            }
            if consistent && !sufficient {
                under += 1;
            }
        }
    }
    counts_of(&[
        ("cases", cases),
        ("violations", violations),
        ("sufficient_not_sharp", over),
        ("consistent_not_sufficient", under),
    ])
}

/// Both pair counts are ORDERED pairs with the diagonal (i = j) included.
pub fn partition_census(n: usize, m: usize) -> Counts {
    let acts = tables(n);
    let canon: Vec<Vec<usize>> = acts.iter().map(|p| fibre_index(p)).collect();
    let amask: Vec<u32> = acts.iter().map(|p| table_mask(p, n)).collect();
    let (mut pairs, mut viol) = (0, 0);
    for e in observers(n, m) {
        let km = separation_mask(&obs_signature(&e, n), n);
        let sharp_ids: Vec<usize> = (0..acts.len()).filter(|&i| amask[i] == km).collect();
        for &i in &sharp_ids {
            for &j in &sharp_ids {
                pairs += 1;
                if canon[i] != canon[j] {
                    viol += 1;
                }
            }
        }
    }
    let (mut same, mut differs) = (0, 0);
    let obs_of: Vec<Observer> = acts.iter().map(|p| bit_observer(p, m)).collect();
    for i in 0..acts.len() {
        for j in 0..acts.len() {
            if canon[i] == canon[j] {
                same += 1;
                if obs_of[i] != obs_of[j] {
                    differs += 1;
                }
            }
        }
    }
    counts_of(&[
        ("sharp_pairs", pairs),
        ("violations", viol),
        ("same_partition_pairs", same),
        ("observer_differs", differs),
    ])
}

// ------------------------------------------------------------------ Part 2: knowledge

/// parity, half, indicator of 1, constant 0, as tuples over the carrier.
pub fn pool_for(n: usize) -> Vec<Table> {
    vec![
        (0..n).map(|x| x % 2).collect(),
        (0..n).map(|x| x / 2).collect(),
        (0..n).map(|x| (x == 1) as usize).collect(),
        vec![0; n],
    ]
}

pub fn joint_sig(qs: &[&Table], x: usize) -> Vec<usize> {
    qs.iter().map(|q| q[x]).collect()
}

/// Information: the number of distinct joint signatures.
pub fn info(n: usize, qs: &[&Table]) -> usize {
    (0..n).map(|x| joint_sig(qs, x)).collect::<BTreeSet<_>>().len()
}

/// The first pair (x, y) with equal joint signatures and different answers, if any.
pub fn ignorance_witness(n: usize, qs: &[&Table], q: &[usize]) -> Option<(usize, usize)> {
    for x in 0..n {
        for y in 0..n {
            if joint_sig(qs, x) == joint_sig(qs, y) && q[x] != q[y] {
                return Some((x, y));
            }
        }
    }
    None
}

/// Knowledge: the answer is determined by the joint signature. Written as its own loop,
/// not through `ignorance_witness`, so that the witness count compares two computations.
pub fn knows(n: usize, qs: &[&Table], q: &[usize]) -> bool {
    (0..n).all(|x| (0..n).all(|y| joint_sig(qs, x) != joint_sig(qs, y) || q[x] == q[y]))
}

/// Index tuples into a pool of `pool_len` questions, of every size 0..=size.
pub fn families(pool_len: usize, size: usize) -> Vec<Vec<usize>> {
    (0..=size).flat_map(|r| crate::cycle_balance_phi1::combinations(pool_len, r)).collect()
}

/// Counts for the FamilyKnowledge statements over the families (index tuples into the
/// pool) and the given questions.
pub fn knowledge_census(n: usize, pool: &[Table], questions: &[Table]) -> Counts {
    let fams = families(pool.len(), 2);
    let mut c = counts_of(&[
        ("families", fams.len() as i64),
        ("cases", 0),
        ("known", 0),
        ("unknown", 0),
        ("stationarity_violations", 0),
        ("witness_violations", 0),
        ("member_unknown", 0),
        ("mono_pairs", 0),
        ("mono_violations", 0),
        ("info_mono_violations", 0),
        ("info_over_carrier", 0),
        ("extension_cases", 0),
        ("extension_violations", 0),
        ("comp_cases", 0),
        ("comp_violations", 0),
    ]);
    let mut bump = |k: &str| *c.get_mut(k).expect("counter exists") += 1;
    let gmaps = product(n, n); // maps g on the values 0..n-1 (values stay below n)
    for f in &fams {
        let qf: Vec<&Table> = f.iter().map(|&i| &pool[i]).collect();
        if info(n, &qf) > n {
            bump("info_over_carrier");
        }
        for q in questions {
            bump("cases");
            let k = knows(n, &qf, q);
            bump(if k { "known" } else { "unknown" });
            let mut qf_q = qf.clone();
            qf_q.push(q);
            let (i0, i1) = (info(n, &qf), info(n, &qf_q));
            if (i1 == i0) != k || (!k && i1 <= i0) || i1 < i0 {
                bump("stationarity_violations");
            }
            if ignorance_witness(n, &qf, q).is_none() != k {
                bump("witness_violations");
            }
            if k {
                for g in &gmaps {
                    bump("comp_cases");
                    let comp: Table = (0..n).map(|x| g[q[x]]).collect();
                    if !knows(n, &qf, &comp) {
                        bump("comp_violations");
                    }
                }
                for q2 in questions {
                    bump("extension_cases");
                    if knows(n, &qf_q, q2) != knows(n, &qf, q2) {
                        bump("extension_violations");
                    }
                }
            }
        }
        for member in &qf {
            if !knows(n, &qf, member) {
                bump("member_unknown");
            }
        }
        for f2 in &fams {
            if f.iter().all(|i| f2.contains(i)) {
                let q2: Vec<&Table> = f2.iter().map(|&i| &pool[i]).collect();
                if info(n, &qf) > info(n, &q2) {
                    bump("info_mono_violations");
                }
                for q in questions {
                    if knows(n, &qf, q) {
                        bump("mono_pairs");
                        if !knows(n, &q2, q) {
                            bump("mono_violations");
                        }
                    }
                }
            }
        }
    }
    c
}

// ------------------------------------------------------------------ Part 3: capacity

/// Cyclic sequence of length k^w over 0..k-1 in which every word of length w occurs
/// once (concatenation of Lyndon words whose length divides w, in lexicographic order).
pub fn lyndon_de_bruijn(k: i64, w: usize) -> Vec<i64> {
    let mut a: Vec<i64> = vec![-1];
    let mut out = Vec::new();
    while let Some(last) = a.last_mut() {
        *last += 1;
        let m = a.len();
        if w % m == 0 {
            out.extend(a.iter().copied());
        }
        while a.len() < w {
            a.push(a[a.len() - m]);
        }
        while a.last() == Some(&(k - 1)) {
            a.pop();
        }
    }
    out
}

/// Linear arrangement of n = k^(2d+1) + 2d + 1 positions: position 0 is padding (no
/// interior window reads it), positions 1.. carry the cycle read around once and then the
/// first 2d letters again.
pub fn build_colouring(k: i64, d: usize) -> Vec<i64> {
    let cyc = lyndon_de_bruijn(k, 2 * d + 1);
    let mut out = vec![0];
    out.extend((0..cyc.len() + 2 * d).map(|t| cyc[t % cyc.len()]));
    out
}

/// Windows of the interior positions d < i, i + d < len(lst), by direct slicing.
pub fn interior_windows(lst: &[i64], d: usize) -> Vec<Vec<i64>> {
    (d + 1..lst.len().saturating_sub(d)).map(|i| lst[i - d..=i + d].to_vec()).collect()
}

/// Number of interior windows minus number of distinct ones (0 means all distinct).
pub fn repeated_windows(lst: &[i64], d: usize) -> usize {
    let ws = interior_windows(lst, d);
    ws.len() - ws.iter().collect::<BTreeSet<_>>().len()
}

pub fn colouring_ok(lst: &[i64], k: i64, d: usize) -> bool {
    lst.iter().all(|&c| 0 <= c && c < k) && repeated_windows(lst, d) == 0
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CapacityRow {
    pub length: i64,
    pub threshold: i64,
    pub length_is_threshold_minus_1: bool,
    pub windows: i64,
    pub ok: bool,
    pub cycle_windows_distinct: bool,
    pub one_past_refused: bool,
}

/// Rows keyed "k,d".
pub fn capacity_census() -> BTreeMap<String, CapacityRow> {
    let mut rows = BTreeMap::new();
    for k in 1..5i64 {
        for d in 0..3usize {
            let w = 2 * d + 1;
            let kw = k.pow(w as u32);
            if kw > 1100 {
                continue;
            }
            let lst = build_colouring(k, d);
            let cyc = lyndon_de_bruijn(k, w);
            let cyc_windows: BTreeSet<Vec<i64>> =
                (0..cyc.len()).map(|s| (0..w).map(|t| cyc[(s + t) % cyc.len()]).collect()).collect();
            let mut longer = lst.clone();
            longer.push(0);
            rows.insert(
                format!("{k},{d}"),
                CapacityRow {
                    length: lst.len() as i64,
                    threshold: kw + 2 * d as i64 + 2,
                    length_is_threshold_minus_1: lst.len() as i64 == kw + 2 * d as i64 + 1,
                    windows: interior_windows(&lst, d).len() as i64,
                    ok: colouring_ok(&lst, k, d),
                    cycle_windows_distinct: cyc.len() as i64 == kw && cyc_windows.len() as i64 == kw,
                    one_past_refused: !colouring_ok(&longer, k, d),
                },
            );
        }
    }
    rows
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ForcedRow {
    pub n: i64,
    pub colourings: i64,
    pub window_distinct: i64,
}

/// At n = k^(2d+1) + 2d + 2 positions no colouring has pairwise distinct interior windows
/// (exhaustive over the seven listed pairs). Rows keyed "k,d".
pub fn forced_collision_census() -> BTreeMap<String, ForcedRow> {
    let mut out = BTreeMap::new();
    for (k, d) in [(1usize, 0usize), (1, 1), (1, 2), (2, 0), (3, 0), (4, 0), (2, 1)] {
        let n = k.pow(2 * d as u32 + 1) + 2 * d + 2;
        let (mut total, mut free) = (0, 0);
        for lst in product(k, n) {
            total += 1;
            let lst: Vec<i64> = lst.into_iter().map(|c| c as i64).collect();
            if repeated_windows(&lst, d) == 0 {
                free += 1;
            }
        }
        out.insert(format!("{k},{d}"), ForcedRow { n: n as i64, colourings: total, window_distinct: free });
    }
    out
}

// ------------------------------------------------------------------ negative cases

/// Corrupt the (2, 1) colouring until exactly one window repeats; the checker must refuse
/// it. Returns (refused, number_of_repeats); (false, 0) when no such corruption exists or
/// the base colouring is itself invalid.
pub fn negative_repeated_window() -> (bool, usize) {
    let (k, d) = (2, 1);
    let base = build_colouring(k, d);
    if !colouring_ok(&base, k, d) {
        return (false, 0);
    }
    for pos in 1..base.len() {
        for c in 0..k {
            if c == base[pos] {
                continue;
            }
            let mut mutated = base.clone();
            mutated[pos] = c;
            if repeated_windows(&mutated, d) == 1 {
                return (!colouring_ok(&mutated, k, d), repeated_windows(&mutated, d));
            }
        }
    }
    (false, 0)
}

/// Named instance: the one-view observer holding {0} on the three-point carrier is not
/// absolute (it merges 1 and 2). The wrong criterion "some pair is separated" would accept
/// it. Returns (refused, wrong_criterion_accepts).
pub fn negative_absolute() -> (bool, bool) {
    let (n, e) = (3, [0b001u32]);
    let refused = !is_absolute(n, &e);
    let sigs = obs_signature(&e, n);
    let wrong_criterion_accepts = pairs_of(n).iter().any(|&(x, y)| sigs[x] != sigs[y]);
    (refused, wrong_criterion_accepts)
}

/// By hand: on two points the one-view observer holding {0} is absolute; the constructed
/// (2, 0) colouring is [0, 0, 1] with interior windows (0,), (1,).
pub fn control_two_points() -> Vec<(&'static str, bool)> {
    vec![
        ("absolute_two_points", is_absolute(2, &[0b01])),
        ("separates_two_points", separates_all(2, &[0b01])),
        ("colouring_2_0", build_colouring(2, 0) == [0, 0, 1]),
        ("windows_2_0", interior_windows(&[0, 0, 1], 0) == [vec![0], vec![1]]),
        ("colouring_2_1_valid", colouring_ok(&build_colouring(2, 1), 2, 1)),
    ]
}

// ------------------------------------------------------------------ the run

pub fn compute() -> (Counts, BTreeMap<String, CapacityRow>, BTreeMap<String, ForcedRow>) {
    let mut r = Counts::new();
    let mut add = |prefix: &str, tag: &str, c: Counts| {
        for (key, v) in c {
            r.insert(format!("{prefix}_{tag}_{key}"), v);
        }
    };
    for (tag, n, m) in [("D3_m1", 3, 1), ("D4_m1", 4, 1), ("D4_m2", 4, 2)] {
        add("resolution", tag, resolution_census(n, m));
    }
    for (tag, n, m) in [("D3_m1", 3, 1), ("D4_m2", 4, 2)] {
        add("absolute", tag, absolute_census(n, m));
    }
    for (tag, n, m) in [("D3_m1", 3, 1), ("D3_m2", 3, 2), ("D4_m2", 4, 2)] {
        add("sufficiency", tag, sufficiency_census(n, m));
    }
    for (tag, n, m) in [("D3_m2", 3, 2), ("D4_m2", 4, 2)] {
        add("partition", tag, partition_census(n, m));
    }
    for (tag, n, all) in [("D4_pool", 4, false), ("D3_pool", 3, false), ("D3_all27", 3, true)] {
        let pool = pool_for(n);
        let questions = if all { tables(n) } else { pool.clone() };
        add("knowledge", tag, knowledge_census(n, &pool, &questions));
    }
    let cap = capacity_census();
    let count = |f: &dyn Fn(&CapacityRow) -> bool| cap.values().filter(|row| f(row)).count() as i64;
    let mut set = |k: &str, v: i64| {
        r.insert(k.to_string(), v);
    };
    set("capacity_pairs", cap.len() as i64);
    set("capacity_ok", count(&|row| row.ok));
    set("capacity_cycles_ok", count(&|row| row.cycle_windows_distinct));
    set("capacity_length_ok", count(&|row| row.length_is_threshold_minus_1));
    set("capacity_windows_total", cap.values().map(|row| row.windows).sum());
    set("capacity_one_past_refused", count(&|row| row.one_past_refused));
    let forced = forced_collision_census();
    set("forced_pairs", forced.len() as i64);
    set("forced_colourings_total", forced.values().map(|row| row.colourings).sum());
    set("forced_window_distinct_total", forced.values().map(|row| row.window_distinct).sum());
    let (refused, reps) = negative_repeated_window();
    set("neg_repeated_window_refused", refused as i64);
    set("neg_repeated_window_repeats", reps as i64);
    let (abs_refused, wrong_accepts) = negative_absolute();
    set("neg_absolute_refused", abs_refused as i64);
    set("neg_wrong_criterion_disagrees", wrong_accepts as i64);
    set("control_all_pass", control_two_points().iter().all(|&(_, ok)| ok) as i64);
    (r, cap, forced)
}

/// The counts a pass must reproduce.
pub fn expected() -> Counts {
    counts_of(&[
        ("absolute_D3_m1_absolute", 0),
        ("absolute_D3_m1_cases", 8),
        ("absolute_D3_m1_violations", 0),
        ("absolute_D4_m2_absolute", 24),
        ("absolute_D4_m2_cases", 256),
        ("absolute_D4_m2_violations", 0),
        ("capacity_cycles_ok", 12),
        ("capacity_length_ok", 12),
        ("capacity_ok", 12),
        ("capacity_one_past_refused", 12),
        ("capacity_pairs", 12),
        ("capacity_windows_total", 1410),
        ("control_all_pass", 1),
        ("forced_colourings_total", 8454),
        ("forced_pairs", 7),
        ("forced_window_distinct_total", 0),
        ("knowledge_D3_all27_cases", 297),
        ("knowledge_D3_all27_comp_cases", 3321),
        ("knowledge_D3_all27_comp_violations", 0),
        ("knowledge_D3_all27_extension_cases", 3321),
        ("knowledge_D3_all27_extension_violations", 0),
        ("knowledge_D3_all27_families", 11),
        ("knowledge_D3_all27_info_mono_violations", 0),
        ("knowledge_D3_all27_info_over_carrier", 0),
        ("knowledge_D3_all27_known", 123),
        ("knowledge_D3_all27_member_unknown", 0),
        ("knowledge_D3_all27_mono_pairs", 243),
        ("knowledge_D3_all27_mono_violations", 0),
        ("knowledge_D3_all27_stationarity_violations", 0),
        ("knowledge_D3_all27_unknown", 174),
        ("knowledge_D3_all27_witness_violations", 0),
        ("knowledge_D3_pool_cases", 44),
        ("knowledge_D3_pool_comp_cases", 783),
        ("knowledge_D3_pool_comp_violations", 0),
        ("knowledge_D3_pool_extension_cases", 116),
        ("knowledge_D3_pool_extension_violations", 0),
        ("knowledge_D3_pool_families", 11),
        ("knowledge_D3_pool_info_mono_violations", 0),
        ("knowledge_D3_pool_info_over_carrier", 0),
        ("knowledge_D3_pool_known", 29),
        ("knowledge_D3_pool_member_unknown", 0),
        ("knowledge_D3_pool_mono_pairs", 66),
        ("knowledge_D3_pool_mono_violations", 0),
        ("knowledge_D3_pool_stationarity_violations", 0),
        ("knowledge_D3_pool_unknown", 15),
        ("knowledge_D3_pool_witness_violations", 0),
        ("knowledge_D4_pool_cases", 44),
        ("knowledge_D4_pool_comp_cases", 6144),
        ("knowledge_D4_pool_comp_violations", 0),
        ("knowledge_D4_pool_extension_cases", 96),
        ("knowledge_D4_pool_extension_violations", 0),
        ("knowledge_D4_pool_families", 11),
        ("knowledge_D4_pool_info_mono_violations", 0),
        ("knowledge_D4_pool_info_over_carrier", 0),
        ("knowledge_D4_pool_known", 24),
        ("knowledge_D4_pool_member_unknown", 0),
        ("knowledge_D4_pool_mono_pairs", 55),
        ("knowledge_D4_pool_mono_violations", 0),
        ("knowledge_D4_pool_stationarity_violations", 0),
        ("knowledge_D4_pool_unknown", 20),
        ("knowledge_D4_pool_witness_violations", 0),
        ("neg_absolute_refused", 1),
        ("neg_repeated_window_refused", 1),
        ("neg_repeated_window_repeats", 1),
        ("neg_wrong_criterion_disagrees", 1),
        ("partition_D3_m2_observer_differs", 0),
        ("partition_D3_m2_same_partition_pairs", 153),
        ("partition_D3_m2_sharp_pairs", 2196),
        ("partition_D3_m2_violations", 0),
        ("partition_D4_m2_observer_differs", 0),
        ("partition_D4_m2_same_partition_pairs", 5056),
        ("partition_D4_m2_sharp_pairs", 108928),
        ("partition_D4_m2_violations", 0),
        ("resolution_D3_m1_agree", 27),
        ("resolution_D3_m1_bit_observer_sharp", 21),
        ("resolution_D3_m1_disagree", 0),
        ("resolution_D3_m1_presentations", 27),
        ("resolution_D4_m1_agree", 256),
        ("resolution_D4_m1_bit_observer_sharp", 88),
        ("resolution_D4_m1_disagree", 0),
        ("resolution_D4_m1_presentations", 256),
        ("resolution_D4_m2_agree", 256),
        ("resolution_D4_m2_bit_observer_sharp", 256),
        ("resolution_D4_m2_disagree", 0),
        ("resolution_D4_m2_presentations", 256),
        ("sufficiency_D3_m1_cases", 216),
        ("sufficiency_D3_m1_consistent_not_sufficient", 84),
        ("sufficiency_D3_m1_sufficient_not_sharp", 18),
        ("sufficiency_D3_m1_violations", 0),
        ("sufficiency_D3_m2_cases", 1728),
        ("sufficiency_D3_m2_consistent_not_sufficient", 312),
        ("sufficiency_D3_m2_sufficient_not_sharp", 612),
        ("sufficiency_D3_m2_violations", 0),
        ("sufficiency_D4_m2_cases", 65536),
        ("sufficiency_D4_m2_consistent_not_sufficient", 11664),
        ("sufficiency_D4_m2_sufficient_not_sharp", 11664),
        ("sufficiency_D4_m2_violations", 0),
    ])
}

pub const COST_NAMES_SUFFIX: [&str; 4] = ["_cases", "_presentations", "_sharp_pairs", "_same_partition_pairs"];

/// Cases examined: observer-by-actor, family-by-question and similar case counters, the
/// interior windows checked and the colourings enumerated.
pub fn cost_of(counts: &Counts) -> i64 {
    counts
        .iter()
        .filter(|(name, _)| {
            COST_NAMES_SUFFIX.iter().any(|s| name.ends_with(s))
                || *name == "capacity_windows_total"
                || *name == "forced_colourings_total"
        })
        .map(|(_, v)| *v)
        .sum()
}

/// The result of one run.
pub struct RunResult {
    pub ok: bool,
    /// Entries `{"count", "computed", "expected"}`.
    pub mismatches: Vec<J>,
    pub cost: i64,
    pub counts: Counts,
    pub refusals: Vec<(&'static str, bool)>,
    pub capacity: BTreeMap<String, CapacityRow>,
    pub forced: BTreeMap<String, ForcedRow>,
}

impl RunResult {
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
        let ints = |it: Vec<(String, i64)>| J::Obj(it.into_iter().map(|(k, v)| (k, J::i(v))).collect());
        J::obj([
            ("ok", J::Bool(self.ok)),
            ("mismatches", J::Arr(self.mismatches.clone())),
            ("label", J::s(LABEL)),
            ("bound", J::s(BOUND)),
            ("cost", J::i(self.cost)),
            ("counts", ints(self.counts.iter().map(|(k, v)| (k.clone(), *v)).collect())),
            ("refusals", J::obj(self.refusals.iter().map(|&(k, v)| (k, J::Bool(v))))),
            ("capacity_lengths", ints(self.capacity.iter().map(|(k, row)| (k.clone(), row.length)).collect())),
            ("capacity_thresholds", ints(self.capacity.iter().map(|(k, row)| (k.clone(), row.threshold)).collect())),
            (
                "forced_collision",
                J::Obj(
                    self.forced
                        .iter()
                        .map(|(k, row)| {
                            let item = J::obj([
                                ("n", J::i(row.n)),
                                ("colourings", J::i(row.colourings)),
                                ("window_distinct", J::i(row.window_distinct)),
                            ]);
                            (k.clone(), item)
                        })
                        .collect(),
                ),
            ),
        ])
    }
}

pub fn run_checks(expected: &Counts) -> RunResult {
    let (counts, capacity, forced) = compute();
    let opt = |v: Option<&i64>| v.map_or(J::Null, |x| J::i(*x));
    let names: BTreeSet<&String> = expected.keys().chain(counts.keys()).collect();
    let mut mismatches: Vec<J> = names
        .into_iter()
        .filter(|name| counts.get(*name) != expected.get(*name))
        .map(|name| {
            J::obj([("count", J::s(name.clone())), ("computed", opt(counts.get(name))), ("expected", opt(expected.get(name)))])
        })
        .collect();
    // explicit refusals: the check fails if a negative case is not refused
    let is_one = |k: &str| counts.get(k) == Some(&1);
    let refusals = vec![
        ("repeated_window_refused", is_one("neg_repeated_window_refused")),
        ("non_absolute_refused", is_one("neg_absolute_refused")),
        ("wrong_criterion_disagrees", is_one("neg_wrong_criterion_disagrees")),
        ("control_passes", is_one("control_all_pass")),
    ];
    for &(name, ok) in &refusals {
        if !ok {
            mismatches.push(J::obj([
                ("count", J::s(format!("refusal:{name}"))),
                ("computed", J::Bool(false)),
                ("expected", J::Bool(true)),
            ]));
        }
    }
    RunResult { ok: mismatches.is_empty(), mismatches, cost: cost_of(&counts), counts, refusals, capacity, forced }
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
