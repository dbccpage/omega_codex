//! Finite computation: orbit counts of two-relation states up to renaming the
//! terms, the comparison with the product of one-relation counts, the two-term
//! round closed form and the shortest-sequence count of one-term states.
//! (Port of `scripts/check_two_relation_counts.py`.)
//!
//! What is computed. A state on n terms is a PAIR of n x n tables of
//! non-negative integer multiplicities (relation r and relation s). Its total is
//! the sum of all entries of both tables, its size (round) is n + total. A
//! permutation of the terms acts on both tables at once,
//! new(p x, p y) = e(x, y) ([`permute_table`]). Results are counted up to
//! renaming
//!   (i)  by canonical representatives: [`joint_min`] returns the least tuple of
//!        tables over all n! permutations and the first permutation reaching it;
//!   (ii) by Burnside: the average over the n! permutations of the number of
//!        fixed states of each total.
//! Both are compared at every (n, total) in the bound. Further: the
//! one-relation counts, their per-total convolution (the product count of two
//! independent relations) against the two-relation count; the closed form
//! [r=0] + [r>=1] r + [r>=2] (C(r+5,7) + [r even] C(r/2+2,3)) / 2 against the
//! brute-force number of results of round r with at most two terms; and the
//! number of shortest change sequences from the empty state to a one-term state
//! with p atoms of r and q atoms of s (layered path count over the four changes:
//! add a term, add an atom between present terms, remove an atom, identify two
//! terms with the sum reading) against C(p+q, p).
//!
//! Source of the statements: H3V7N5QF at revision
//! e38945d146faaa2c60dcae96cb6b6c6c5123bf38 (code/ninth/orbits.py,
//! evidence/ninth/counts.csv, evidence/ninth/summary.json), read as statements
//! of what is counted and which numbers are reported; nothing here reads those
//! files and the legacy code is not run.
//!
//! Bound: terms n <= 3 and total <= 6 for the orbit counts; rounds r <= 8 for
//! the closed form (one-term totals <= 7, two-term totals <= 6); one-term
//! shortest sequences for p + q <= 3.
//!
//! Cost measure: permutations examined, n! per state in `joint_min`, summed
//! over every state examined in the canonical-representative counts. This is
//! NOT a bound on work (the Burnside series and the path counts are not
//! counted).
//!
//! A pass shows: at the stated bound the two counting methods agree on every
//! (n, total), the numbers equal the legacy numbers in [`expected`], the
//! two-relation count differs from the product exactly where `expected` says,
//! the closed form equals the brute-force round count for r <= 8, and the
//! sequence counts equal the binomials for p + q <= 3.
//! A pass does not show: any statement beyond total 6 (or n > 3, rounds > 8,
//! p + q > 3); that the closed form holds for every r; that the counts are the
//! minimum of anything; any statement about the legacy code.
//!
//! Lean counterpart: fm/lean/WitnessedDifference/TwoRelationChangeCost.lean
//! (DER-99) with the carrier of PairExcessCost.lean (DER-88). Those modules
//! state costs of change sequences, not counts of orbits; no theorem of the
//! modules states a count that this census instantiates. Lean compares states
//! as lists at a fixed writing; here states are multisets up to renaming.
//!
//! Arithmetic is unsigned integers with checked overflow. No floats, no random.

use crate::jobj;
use crate::pyjson::J;
use std::collections::{BTreeMap, BTreeSet};

pub const LABEL: &str = "FINITE_COMPUTATION";
pub const BOUND: &str = "terms n<=3, total<=6 (orbit counts); rounds r<=8 (closed form, n<=2); one-term shortest sequences p+q<=3";
pub const MAX_T: usize = 6;
pub const MAX_N: usize = 3;
pub const MAX_ROUND: usize = 8;
pub const MAX_PQ: usize = 3;

/// One n x n table, row-major.
pub type Table = Vec<u32>;
/// A state: one table per relation.
pub type Tables = Vec<Table>;

/// The legacy numbers the computation is compared with.
pub fn expected() -> J {
    jobj! {
        // two-relation results by total 0..6
        "two_n1" => vec![1, 2, 3, 4, 5, 6, 7],
        "two_n2" => vec![1, 4, 20, 60, 170, 396, 868],
        "two_n3" => vec![1, 4, 34, 202, 1030, 4444, 16969],
        // one relation, by total 0..6
        "one_n1" => vec![1, 1, 1, 1, 1, 1, 1],
        "one_n2" => vec![1, 2, 6, 10, 19, 28, 44],
        "one_n3" => vec![1, 2, 10, 31, 90, 222, 520],
        // product (convolution) of the one-relation counts, by total 0..6
        "product_n1" => vec![1, 2, 3, 4, 5, 6, 7],
        "product_n2" => vec![1, 4, 16, 44, 114, 252, 528],
        "product_n3" => vec![1, 4, 24, 102, 404, 1424, 4689],
        // results of round 0..8 with at most two terms
        "rounds_le2_terms" => vec![1, 1, 3, 7, 24, 65, 176, 403, 876],
        // shortest sequences to the one-term state (p, q), p+q<=3
        "one_term_sequences" => jobj! {
            "0,0" => 1, "1,0" => 1, "0,1" => 1, "2,0" => 1, "1,1" => 2,
            "0,2" => 1, "3,0" => 1, "2,1" => 3, "1,2" => 3, "0,3" => 1,
        },
        "two_exceeds_product_first_total" => jobj! { "2" => 2, "3" => 2 },
        "disagreements_canonical_vs_burnside" => 0,
        "disagreements_closed_form" => 0,
        "disagreements_two_term_count_formula" => 0,
        "control_two_witnesses_accepted" => true,
        "neg_wrong_witness_refused" => true,
        "neg_wrong_representative_refused" => true,
        "neg_nonminimal_representative_refused" => true,
        "neg_wrong_closed_form_disagrees" => true,
        "neg_product_is_not_count" => true,
    }
}

// ---------------------------------------------------------------- small exact helpers

/// Binomial coefficient, exact; panics on u64 overflow.
pub fn comb(n: u64, k: u64) -> u64 {
    if k > n {
        return 0;
    }
    let k = k.min(n - k);
    let mut out: u64 = 1;
    for i in 0..k {
        // out * (n - i) is divisible by (i + 1): out is C(n, i) here.
        out = out.checked_mul(n - i).expect("binomial overflow") / (i + 1);
    }
    out
}

fn factorial(n: usize) -> u64 {
    (1..=n as u64).product()
}

/// All permutations of 0..n in lexicographic order.
pub fn permutations(n: usize) -> Vec<Vec<usize>> {
    fn rec(n: usize, cur: &mut Vec<usize>, used: &mut Vec<bool>, out: &mut Vec<Vec<usize>>) {
        if cur.len() == n {
            out.push(cur.clone());
            return;
        }
        for v in 0..n {
            if !used[v] {
                used[v] = true;
                cur.push(v);
                rec(n, cur, used, out);
                cur.pop();
                used[v] = false;
            }
        }
    }
    let mut out = Vec::new();
    rec(n, &mut Vec::new(), &mut vec![false; n], &mut out);
    out
}

/// Rewrite an n x n table (row-major) by the permutation p: new(p x, p y) = e(x, y).
pub fn permute_table(e: &[u32], n: usize, p: &[usize]) -> Table {
    let mut out = vec![0; n * n];
    for x in 0..n {
        for y in 0..n {
            out[p[x] * n + p[y]] = e[x * n + y];
        }
    }
    out
}

fn permute_all(tables: &[Table], n: usize, p: &[usize]) -> Tables {
    tables.iter().map(|t| permute_table(t, n, p)).collect()
}

// ---------------------------------------------------------------- states and orbits

/// All tuples of `parts` non-negative integers with the given sum (`parts >= 1`).
pub fn compositions(total: u32, parts: usize) -> Vec<Vec<u32>> {
    fn rec(total: u32, parts: usize, cur: &mut Vec<u32>, out: &mut Vec<Vec<u32>>) {
        if parts == 1 {
            cur.push(total);
            out.push(cur.clone());
            cur.pop();
            return;
        }
        for head in 0..=total {
            cur.push(head);
            rec(total - head, parts - 1, cur, out);
            cur.pop();
        }
    }
    assert!(parts >= 1, "compositions needs at least one part");
    let mut out = Vec::new();
    rec(total, parts, &mut Vec::new(), &mut out);
    out
}

/// All states: `relations` tables of n*n entries, entries summing to `total`.
pub fn states(n: usize, total: u32, relations: usize) -> Vec<Tables> {
    let cells = n * n;
    if cells == 0 || relations == 0 {
        // No cells: one empty state at total 0, none otherwise.
        return if total == 0 { vec![vec![Vec::new(); relations]] } else { Vec::new() };
    }
    compositions(total, relations * cells)
        .into_iter()
        .map(|flat| (0..relations).map(|i| flat[i * cells..(i + 1) * cells].to_vec()).collect())
        .collect()
}

/// Least tuple of tables over all n! permutations (applied to every table at
/// once) and the first permutation reaching it.
pub fn joint_min(tables: &[Table], n: usize) -> (Tables, Vec<usize>) {
    let mut best: Option<(Tables, Vec<usize>)> = None;
    for p in permutations(n) {
        let cand = permute_all(tables, n, &p);
        if best.as_ref().is_none_or(|(b, _)| cand < *b) {
            best = Some((cand, p));
        }
    }
    best.expect("there is at least one permutation")
}

/// Accept any witness that reproduces the representative, provided the
/// representative is the least image. Refuse otherwise (also a witness that is
/// not a permutation of 0..n).
pub fn replay_joint(tables: &[Table], n: usize, representative: &[Table], witness: &[usize]) -> bool {
    let mut sorted = witness.to_vec();
    sorted.sort_unstable();
    if sorted != (0..n).collect::<Vec<_>>() {
        return false;
    }
    if permute_all(tables, n, witness) != representative {
        return false;
    }
    permutations(n).iter().all(|p| permute_all(tables, n, p).as_slice() >= representative)
}

/// Orbit counts by total via `joint_min`; also the permutations examined and
/// the number of states whose own tuple is its representative (an independent
/// tally).
pub fn canonical_counts(n: usize, max_total: usize, relations: usize) -> (Vec<u64>, u64, Vec<u64>) {
    let (mut counts, mut cost, mut fixed_reps) = (Vec::new(), 0u64, Vec::new());
    for t in 0..=max_total {
        let mut reps = BTreeSet::new();
        let mut selfmin = 0u64;
        for st in states(n, t as u32, relations) {
            let (rep, _wit) = joint_min(&st, n);
            cost += factorial(n);
            if rep == st {
                selfmin += 1;
            }
            reps.insert(rep);
        }
        counts.push(reps.len() as u64);
        fixed_reps.push(selfmin);
    }
    (counts, cost, fixed_reps)
}

pub fn cycle_lengths(perm: &[usize]) -> Vec<usize> {
    let mut seen = vec![false; perm.len()];
    let mut out = Vec::new();
    for i in 0..perm.len() {
        if !seen[i] {
            let (mut length, mut j) = (0, i);
            while !seen[j] {
                seen[j] = true;
                j = perm[j];
                length += 1;
            }
            out.push(length);
        }
    }
    out
}

/// Average over permutations of the number of fixed states, by total
/// (coefficients of a product of 1/(1 - x^L) over the cycles on the cells).
pub fn burnside_counts(n: usize, max_total: usize, relations: usize) -> Result<Vec<u64>, String> {
    let mut acc = vec![0u64; max_total + 1];
    let perms = permutations(n);
    for p in &perms {
        let on_cells: Vec<usize> = (0..n).flat_map(|x| (0..n).map(move |y| (x, y))).map(|(x, y)| p[x] * n + p[y]).collect();
        let once = cycle_lengths(&on_cells);
        let mut series = vec![0u64; max_total + 1];
        series[0] = 1;
        for _ in 0..relations {
            for &length in &once {
                let mut new = vec![0u64; max_total + 1];
                for (i, &a) in series.iter().enumerate() {
                    if a != 0 {
                        let mut k = 0;
                        while i + k <= max_total {
                            new[i + k] = new[i + k].checked_add(a).ok_or("Burnside series overflow")?;
                            k += length;
                        }
                    }
                }
                series = new;
            }
        }
        for (a, b) in acc.iter_mut().zip(&series) {
            *a = a.checked_add(*b).ok_or("Burnside sum overflow")?;
        }
    }
    let nfact = perms.len() as u64;
    if acc.iter().any(|a| a % nfact != 0) {
        return Err("Burnside sum not divisible by n!".into());
    }
    Ok(acc.into_iter().map(|a| a / nfact).collect())
}

pub fn convolve(a: &[u64], b: &[u64]) -> Vec<u64> {
    (0..a.len()).map(|t| (0..=t).map(|i| a[i] * b[t - i]).sum()).collect()
}

// ---------------------------------------------------------------- closed forms

pub fn two_term_count(t: u64) -> u64 {
    let fixed = if t % 2 == 0 { comb(t / 2 + 3, 3) } else { 0 };
    (comb(t + 7, 7) + fixed) / 2
}

pub fn round_closed_form(r: u64) -> u64 {
    let mut out = u64::from(r == 0);
    if r >= 1 {
        out += r;
    }
    if r >= 2 {
        let even = if r % 2 == 0 { comb(r / 2 + 2, 3) } else { 0 };
        out += (comb(r + 5, 7) + even) / 2;
    }
    out
}

/// Negative case: drops the swap-fixed term.
pub fn round_closed_form_wrong(r: u64) -> u64 {
    let mut out = u64::from(r == 0);
    if r >= 1 {
        out += r;
    }
    if r >= 2 {
        out += comb(r + 5, 7) / 2;
    }
    out
}

// ---------------------------------------------------------------- shortest sequences

/// (relation, x, y)
type Atom = (u8, u8, u8);
/// (number of terms, sorted multiset of atoms)
type SeqState = (u8, Vec<Atom>);

fn neighbours(st: &SeqState) -> Vec<SeqState> {
    let (n, atoms) = st;
    let n = *n;
    let mut out = vec![(n + 1, atoms.clone())];
    for q in 0..2u8 {
        for x in 0..n {
            for y in 0..n {
                let mut next = atoms.clone();
                next.push((q, x, y));
                next.sort_unstable();
                out.push((n, next));
            }
        }
    }
    for a in atoms.iter().collect::<BTreeSet<_>>() {
        let mut next = atoms.clone();
        let pos = next.iter().position(|b| b == a).expect("atom present");
        next.remove(pos);
        out.push((n, next));
    }
    for x in 0..n {
        for y in (x + 1)..n {
            let mv = |v: u8| -> u8 {
                let v = if v == y { x } else { v };
                if v > y {
                    v - 1
                } else {
                    v
                }
            };
            let mut next: Vec<Atom> = atoms.iter().map(|&(q, a, b)| (q, mv(a), mv(b))).collect();
            next.sort_unstable();
            out.push((n - 1, next));
        }
    }
    out
}

/// Number of sequences of the shortest length from the empty state (0 terms, no
/// atoms) to the one-term state with p atoms of r and q atoms of s. Errors when
/// a shorter sequence reaches it (so the length 1 + p + q is checked to be the
/// shortest).
pub fn shortest_sequence_count(p: usize, q: usize) -> Result<u64, String> {
    let mut atoms: Vec<Atom> = vec![(0, 0, 0); p];
    atoms.extend(vec![(1, 0, 0); q]);
    let target: SeqState = (1, atoms);
    let length = 1 + p + q;
    let mut layer: BTreeMap<SeqState, u64> = BTreeMap::new();
    layer.insert((0, Vec::new()), 1);
    for k in 0..=length {
        if k < length && layer.contains_key(&target) {
            return Err("a shorter sequence exists".into());
        }
        if k == length {
            return Ok(layer.get(&target).copied().unwrap_or(0));
        }
        let mut next: BTreeMap<SeqState, u64> = BTreeMap::new();
        for (st, w) in &layer {
            for nb in neighbours(st) {
                let slot = next.entry(nb).or_insert(0);
                *slot = slot.checked_add(*w).ok_or("path count overflow")?;
            }
        }
        layer = next;
    }
    Ok(0)
}

// ---------------------------------------------------------------- controls

/// n=2 pair fixed by the swap of the terms: r = identity pattern, s = off-diagonal.
pub fn symmetric_pair() -> Tables {
    vec![vec![1, 0, 0, 1], vec![0, 1, 1, 0]]
}

pub fn controls() -> J {
    let tabs = symmetric_pair();
    let (rep, _) = joint_min(&tabs, 2);
    let both = replay_joint(&tabs, 2, &rep, &[0, 1]) && replay_joint(&tabs, 2, &rep, &[1, 0]) && rep == tabs;
    let asym: Tables = vec![vec![1, 0, 0, 0], vec![0, 0, 0, 0]];
    let (arep, awit) = joint_min(&asym, 2);
    // hand answer: swapping the terms moves the single atom to the other loop
    let hand_ok = arep == vec![vec![0, 0, 0, 1], vec![0, 0, 0, 0]] && awit == [1, 0];
    let wrong_wit = !replay_joint(&asym, 2, &arep, &[0, 1]);
    let wrong_rep = !replay_joint(&asym, 2, &[vec![0, 0, 1, 1], vec![0, 0, 0, 0]], &[1, 0]);
    let nonmin = !replay_joint(&asym, 2, &asym, &[0, 1]);
    jobj! {
        "control_two_witnesses_accepted" => both && hand_ok && replay_joint(&asym, 2, &arep, &awit),
        "neg_wrong_witness_refused" => wrong_wit,
        "neg_wrong_representative_refused" => wrong_rep,
        "neg_nonminimal_representative_refused" => nonmin,
    }
}

// ---------------------------------------------------------------- comparison and repr

/// Equality as Python compares the report values: objects are compared as maps
/// (key order does not matter), arrays elementwise.
pub fn py_eq(a: &J, b: &J) -> bool {
    match (a, b) {
        (J::Obj(x), J::Obj(y)) => x.len() == y.len() && x.iter().all(|(k, v)| b.get(k).is_some_and(|w| py_eq(v, w))),
        (J::Arr(x), J::Arr(y)) => x.len() == y.len() && x.iter().zip(y).all(|(v, w)| py_eq(v, w)),
        _ => a == b,
    }
}

/// Python `repr` of a report value (used only in mismatch messages).
pub fn py_repr(v: &J) -> String {
    match v {
        J::Null => "None".into(),
        J::Bool(b) => if *b { "True" } else { "False" }.into(),
        J::Int(i) => i.to_string(),
        J::Num(s) => s.clone(),
        J::Str(s) => format!("'{s}'"),
        J::Arr(items) => format!("[{}]", items.iter().map(py_repr).collect::<Vec<_>>().join(", ")),
        J::Obj(items) => {
            format!("{{{}}}", items.iter().map(|(k, v)| format!("'{k}': {}", py_repr(v))).collect::<Vec<_>>().join(", "))
        }
    }
}

fn ints(v: &J) -> Vec<u64> {
    v.as_arr().expect("count list").iter().map(|x| x.as_i128().expect("count") as u64).collect()
}

// ---------------------------------------------------------------- driver

/// Runs every computation and compares with `expected` (an object; each key is
/// compared with the computed value of the same name). `Err` only for the two
/// internal consistency failures (Burnside divisibility, a shorter sequence).
pub fn run_checks(expected: &J) -> Result<J, String> {
    let mut res = J::Obj(Vec::new());
    let mut cost = 0u64;
    let mut disagree = 0u64;
    for n in 1..=MAX_N {
        for (rel, name) in [(2usize, "two"), (1, "one")] {
            let (counts, c, selfmin) = canonical_counts(n, MAX_T, rel);
            cost += c;
            let burn = burnside_counts(n, MAX_T, rel)?;
            disagree += counts.iter().zip(&burn).filter(|(a, b)| a != b).count() as u64;
            disagree += counts.iter().zip(&selfmin).filter(|(a, b)| a != b).count() as u64;
            res.set(&format!("{name}_n{n}"), J::from(counts));
        }
    }
    for n in 1..=MAX_N {
        let one = ints(&res[format!("one_n{n}").as_str()]);
        res.set(&format!("product_n{n}"), J::from(convolve(&one, &one)));
    }
    let mut first = J::Obj(Vec::new());
    for n in [2usize, 3] {
        let two = ints(&res[format!("two_n{n}").as_str()]);
        let product = ints(&res[format!("product_n{n}").as_str()]);
        let diffs: Vec<usize> = (0..=MAX_T).filter(|&t| two[t] != product[t]).collect();
        first.set(&n.to_string(), J::from(diffs.first().copied()));
        if (0..=MAX_T).any(|t| two[t] < product[t]) {
            disagree += 1;
        }
    }
    res.set("two_exceeds_product_first_total", first);
    res.set("disagreements_canonical_vs_burnside", J::from(disagree));

    // rounds with at most two terms: n=1 totals up to 7 (own run), n=2 totals up to 6
    let (one_term, c1, _) = canonical_counts(1, MAX_ROUND - 1, 2);
    cost += c1;
    let two_term = ints(&res["two_n2"]);
    let product_n2 = ints(&res["product_n2"]);
    let mut brute_rounds = Vec::new();
    for r in 0..=MAX_ROUND {
        let mut v = u64::from(r == 0);
        if r >= 1 {
            v += one_term[r - 1];
        }
        if r >= 2 {
            v += two_term[r - 2];
        }
        brute_rounds.push(v);
    }
    res.set("rounds_le2_terms", J::from(brute_rounds.clone()));
    res.set(
        "disagreements_closed_form",
        J::from((0..=MAX_ROUND).filter(|&r| round_closed_form(r as u64) != brute_rounds[r]).count()),
    );
    res.set(
        "disagreements_two_term_count_formula",
        J::from((0..=MAX_T).filter(|&t| two_term_count(t as u64) != two_term[t]).count()),
    );
    let wrong_at_2 = round_closed_form_wrong(2) != brute_rounds[2];
    res.set("neg_wrong_closed_form_disagrees", J::from(wrong_at_2));
    res.set(
        "neg_product_is_not_count",
        J::from(two_term[2] != product_n2[2] && (two_term[2], product_n2[2]) == (20, 16)),
    );

    let mut seqs = J::Obj(Vec::new());
    let mut binomial_disagreements = 0u64;
    for p in 0..=MAX_PQ {
        for q in 0..=(MAX_PQ - p) {
            let v = shortest_sequence_count(p, q)?;
            if v != comb((p + q) as u64, p as u64) {
                binomial_disagreements += 1;
            }
            seqs.set(&format!("{p},{q}"), J::from(v));
        }
    }
    res.set("one_term_sequences", seqs);
    res.set("one_term_sequences_binomial_disagreements", J::from(binomial_disagreements));
    for (k, v) in controls().as_obj().expect("controls object") {
        res.set(k, v.clone());
    }

    let mut mismatches: Vec<String> = Vec::new();
    for (key, want) in expected.as_obj().ok_or("expected must be an object")? {
        let got = res.get(key).unwrap_or(&J::Null);
        if !py_eq(got, want) {
            mismatches.push(format!("{key}: got {}, expected {}", py_repr(got), py_repr(want)));
        }
    }
    if binomial_disagreements != 0 {
        mismatches.push("one_term_sequences_binomial_disagreements: nonzero".into());
    }
    let mut out = res;
    out.set("ok", J::from(mismatches.is_empty()));
    out.set("mismatches", J::from(mismatches));
    out.set("label", J::from(LABEL));
    out.set("bound", J::from(BOUND));
    out.set("cost", J::from(cost));
    out.set("cost_measure", J::from("permutations examined (n! per state), not a bound on work"));
    Ok(out)
}

/// The text the binary prints and its exit code.
pub fn main_output() -> Result<(i32, String), String> {
    let result = run_checks(&expected())?;
    let ok = result["ok"] == J::Bool(true);
    let text = format!(
        "{}\n{LABEL} at bound: {BOUND}\n{}\n",
        result.dumps(None, true),
        if ok { "PASS" } else { "FAIL" }
    );
    Ok((if ok { 0 } else { 1 }, text))
}
