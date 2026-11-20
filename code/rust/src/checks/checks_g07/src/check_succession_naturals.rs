//! Finite computation: step tables on small carriers, the three clauses of DER-500, the
//! countermodels, the composition relation and the count of occurrences. Port of
//! `scripts/check_succession_naturals.py`, ported from scripts/check_succession_naturals.py at
//! c4247148381623c7006717dd558b4b81ae74f9e1.
//!
//! DAG id: DER-500. Lean: lean4/WitnessedDifference/SuccessionNaturals.lean. This is a finite
//! check, not a proof: nothing here reads the Lean file or its receipt; the definitions are
//! restated on finite data and enumerated. The Lean statements whose finite shadows are
//! enumerated: `iter_unique`, `iter_injective`, `iter_surjective`, `iter_bijective`,
//! `minimal_of_iter_surjective`, `iter_bijective_iff`, `corr_bijective`,
//! `coherent_of_minimal`, `coherent_of_inj_fresh`, `plus_origin_right`,
//! `plus_origin_left_eq`, `plus_step_right`, `plus_total`, `plus_functional`, `plus_comm`,
//! `plus_assoc_exists`, `plus_assoc`, `plus_cancel_right`, `plus_cancel_left`,
//! `plus_conical`, `plus_unique_law`, `plus_iter_iff`, `nat_plus_iff`, the countermodel
//! lemmas of `boolRho`, `cycle`, `twoChain`, `loopSwap`, and `history_injective`,
//! `history_fresh`, `unitHistory_isSuccession`, `length_step`, `forget_eq_iter`,
//! `count_append`, `count_unique`.
//!
//! What is computed (integers and tuples only).
//! A table is a carrier 0..k-1, an origin and a step. The step may be undefined at some
//! elements: a table with an undefined step is a finite window of a structure whose step runs
//! on. A table with the step defined everywhere is called total.
//!     (I) the step is injective where it is defined;
//!     (O) the origin is not a step value;
//!     (M) every subset that holds the origin and is closed under the step is the whole
//!         carrier (all 2^k subsets are tried; compared with the set reached from the origin).
//!     iter n     = n steps from the origin, defined while the steps are defined;
//!     Plus a b c = for some n, iter n = b and n steps from a give c;
//!     Coherent   = step counts that reach the same element from the origin act the same way
//!                  on every element (undefined counted as a value).
//!  1. Recovery on windows. For every table with k = 1..4 (2712 tables, 1114 of them total):
//!     the iterate map is defined on a first segment of the step counts, injective there and
//!     onto the carrier, exactly when (I), (O) and (M) hold. Counted: such tables per k (k!
//!     expected); total tables with all three (0 expected).
//!  2. Uniqueness of the iterate map. Total tables, k = 1..3: among all maps from 0..3 to the
//!     carrier, exactly one sends 0 to the origin and commutes with the step.
//!  3. Correspondence. For every two tables of one size with (I), (O), (M): the relation
//!     "reached by the same step count" is total and single-valued both ways, relates the
//!     origins and respects the step where it is defined.
//!  4. Composition relation, with the clause each law uses (see [`laws`]). Total tables,
//!     k = 1..3: every operation f with f(a, origin) = a and f(a, step b) = step f(a, b)
//!     agrees with Plus.
//!  5. Countermodels: boolRho, cycle n for n = 0..5, the twoChain window (two chains of four),
//!     loopSwap.
//!  6. Window of the naturals, 0..5: Plus a b c exactly when a + b = c.
//!  7. Occurrences. Histories over two kinds of occurrence, length at most 4. Uniqueness of
//!     the count: among all 5^7 maps from the histories of length at most 2 to 0..4, exactly
//!     one is additive over every append inside the window and sends each single occurrence
//!     to 1, and it is the length.
//!  8. One minimum. Task: a total table with (O) and (M) and without (I). Comparison class:
//!     total tables on carriers of 1..4 elements. Cost measure: number of elements. Reported
//!     per size; the least size with such a table is checked to be 2.
//!
//! Negative cases, each must be refused: "a total table on 1..4 elements has (I), (O), (M)";
//! "boolRho has (I)"; "a cycle has (O)"; "the twoChain window has (M)"; "Plus is
//! single-valued on loopSwap"; "Plus is total on every total table"; "right cancellation
//! holds on every total table with (O) and (M)"; "only the origin has an inverse on every
//! total table with (I) and (M)"; "a map other than the length is additive and sends single
//! occurrences to 1".
//!
//! Enumeration bounds: carriers k = 1..4 (laws forced by the step and iterate uniqueness on
//! k = 1..3, window 0..3); naturals window 0..5; twoChain window 4; cycles n = 0..5;
//! histories of length at most 4 over two kinds; count maps on length at most 2 into 0..4.
//!
//! Not covered here: any carrier that is not finite (so the host Nat is seen only through its
//! windows); FinitePath and the duration of TFQ-0550; the universe-polymorphic statements. A
//! pass shows only the counts printed, at these bounds.

use crate::pyjson::{obj, Style, J};
use std::collections::{BTreeMap, BTreeSet, HashMap};

pub const SIZES: [usize; 4] = [1, 2, 3, 4];
pub const LAW_SIZES: [usize; 3] = [1, 2, 3];
pub const UNIQUE_WINDOW: usize = 4;
pub const NAT_WINDOW: usize = 6;
pub const CHAIN_WINDOW: usize = 4;
pub const CYCLES: [usize; 6] = [0, 1, 2, 3, 4, 5];
pub const ALPHABET: [u8; 2] = [b'a', b'b'];
pub const HISTORY_LENGTH: usize = 4;
pub const COUNT_LENGTH: usize = 2;
pub const COUNT_VALUES: u32 = 5;

pub type Triple = (usize, usize, usize);
pub type History = Vec<u8>;

pub fn lcm_upto(k: usize) -> usize {
    let mut out = 1usize;
    for d in 2..=k {
        let (mut a, mut b) = (out, d);
        while b != 0 {
            (a, b) = (b, a % b);
        }
        out = out * d / a;
    }
    out
}

/// A carrier 0..k-1, an origin and a step; `step[a]` is `None` where undefined.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Table {
    pub k: usize,
    pub origin: usize,
    pub step: Vec<Option<usize>>,
    pub total: bool,
    /// Every power of the step as a partial map equals one with exponent below this bound:
    /// tails have length at most k and every cycle length divides lcm(1..k).
    pub bound: usize,
    pub powers: Vec<Vec<Option<usize>>>,
}

impl Table {
    pub fn new(k: usize, origin: usize, step: Vec<Option<usize>>) -> Table {
        let total = step.iter().all(Option::is_some);
        let bound = k + lcm_upto(k);
        let mut powers: Vec<Vec<Option<usize>>> = vec![(0..k).map(Some).collect()];
        for _ in 0..bound - 1 {
            let next = powers.last().unwrap().iter().map(|x| x.and_then(|x| step[x])).collect();
            powers.push(next);
        }
        Table { k, origin, step, total, bound, powers }
    }

    pub fn iterate(&self, n: usize) -> Option<usize> {
        let n = if n >= self.bound {
            let period = self.bound - self.k;
            self.k + (n - self.k) % period
        } else {
            n
        };
        self.powers[n][self.origin]
    }
}

pub fn is_injective(t: &Table) -> bool {
    let values: Vec<usize> = t.step.iter().flatten().copied().collect();
    values.len() == values.iter().collect::<BTreeSet<_>>().len()
}

pub fn is_fresh(t: &Table) -> bool {
    !t.step.contains(&Some(t.origin))
}

/// All 2^k subsets: holds the origin, closed under the step, then the whole carrier.
pub fn is_minimal(t: &Table) -> bool {
    let full = (1usize << t.k) - 1;
    for mask in 0..=full {
        if (mask >> t.origin) & 1 == 0 {
            continue;
        }
        let closed = (0..t.k)
            .filter(|a| (mask >> a) & 1 == 1)
            .all(|a| t.step[a].map_or(true, |s| (mask >> s) & 1 == 1));
        if closed && mask != full {
            return false;
        }
    }
    true
}

pub fn reached(t: &Table) -> BTreeSet<usize> {
    let mut seen = BTreeSet::from([t.origin]);
    let mut x = t.step[t.origin];
    while let Some(y) = x {
        if !seen.insert(y) {
            break;
        }
        x = t.step[y];
    }
    seen
}

/// The iterates in order until the step is undefined; the flag says whether it ran into an
/// element already met (then the iterate map is defined for every step count).
pub fn orbit(t: &Table) -> (Vec<usize>, bool) {
    let mut out = vec![t.origin];
    loop {
        match t.step[*out.last().unwrap()] {
            None => return (out, false),
            Some(n) if out.contains(&n) => return (out, true),
            Some(n) => out.push(n),
        }
    }
}

pub fn iter_injective(t: &Table) -> bool {
    !orbit(t).1
}

pub fn iter_onto(t: &Table) -> bool {
    orbit(t).0.iter().collect::<BTreeSet<_>>().len() == t.k
}

pub fn iter_bijective(t: &Table) -> bool {
    iter_injective(t) && iter_onto(t)
}

pub fn is_coherent(t: &Table) -> bool {
    for m in 0..t.bound {
        for n in m + 1..t.bound {
            if t.iterate(m).is_some() && t.iterate(m) == t.iterate(n) && t.powers[m] != t.powers[n] {
                return false;
            }
        }
    }
    true
}

pub fn plus_triples(t: &Table) -> BTreeSet<Triple> {
    let mut out = BTreeSet::new();
    for n in 0..t.bound {
        let Some(b) = t.iterate(n) else { continue };
        for a in 0..t.k {
            if let Some(c) = t.powers[n][a] {
                out.insert((a, b, c));
            }
        }
    }
    out
}

/// Every table on k elements (origin, then the step as a product over `0..k` and undefined,
/// first position most significant), or only the total ones.
pub fn all_tables(k: usize, total_only: bool) -> Vec<Table> {
    let mut values: Vec<Option<usize>> = (0..k).map(Some).collect();
    if !total_only {
        values.push(None);
    }
    let mut out = Vec::new();
    for origin in 0..k {
        for step in product(&values, k) {
            out.push(Table::new(k, origin, step));
        }
    }
    out
}

/// `itertools.product(values, repeat=n)`, last position fastest.
pub fn product<T: Clone>(values: &[T], n: usize) -> Vec<Vec<T>> {
    let mut out: Vec<Vec<T>> = vec![Vec::new()];
    for _ in 0..n {
        out = out
            .into_iter()
            .flat_map(|p| {
                values.iter().map(move |v| {
                    let mut q = p.clone();
                    q.push(v.clone());
                    q
                })
            })
            .collect();
    }
    out
}

pub fn bool_rho() -> Table {
    Table::new(2, 0, vec![Some(1), Some(1)])
}

pub fn cycle(n: usize) -> Table {
    Table::new(n + 1, 0, (0..=n).map(|i| Some((i + 1) % (n + 1))).collect())
}

pub fn two_chain_window(w: usize) -> Table {
    let mut step: Vec<Option<usize>> = (0..w).map(|i| (i + 1 < w).then_some(i + 1)).collect();
    step.extend((0..w).map(|i| (i + 1 < w).then_some(w + i + 1)));
    Table::new(2 * w, 0, step)
}

pub fn loop_swap() -> Table {
    Table::new(3, 0, vec![Some(0), Some(2), Some(1)])
}

pub fn nat_window(w: usize) -> Table {
    Table::new(w, 0, (0..w).map(|i| (i + 1 < w).then_some(i + 1)).collect())
}

/// Facts about Plus on one table, reported alongside the failing laws.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Facts {
    pub functional: bool,
    pub cancel_right: bool,
    pub conical: bool,
    pub commutative: bool,
    pub total_law: bool,
}

/// The laws of statement 4 on one table; returns the names that fail (sorted, once each).
///
/// right identity; left identity as a value; the step law where both steps are defined;
/// (M) gives Coherent; (I) with (O) gives Coherent; Coherent gives single-valuedness and
/// associativity between given sums; (I) with Coherent gives right cancellation; (I) with
/// (M) gives left cancellation; (M) gives commutativity; (O) gives that only the origin has
/// an inverse; under (I) and (O) the relation on iterates is addition of step counts. On
/// total tables also: associativity in existence form; Plus is total exactly when (M) holds;
/// Plus is single-valued exactly when Coherent holds.
pub fn laws(t: &Table, i: bool, o: bool, m: bool, coherent: bool, plus: &BTreeSet<Triple>) -> (Vec<String>, Facts) {
    let mut bad: BTreeSet<&str> = BTreeSet::new();
    let (k, org) = (t.k, t.origin);
    let mut by_ab: BTreeMap<(usize, usize), BTreeSet<usize>> = BTreeMap::new();
    for &(a, b, c) in plus {
        by_ab.entry((a, b)).or_default().insert(c);
    }
    let functional = by_ab.values().all(|v| v.len() == 1);
    if (0..k).any(|a| !plus.contains(&(a, org, a))) {
        bad.insert("right_identity");
    }
    if plus.iter().any(|&(a, b, c)| a == org && c != b) {
        bad.insert("left_identity_value");
    }
    if plus.iter().any(|&(a, b, c)| match (t.step[b], t.step[c]) {
        (Some(sb), Some(sc)) => !plus.contains(&(a, sb, sc)),
        _ => false,
    }) {
        bad.insert("step_law");
    }
    if m && !coherent {
        bad.insert("minimal_gives_coherent");
    }
    if i && o && !coherent {
        bad.insert("injective_fresh_gives_coherent");
    }
    if coherent && !functional {
        bad.insert("coherent_gives_single_valued");
    }
    if coherent {
        for &(a, b, ab) in plus {
            for (&(b2, c), bcs) in &by_ab {
                if b2 != b {
                    continue;
                }
                for &abc in by_ab.get(&(ab, c)).into_iter().flatten() {
                    if bcs.iter().any(|&bc| !plus.contains(&(a, bc, abc))) {
                        bad.insert("associativity_between_given_sums");
                    }
                }
            }
        }
    }
    let mut firsts: BTreeMap<(usize, usize), BTreeSet<usize>> = BTreeMap::new();
    let mut seconds: BTreeMap<(usize, usize), BTreeSet<usize>> = BTreeMap::new();
    for &(a, b, c) in plus {
        firsts.entry((b, c)).or_default().insert(a);
        seconds.entry((a, c)).or_default().insert(b);
    }
    let cancel_right = firsts.values().all(|v| v.len() == 1);
    let cancel_left = seconds.values().all(|v| v.len() == 1);
    let conical = plus.iter().filter(|p| p.2 == org).all(|&(a, b, _)| a == org && b == org);
    let commutative = plus.iter().all(|&(a, b, c)| plus.contains(&(b, a, c)));
    if i && coherent && !cancel_right {
        bad.insert("right_cancellation");
    }
    if i && m && !cancel_left {
        bad.insert("left_cancellation");
    }
    if m && !commutative {
        bad.insert("commutativity");
    }
    if o && !conical {
        bad.insert("only_origin_has_inverse");
    }
    if i && o {
        let (seq, loops) = orbit(t);
        if loops {
            bad.insert("iterates_end_under_injective_fresh");
        } else {
            let d = seq.len();
            for x in 0..d {
                for y in 0..d {
                    for z in 0..d {
                        if plus.contains(&(seq[x], seq[y], seq[z])) != (x + y == z) {
                            bad.insert("addition_of_step_counts");
                        }
                    }
                }
            }
        }
    }
    let total_law = (0..k).all(|a| (0..k).all(|b| by_ab.contains_key(&(a, b))));
    if t.total {
        for &(a, b, ab) in plus {
            for (&(b2, c), bcs) in &by_ab {
                if b2 == b && !bcs.iter().any(|&bc| by_ab.get(&(ab, c)).into_iter().flatten().any(|&abc| plus.contains(&(a, bc, abc)))) {
                    bad.insert("associativity_existence");
                }
            }
        }
        if total_law != m {
            bad.insert("total_exactly_when_minimal");
        }
        if functional != coherent {
            bad.insert("single_valued_exactly_when_coherent");
        }
    }
    (
        bad.into_iter().map(String::from).collect(),
        Facts { functional, cancel_right, conical, commutative, total_law },
    )
}

/// Every f with f(a, origin) = a and f(a, step b) = step f(a, b) agrees with Plus (total
/// tables). Returns (operations admitted, admitted operations that disagree with Plus).
pub fn forced_law_failures(t: &Table, plus_of: fn(&Table) -> BTreeSet<Triple>) -> (u64, u64) {
    let (k, org) = (t.k, t.origin);
    let plus = plus_of(t);
    let free: Vec<(usize, usize)> = (0..k).flat_map(|a| (0..k).map(move |b| (a, b))).filter(|p| p.1 != org).collect();
    let (mut failures, mut admitted) = (0, 0);
    let range: Vec<usize> = (0..k).collect();
    for values in product(&range, free.len()) {
        let mut f = vec![vec![0usize; k]; k];
        for a in 0..k {
            f[a][org] = a;
        }
        for (&(a, b), &v) in free.iter().zip(&values) {
            f[a][b] = v;
        }
        let step = |x: usize| t.step[x].expect("total table");
        if (0..k).any(|a| (0..k).any(|b| f[a][step(b)] != step(f[a][b]))) {
            continue;
        }
        admitted += 1;
        if plus.iter().any(|&(a, b, c)| f[a][b] != c) {
            failures += 1;
        }
    }
    (admitted, failures)
}

pub fn histories(alphabet: &[u8], max_length: usize) -> Vec<History> {
    (0..=max_length).flat_map(|n| product(alphabet, n)).collect()
}

/// Maps from histories of length at most COUNT_LENGTH to 0..COUNT_VALUES-1 that are additive
/// over every append inside the window (and send single occurrences to 1).
pub fn count_maps(require_single: bool) -> Vec<BTreeMap<History, u32>> {
    let hs = histories(&ALPHABET, COUNT_LENGTH);
    let pos: HashMap<&History, usize> = hs.iter().enumerate().map(|(i, h)| (h, i)).collect();
    let splits: Vec<(usize, usize, usize)> = hs
        .iter()
        .flat_map(|h| (0..=h.len()).map(move |cut| (h, cut)))
        .map(|(h, cut)| (pos[h], pos[&h[..cut].to_vec()], pos[&h[cut..].to_vec()]))
        .collect();
    let singles: Vec<usize> = ALPHABET.iter().map(|x| pos[&vec![*x]]).collect();
    let values: Vec<u32> = (0..COUNT_VALUES).collect();
    let mut out = Vec::new();
    for f in product(&values, hs.len()) {
        if splits.iter().any(|&(h, a, b)| f[h] != f[a] + f[b]) {
            continue;
        }
        if require_single && singles.iter().any(|&s| f[s] != 1) {
            continue;
        }
        out.push(hs.iter().cloned().zip(f).collect());
    }
    out
}

/// The predicates and fixtures `run` uses; replace one to test that the check notices.
#[derive(Clone, Copy)]
pub struct Hooks {
    pub injective: fn(&Table) -> bool,
    pub fresh: fn(&Table) -> bool,
    pub minimal: fn(&Table) -> bool,
    pub plus_triples: fn(&Table) -> BTreeSet<Triple>,
    pub bool_rho: fn() -> Table,
    pub two_chain_window: fn(usize) -> Table,
}

impl Default for Hooks {
    fn default() -> Hooks {
        Hooks {
            injective: is_injective,
            fresh: is_fresh,
            minimal: is_minimal,
            plus_triples,
            bool_rho,
            two_chain_window,
        }
    }
}

pub fn run() -> J {
    run_with(&Hooks::default())
}

fn bools(pairs: &[(&str, bool)]) -> J {
    obj(pairs.iter().map(|(k, v)| (*k, J::from(*v))).collect())
}

pub fn run_with(h: &Hooks) -> J {
    let mut work_units: u64 = 0;
    let mut failures: BTreeMap<String, u64> = BTreeMap::new();
    let mut fail = |name: &str| *failures.entry(name.to_string()).or_insert(0) += 1;
    let (injective, fresh, minimal, plus_of) = (h.injective, h.fresh, h.minimal, h.plus_triples);

    // 1 and 4, every table.
    let (mut tables, mut total_tables, mut total_models) = (0u64, 0u64, 0u64);
    let mut models: BTreeMap<usize, u64> = SIZES.iter().map(|k| (*k, 0)).collect();
    let (mut not_total_law, mut cancel_fails_om, mut conical_fails_im) = (0u64, 0u64, 0u64);
    let mut least: BTreeMap<usize, u64> = SIZES.iter().map(|k| (*k, 0)).collect();
    let mut model_tables: BTreeMap<usize, Vec<Table>> = SIZES.iter().map(|k| (*k, Vec::new())).collect();
    for k in SIZES {
        for t in all_tables(k, false) {
            tables += 1;
            total_tables += u64::from(t.total);
            work_units += 1;
            let (i, o, m) = (injective(&t), fresh(&t), minimal(&t));
            if m != (reached(&t) == (0..k).collect::<BTreeSet<_>>()) {
                fail("minimal_differs_from_reached_set");
            }
            if iter_bijective(&t) != (i && o && m) {
                fail("bijective_exactly_under_three_clauses");
            }
            if i && o && !iter_injective(&t) {
                fail("injective_fresh_gives_injective_iterates");
            }
            if m != iter_onto(&t) {
                fail("minimal_exactly_when_iterates_onto");
            }
            if i && o && m {
                *models.get_mut(&k).unwrap() += 1;
                total_models += u64::from(t.total);
                let seq = orbit(&t).0;
                let mut sorted = seq.clone();
                sorted.sort_unstable();
                if sorted != (0..k).collect::<Vec<_>>() || t.step[*seq.last().unwrap()].is_some() {
                    fail("model_is_a_window");
                }
                model_tables.get_mut(&k).unwrap().push(t.clone());
            }
            let coherent = is_coherent(&t);
            let plus = plus_of(&t);
            let (bad, facts) = laws(&t, i, o, m, coherent, &plus);
            for name in &bad {
                fail(name.as_str());
            }
            if t.total {
                not_total_law += u64::from(!facts.total_law);
                cancel_fails_om += u64::from(o && m && !facts.cancel_right);
                conical_fails_im += u64::from(i && m && !facts.conical);
                *least.get_mut(&k).unwrap() += u64::from(o && m && !i);
            }
        }
    }
    for k in SIZES {
        if models[&k] != (1..=k as u64).product::<u64>() {
            fail("model_count_is_k_factorial");
        }
    }
    let least_size = least.iter().filter(|(_, v)| **v > 0).map(|(k, _)| *k).min();
    if least_size != Some(2) {
        fail("least_size_is_two");
    }

    // 2 and the forced law, total tables of the smaller sizes.
    let (mut unique_cases, mut forced_admitted) = (0u64, 0u64);
    for k in LAW_SIZES {
        let range: Vec<usize> = (0..k).collect();
        for t in all_tables(k, true) {
            work_units += 1;
            unique_cases += 1;
            let commuting: Vec<Vec<Option<usize>>> = product(&range, UNIQUE_WINDOW)
                .into_iter()
                .filter(|f| f[0] == t.origin && (0..UNIQUE_WINDOW - 1).all(|n| Some(f[n + 1]) == t.step[f[n]]))
                .map(|f| f.into_iter().map(Some).collect())
                .collect();
            if commuting != vec![(0..UNIQUE_WINDOW).map(|n| t.iterate(n)).collect::<Vec<_>>()] {
                fail("iterate_map_unique");
            }
            let (admitted, wrong) = forced_law_failures(&t, plus_of);
            forced_admitted += admitted;
            if wrong > 0 {
                fail("law_forced_by_step");
            }
        }
    }

    // 3, pairs of models of one size.
    let mut pairs = 0u64;
    for k in SIZES {
        for s in &model_tables[&k] {
            let so = orbit(s).0;
            for t in &model_tables[&k] {
                pairs += 1;
                let to = orbit(t).0;
                let corr: BTreeSet<(usize, usize)> = (0..so.len().min(to.len())).map(|n| (so[n], to[n])).collect();
                let ok = corr.len() == k
                    && corr.iter().map(|p| p.0).collect::<BTreeSet<_>>().len() == k
                    && corr.iter().map(|p| p.1).collect::<BTreeSet<_>>().len() == k
                    && corr.contains(&(s.origin, t.origin))
                    && corr.iter().all(|&(a, b)| match (s.step[a], t.step[b]) {
                        (Some(x), Some(y)) => corr.contains(&(x, y)),
                        _ => true,
                    })
                    && corr.iter().all(|&(a, b)| s.step[a].is_none() == t.step[b].is_none());
                if !ok {
                    fail("correspondence");
                }
            }
        }
    }

    // 5, the countermodels.
    let rho = (h.bool_rho)();
    let rho_plus = plus_of(&rho);
    let bool_rho_fx = bools(&[
        ("injective", injective(&rho)),
        ("fresh", fresh(&rho)),
        ("minimal", minimal(&rho)),
        ("iter_1_equals_iter_2", rho.iterate(1) == rho.iterate(2)),
        ("bijective", iter_bijective(&rho)),
        ("cancellation_fails", rho_plus.contains(&(0, 1, 1)) && rho_plus.contains(&(1, 1, 1))),
    ]);
    let bool_rho_expected = bools(&[
        ("injective", false),
        ("fresh", true),
        ("minimal", true),
        ("iter_1_equals_iter_2", true),
        ("bijective", false),
        ("cancellation_fails", true),
    ]);
    if bool_rho_fx != bool_rho_expected {
        fail("boolRho");
    }
    let mut cycle_ok = 0u64;
    for n in CYCLES {
        let c = cycle(n);
        let mut good = injective(&c)
            && minimal(&c)
            && !fresh(&c)
            && !iter_bijective(&c)
            && (0..=n).all(|j| c.iterate(j) == Some(j))
            && c.iterate(n + 1) == c.iterate(0);
        let c1 = cycle(n + 1);
        good = good && c1.iterate(n + 1).is_some_and(|b| plus_of(&c1).contains(&(1, b, c1.origin))) && 1 != c1.origin;
        cycle_ok += u64::from(good);
        if !good {
            fail("cycle");
        }
    }
    let w = CHAIN_WINDOW;
    let tc = (h.two_chain_window)(w);
    let tc_plus = plus_of(&tc);
    let two_chain_fx = bools(&[
        ("injective", injective(&tc)),
        ("fresh", fresh(&tc)),
        ("minimal", minimal(&tc)),
        ("second_chain_reached", reached(&tc).iter().any(|x| *x >= w)),
        ("bijective", iter_bijective(&tc)),
        ("plus_has_a_value_at_unreached_second_argument", tc_plus.iter().any(|p| p.1 == w)),
        ("one_order_exists", tc_plus.contains(&(w, 1, w + 1))),
        ("other_order_exists", tc_plus.contains(&(1, w, w + 1))),
    ]);
    let two_chain_expected = bools(&[
        ("injective", true),
        ("fresh", true),
        ("minimal", false),
        ("second_chain_reached", false),
        ("bijective", false),
        ("plus_has_a_value_at_unreached_second_argument", false),
        ("one_order_exists", true),
        ("other_order_exists", false),
    ]);
    if two_chain_fx != two_chain_expected {
        fail("twoChain_window");
    }
    let ls = loop_swap();
    let ls_plus = plus_of(&ls);
    let ls_two_values = ls_plus.contains(&(2, 0, 2)) && ls_plus.contains(&(2, 0, 1));
    let loop_swap_fx = bools(&[
        ("injective", injective(&ls)),
        ("fresh", fresh(&ls)),
        ("minimal", minimal(&ls)),
        ("two_values", ls_two_values),
        ("coherent", is_coherent(&ls)),
    ]);
    let loop_swap_expected =
        bools(&[("injective", true), ("fresh", false), ("minimal", false), ("two_values", true), ("coherent", false)]);
    if loop_swap_fx != loop_swap_expected {
        fail("loopSwap");
    }

    // 6, a window of the naturals.
    let nat = nat_window(NAT_WINDOW);
    let nat_plus = plus_of(&nat);
    let expected: BTreeSet<Triple> = (0..NAT_WINDOW)
        .flat_map(|a| (0..NAT_WINDOW).map(move |b| (a, b, a + b)))
        .filter(|p| p.2 < NAT_WINDOW)
        .collect();
    if nat_plus != expected || !(injective(&nat) && fresh(&nat) && minimal(&nat)) {
        fail("nat_window");
    }

    // 7, occurrences.
    let hs = histories(&ALPHABET, HISTORY_LENGTH);
    for x in ALPHABET {
        let extended: Vec<History> = hs.iter().map(|h| [vec![x], h.clone()].concat()).collect();
        if extended.iter().collect::<BTreeSet<_>>().len() != hs.len() || extended.iter().any(Vec::is_empty) {
            fail("history_step_injective_fresh");
        }
        if hs.iter().any(|h| [vec![x], h.clone()].concat().len() != h.len() + 1) {
            fail("length_step");
        }
    }
    let units = histories(&[b'u'], HISTORY_LENGTH);
    let index: HashMap<History, usize> = units.iter().cloned().enumerate().map(|(n, h)| (h, n)).collect();
    let unit = Table::new(
        units.len(),
        index[&History::new()],
        units.iter().map(|h| index.get(&[vec![b'u'], h.clone()].concat()).copied()).collect(),
    );
    if !(injective(&unit) && fresh(&unit) && minimal(&unit)) {
        fail("unit_histories");
    }
    for h in &hs {
        if Some(index[&vec![b'u'; h.len()]]) != unit.iterate(h.len()) {
            fail("forget_is_iterate_of_length");
        }
    }
    for a in &hs {
        for b in &hs {
            if a.len() + b.len() <= HISTORY_LENGTH && [a.clone(), b.clone()].concat().len() != a.len() + b.len() {
                fail("count_append");
            }
        }
    }
    let with_single = count_maps(true);
    let without_single = count_maps(false);
    if with_single.len() != 1 || with_single[0].iter().any(|(h, v)| *v as usize != h.len()) {
        fail("count_unique");
    }

    let refused = |b: bool| J::from(if b { "REFUSED" } else { "NOT REFUSED" });
    let negatives = vec![
        ("a_total_table_has_the_three_clauses", refused(total_models == 0)),
        ("boolRho_is_injective", refused(!injective(&rho))),
        ("a_cycle_has_a_fresh_origin", refused(!CYCLES.iter().any(|n| fresh(&cycle(*n))))),
        ("the_twoChain_window_is_minimal", refused(!minimal(&tc))),
        ("plus_is_single_valued_on_loopSwap", refused(ls_two_values)),
        ("plus_is_total_on_every_total_table", refused(not_total_law > 0)),
        ("right_cancellation_on_every_total_fresh_minimal_table", refused(cancel_fails_om > 0)),
        ("only_the_origin_has_an_inverse_on_every_total_injective_minimal_table", refused(conical_fails_im > 0)),
        ("a_map_other_than_length_is_additive_with_single_to_one", refused(with_single.len() == 1)),
    ];
    if without_single.len() <= 1 {
        fail("single_to_one_is_used");
    }
    let all_refused = negatives.iter().all(|(_, v)| *v == J::from("REFUSED"));
    let ok = failures.is_empty() && all_refused;
    let by_size = |m: &BTreeMap<usize, u64>| obj(m.iter().map(|(k, v)| (k.to_string(), J::from(*v))).collect());
    obj(vec![
        ("work_units", J::from(work_units)),
        ("tables", J::from(tables)),
        ("total_tables", J::from(total_tables)),
        ("tables_with_three_clauses_by_size", by_size(&models)),
        ("total_tables_with_three_clauses", J::from(total_models)),
        ("total_tables_where_plus_is_not_total", J::from(not_total_law)),
        ("total_tables_fresh_minimal_where_right_cancellation_fails", J::from(cancel_fails_om)),
        ("total_tables_injective_minimal_where_a_non_origin_has_an_inverse", J::from(conical_fails_im)),
        ("total_tables_fresh_minimal_not_injective_by_size", by_size(&least)),
        ("least_size_fresh_minimal_not_injective", J::from(least_size)),
        ("iterate_uniqueness_cases", J::from(unique_cases)),
        ("operations_with_the_two_laws", J::from(forced_admitted)),
        ("model_pairs", J::from(pairs)),
        (
            "fixtures",
            obj(vec![
                ("boolRho", bool_rho_fx),
                ("cycles_as_stated", J::from(cycle_ok)),
                ("twoChain_window", two_chain_fx),
                ("loopSwap", loop_swap_fx),
            ]),
        ),
        ("nat_window_plus_triples", J::from(nat_plus.len())),
        ("histories", J::from(hs.len())),
        ("count_maps_additive_and_single_to_one", J::from(with_single.len())),
        ("count_maps_additive_only", J::from(without_single.len())),
        ("negative_cases", obj(negatives)),
        ("failures", obj(failures.into_iter().map(|(k, v)| (k, J::from(v))).collect())),
        ("verdict", J::from(if ok { "PASS" } else { "FAIL" })),
    ])
}

/// `check_succession_naturals [--report PATH]`: prints the report (indent 2, sorted keys) and
/// writes it to PATH when given. Exit codes: 0 PASS, 1 FAIL or the report cannot be written,
/// 2 usage error.
pub fn main(args: &[String]) -> i32 {
    let report_path = match args {
        [] => None,
        [flag, path] if flag == "--report" => Some(path.clone()),
        [flag] if flag.starts_with("--report=") => Some(flag["--report=".len()..].to_string()),
        _ => {
            eprintln!("usage: check_succession_naturals [--report REPORT]");
            return 2;
        }
    };
    let report = run();
    let text = report.dumps(Style::SORTED_INDENT2);
    if let Some(path) = report_path {
        if let Err(e) = std::fs::write(&path, format!("{text}\n")) {
            eprintln!("check_succession_naturals: {path}: {e}");
            return 1;
        }
    }
    println!("{text}");
    i32::from(report.get("verdict") != Some(&J::from("PASS")))
}
