//! Finite computation: cancellation certificates of integer lists, the per-magnitude
//! domination criterion against an independent pairing search, and the row census.
//!
//! What is checked.
//! - A finite list of integers has a CANCELLATION CERTIFICATE when it can be rearranged
//!   into pairs of exact opposites (x, -x) with x != 0, plus a residual in which no two
//!   entries have opposite signs (zeros may sit in the residual).
//! - CRITERION (one orientation fixed for all magnitudes): the list is dominated in the
//!   positive orientation when, for every magnitude m > 0, the count of entries equal to m
//!   is at least the count of entries equal to -m; in the negative orientation when the
//!   reverse holds for every m > 0. The criterion holds when one orientation dominates.
//! - The BRUTE FORCE decision does not use magnitude counts. It enumerates pairings of
//!   entry positions (each position is left alone or paired with a later position holding
//!   its exact opposite) and tests the leftover entries directly with the verifier.
//! - Checks: a control that has a certificate (exhibited and re-verified); the refusals
//!   [2, -1, -1] and [-2, -2, -1, 2, 2, 2]; agreement of criterion and brute force on all
//!   3125 lists of length 5 and all 15625 lists of length 6 over {-2..2}; the row census
//!   of layers n <= 60 over three carriers, rebuilt from the divisor recursion; negative
//!   controls (a corrupted certificate, two wrong criteria).
//!
//! Source: 19L57G1 at revision 217130a61a1c591d42f746f7508ffa27b6f7b03b
//! (research/fresh_characters, research/natural_sections); written anew. Ported from
//! scripts/check_certificate_refusal.py.
//!
//! This is a finite computation on declared bounds (entries in {-2..2}, lengths 5 and 6,
//! layers n <= 60). In the row census every refusing row and every row with at most 9
//! entries is decided by both the criterion and the pairing search, the other rows
//! (certified, longer than 9 entries) by the criterion only. It is not a general
//! statement. Integer arithmetic only.
//!
//! AuthorityEffect: None; finite integer check.

use crate::pyjson::{obj, Style, J};
use num_integer::Integer;
use std::collections::{BTreeMap, BTreeSet};

pub const VALUES: [i64; 5] = [-2, -1, 0, 1, 2];
pub const ROW_BOUND: usize = 60;

pub type Pairs = Vec<(i64, i64)>;

// ---------------------------------------------------------------- verifier

/// No two entries have opposite signs (zeros are neutral).
pub fn single_signed(items: &[i64]) -> bool {
    !(items.iter().any(|&v| v > 0) && items.iter().any(|&v| v < 0))
}

/// Multiplicity of each value.
pub fn counter(items: &[i64]) -> BTreeMap<i64, usize> {
    let mut c = BTreeMap::new();
    for &v in items {
        *c.entry(v).or_insert(0) += 1;
    }
    c
}

fn count_of(c: &BTreeMap<i64, usize>, v: i64) -> usize {
    c.get(&v).copied().unwrap_or(0)
}

/// True when pairs and residual rearrange items as a multiset, every pair is (x, -x)
/// with x != 0, and the residual is single-signed.
pub fn verify_certificate(items: &[i64], pairs: &[(i64, i64)], residual: &[i64]) -> bool {
    for &(x, y) in pairs {
        if x == 0 || y != -x {
            return false;
        }
    }
    let mut flat: Vec<i64> = pairs.iter().flat_map(|&(x, y)| [x, y]).collect();
    flat.extend_from_slice(residual);
    if counter(&flat) != counter(items) {
        return false;
    }
    single_signed(residual)
}

// ---------------------------------------------------------------- criterion

pub fn magnitudes(items: &[i64]) -> BTreeSet<i64> {
    items.iter().filter(|&&v| v != 0).map(|v| v.abs()).collect()
}

pub fn dominated(items: &[i64], orientation: i64) -> bool {
    let counts = counter(items);
    magnitudes(items).iter().all(|&m| count_of(&counts, orientation * m) >= count_of(&counts, -orientation * m))
}

pub fn criterion(items: &[i64]) -> bool {
    dominated(items, 1) || dominated(items, -1)
}

// ---------------------------------------------------------------- brute force

/// Call `visit(pairs, residual)` for every choice of which positions pair with which
/// exact opposites, positions processed left to right, until `visit` returns true.
/// Returns whether some call returned true.
pub fn decompositions(items: &[i64], visit: &mut dyn FnMut(&[(i64, i64)], &[i64]) -> bool) -> bool {
    fn go(items: &[i64], i: usize, used: &mut Vec<bool>, pairs: &mut Pairs, residual: &mut Vec<i64>, visit: &mut dyn FnMut(&[(i64, i64)], &[i64]) -> bool) -> bool {
        let n = items.len();
        if i == n {
            return visit(pairs, residual);
        }
        if used[i] {
            return go(items, i + 1, used, pairs, residual, visit);
        }
        residual.push(items[i]);
        let hit = go(items, i + 1, used, pairs, residual, visit);
        residual.pop();
        if hit {
            return true;
        }
        for j in (i + 1)..n {
            if !used[j] && items[j] == -items[i] && items[i] != 0 {
                used[j] = true;
                pairs.push((items[i], items[j]));
                let hit = go(items, i + 1, used, pairs, residual, visit);
                pairs.pop();
                used[j] = false;
                if hit {
                    return true;
                }
            }
        }
        false
    }
    go(items, 0, &mut vec![false; items.len()], &mut Vec::new(), &mut Vec::new(), visit)
}

/// The number of decompositions enumerated for a list.
pub fn count_decompositions(items: &[i64]) -> u64 {
    let mut count = 0u64;
    decompositions(items, &mut |_, _| {
        count += 1;
        false
    });
    count
}

pub type Verifier<'a> = &'a dyn Fn(&[i64], &[(i64, i64)], &[i64]) -> bool;
pub type Decider<'a> = &'a dyn Fn(&[i64]) -> bool;

pub fn find_certificate_with(items: &[i64], verifier: Verifier) -> Option<(Pairs, Vec<i64>)> {
    let mut found = None;
    decompositions(items, &mut |pairs, residual| {
        if verifier(items, pairs, residual) {
            found = Some((pairs.to_vec(), residual.to_vec()));
            true
        } else {
            false
        }
    });
    found
}

pub fn find_certificate(items: &[i64]) -> Option<(Pairs, Vec<i64>)> {
    find_certificate_with(items, &verify_certificate)
}

pub fn brute_force_with(items: &[i64], verifier: Verifier) -> bool {
    find_certificate_with(items, verifier).is_some()
}

pub fn brute_force(items: &[i64]) -> bool {
    brute_force_with(items, &verify_certificate)
}

// ---------------------------------------------------------------- wrong criteria

pub fn wrong_total_zero_or_single_signed(items: &[i64]) -> bool {
    items.iter().sum::<i64>() == 0 || single_signed(items)
}

/// Vacuously true for every list: for each magnitude one side has at least the other's
/// count. Kept as the wrong criterion "orientation chosen per magnitude".
pub fn wrong_per_magnitude_any_side(items: &[i64]) -> bool {
    let counts = counter(items);
    magnitudes(items).iter().all(|&m| count_of(&counts, m) >= count_of(&counts, -m) || count_of(&counts, -m) >= count_of(&counts, m))
}

// ---------------------------------------------------------------- census

/// All lists of the given length over `VALUES`, last position varying fastest.
pub fn all_lists(length: usize) -> Vec<Vec<i64>> {
    let total = VALUES.len().pow(length as u32);
    (0..total)
        .map(|mut idx| {
            let mut t = vec![0; length];
            for slot in t.iter_mut().rev() {
                *slot = VALUES[idx % VALUES.len()];
                idx /= VALUES.len();
            }
            t
        })
        .collect()
}

#[derive(Clone, Debug, PartialEq)]
pub struct Agreement {
    pub lists: u64,
    pub certified: u64,
    pub refused: u64,
    pub disagreements: u64,
    pub first_disagreement: Option<Vec<i64>>,
}

pub fn agreement_census_with(length: usize, crit: Decider, brute: Decider) -> Agreement {
    let (mut certified, mut refused, mut disagreements) = (0, 0, 0);
    let mut first = None;
    for items in all_lists(length) {
        let c = crit(&items);
        let b = brute(&items);
        if c != b {
            disagreements += 1;
            if first.is_none() {
                first = Some(items.clone());
            }
        }
        if b {
            certified += 1;
        } else {
            refused += 1;
        }
    }
    Agreement { lists: certified + refused, certified, refused, disagreements, first_disagreement: first }
}

pub fn agreement_census(length: usize) -> Agreement {
    agreement_census_with(length, &criterion, &brute_force)
}

// ---------------------------------------------------------------- row census

fn poly_trim(mut p: Vec<i64>) -> Vec<i64> {
    while p.last() == Some(&0) {
        p.pop();
    }
    p
}

/// Quotient and remainder of p by a monic g; coefficient lists, lowest degree first.
pub fn poly_divmod_monic(p: &[i64], g: &[i64]) -> (Vec<i64>, Vec<i64>) {
    let mut r = poly_trim(p.to_vec());
    let g = poly_trim(g.to_vec());
    let mut q = vec![0i64; (r.len() + 1).saturating_sub(g.len())];
    while r.len() >= g.len() {
        let k = r.len() - g.len();
        let c = r[r.len() - 1];
        q[k] = c;
        for (i, gi) in g.iter().enumerate() {
            r[i + k] -= c * gi;
        }
        r = poly_trim(r);
    }
    (poly_trim(q), r)
}

/// Fresh part of layer n: (x^n - 1) divided by the fresh parts of every proper divisor
/// of n; coefficient list, lowest degree first. Panics if a division leaves a remainder.
pub fn cyclotomic(n: usize) -> Vec<i64> {
    let mut acc = vec![0i64; n + 1];
    acc[0] = -1;
    acc[n] = 1;
    for d in 1..n {
        if n % d == 0 {
            let (q, rem) = poly_divmod_monic(&acc, &cyclotomic(d));
            assert!(rem.is_empty(), "layer {n}: remainder at divisor {d}");
            acc = q;
        }
    }
    acc
}

pub fn fresh_members(n: usize) -> Vec<usize> {
    (0..n).filter(|c| c.gcd(&n) == 1).collect()
}

pub fn row_v2(n: usize) -> Option<Vec<i64>> {
    Some(vec![fresh_members(n).len() as i64; n])
}

pub fn row_v5(n: usize) -> Option<Vec<i64>> {
    if n % 2 == 1 {
        return None;
    }
    let fresh = fresh_members(n);
    Some((0..n).map(|a| fresh.iter().map(|c| if (a * c) % 2 == 0 { 1 } else { -1 }).sum()).collect())
}

pub fn row_v6(n: usize) -> Option<Vec<i64>> {
    let cyc = cyclotomic(n);
    let fresh = fresh_members(n);
    let mut out = Vec::new();
    for a in 0..n {
        let mut poly = vec![0i64; n];
        for c in &fresh {
            poly[(a * c) % n] += 1;
        }
        let (_, rem) = poly_divmod_monic(&poly, &cyc);
        if rem.len() > 1 {
            return None;
        }
        out.push(rem.first().copied().unwrap_or(0));
    }
    Some(out)
}

#[derive(Clone, Debug, PartialEq)]
pub struct SmallestRefusal {
    pub carrier: String,
    pub n: usize,
    pub terms: Vec<i64>,
    pub total: i64,
}

#[derive(Clone, Debug, PartialEq)]
pub struct RowCensus {
    pub bound: usize,
    pub families: usize,
    pub families_two_or_more_magnitudes: usize,
    pub refusals: usize,
    pub refusal_layers: Vec<usize>,
    pub all_refusals_odd_layer: bool,
    pub smallest_refusal: Option<SmallestRefusal>,
    pub rows_decided_by_search_and_criterion: usize,
    pub refusing_rows_decided_by_search: usize,
    pub rows_decided_by_criterion_only: usize,
    pub short_row_disagreements: usize,
}

pub fn row_census_with(bound: usize, crit: Decider, brute: Decider) -> RowCensus {
    let carriers: [(&str, fn(usize) -> Option<Vec<i64>>); 3] = [("V2", row_v2), ("V5", row_v5), ("V6", row_v6)];
    let mut rows: Vec<(&str, usize, Vec<i64>)> = Vec::new();
    for (name, f) in carriers {
        for n in 1..=bound {
            if let Some(terms) = f(n) {
                rows.push((name, n, terms));
            }
        }
    }
    let diverse = rows.iter().filter(|r| magnitudes(&r.2).len() >= 2).count();
    let refused: Vec<&(&str, usize, Vec<i64>)> = rows.iter().filter(|r| !crit(&r.2)).collect();
    let smallest = refused.iter().min_by_key(|r| (r.1, r.0));
    // Every refusing row and every row with at most 9 entries is also decided by the
    // pairing search; the remaining rows (certified, longer than 9 entries) are decided
    // by the criterion only.
    let searched: Vec<&(&str, usize, Vec<i64>)> = rows.iter().filter(|r| r.2.len() <= 9 || !crit(&r.2)).collect();
    let short_misses = searched.iter().filter(|r| crit(&r.2) != brute(&r.2)).count();
    RowCensus {
        bound,
        families: rows.len(),
        families_two_or_more_magnitudes: diverse,
        refusals: refused.len(),
        refusal_layers: refused.iter().map(|r| r.1).collect::<BTreeSet<_>>().into_iter().collect(),
        all_refusals_odd_layer: refused.iter().all(|r| r.1 % 2 == 1),
        smallest_refusal: smallest.map(|r| SmallestRefusal { carrier: r.0.to_string(), n: r.1, terms: r.2.clone(), total: r.2.iter().sum() }),
        rows_decided_by_search_and_criterion: searched.len(),
        refusing_rows_decided_by_search: searched.iter().filter(|r| !crit(&r.2)).count(),
        rows_decided_by_criterion_only: rows.len() - searched.len(),
        short_row_disagreements: short_misses,
    }
}

pub fn row_census() -> RowCensus {
    row_census_with(ROW_BOUND, &criterion, &brute_force)
}

// ---------------------------------------------------------------- report

fn share(num: u64, den: u64) -> String {
    let g = num.gcd(&den);
    if den / g == 1 {
        format!("{}", num / g)
    } else {
        format!("{}/{}", num / g, den / g)
    }
}

fn agreement_json(a: &Agreement) -> J {
    obj(vec![
        ("lists", J::from(a.lists)),
        ("certified", J::from(a.certified)),
        ("refused", J::from(a.refused)),
        ("disagreements", J::from(a.disagreements)),
        ("first_disagreement", J::Arr(a.first_disagreement.iter().map(|l| J::from(l.clone())).collect())),
        ("certified_share", J::from(share(a.certified, a.lists))),
    ])
}

fn py_list(items: &[i64]) -> String {
    format!("[{}]", items.iter().map(|v| v.to_string()).collect::<Vec<_>>().join(", "))
}

fn lists_json(ls: &[Vec<i64>]) -> J {
    J::Arr(ls.iter().map(|l| J::from(l.clone())).collect())
}

/// Run every check; `Ok(report)` when all hold, `Err(message)` at the first that fails.
pub fn run() -> Result<J, String> {
    fn require(cond: bool, msg: impl FnOnce() -> String) -> Result<(), String> {
        if cond {
            Ok(())
        } else {
            Err(msg())
        }
    }
    let mut out: Vec<(&str, J)> = vec![("label", J::from("FINITE_COMPUTATION")), ("bounds", J::from("entries in -2..2, lengths 5 and 6, layers n<=60"))];

    // 1. control
    let control = vec![3, -3, 1, 1, -2, 2, 0];
    let (pairs, residual) = find_certificate(&control).ok_or_else(|| "control has no certificate".to_string())?;
    require(verify_certificate(&control, &pairs, &residual), || "control certificate fails verification".into())?;
    require(criterion(&control), || "criterion refuses the control".into())?;
    out.push((
        "control",
        obj(vec![
            ("list", J::from(control.clone())),
            ("pairs", J::Arr(pairs.iter().map(|&(x, y)| J::from(vec![x, y])).collect())),
            ("residual", J::from(residual.clone())),
            ("total", J::from(control.iter().sum::<i64>())),
        ]),
    ));

    // 7a. corrupted certificate
    require(!pairs.is_empty(), || "control certificate has no pair to corrupt".into())?;
    let mut bad_pairs = pairs.clone();
    bad_pairs[0].1 += 1;
    require(!verify_certificate(&control, &bad_pairs, &residual), || "corrupted certificate accepted".into())?;
    out.push(("corrupted_certificate_rejected", J::from(true)));

    // 2, 3. refusals
    let wedge = vec![-2, -2, -1, 2, 2, 2];
    let mut refusals = Vec::new();
    for items in [vec![2, -1, -1], wedge.clone()] {
        require(!brute_force(&items), || format!("{} has a certificate by search", py_list(&items)))?;
        require(!criterion(&items), || format!("criterion accepts {}", py_list(&items)))?;
        refusals.push((
            py_list(&items),
            obj(vec![
                ("total", J::from(items.iter().sum::<i64>())),
                ("decompositions_searched", J::from(count_decompositions(&items))),
                ("criterion", J::from(false)),
                ("search", J::from(false)),
            ]),
        ));
    }
    out.push(("refusals", J::Obj(refusals)));

    // 4. agreement census
    let c5 = agreement_census(5);
    require(c5.lists == 3125 && c5.disagreements == 0, || format!("length-5 census: {c5:?}"))?;
    out.push(("length_5", agreement_json(&c5)));
    let c6 = agreement_census(6);
    require(c6.lists == 15625 && c6.disagreements == 0, || format!("length-6 census: {c6:?}"))?;
    out.push(("length_6", agreement_json(&c6)));
    let wit = vec![1, 2, -1, -2, 1, 1];
    let (wc, ws) = (criterion(&wit), brute_force(&wit));
    out.push(("legacy_witness", obj(vec![("list", J::from(wit.clone())), ("criterion", J::from(wc)), ("search", J::from(ws))])));
    require(wc == ws, || "legacy witness disagreement".into())?;

    // 5. row census
    let rc = row_census();
    require(rc.short_row_disagreements == 0, || "row criterion/search disagreement".into())?;
    require((rc.families, rc.families_two_or_more_magnitudes, rc.refusals) == (150, 54, 29), || format!("row census counts changed: {rc:?}"))?;
    require(rc.refusing_rows_decided_by_search == rc.refusals, || "a refusing row was not decided by search".into())?;
    require(matches!(&rc.smallest_refusal, Some(s) if s.n == 3 && s.terms == vec![2, -1, -1]), || "smallest refusing row differs".into())?;
    let s = rc.smallest_refusal.as_ref().expect("checked above");
    out.push((
        "row_census",
        obj(vec![
            ("bound", J::from(rc.bound)),
            ("families", J::from(rc.families)),
            ("families_two_or_more_magnitudes", J::from(rc.families_two_or_more_magnitudes)),
            ("refusals", J::from(rc.refusals)),
            ("refusal_layers", J::from(rc.refusal_layers.clone())),
            ("all_refusals_odd_layer", J::from(rc.all_refusals_odd_layer)),
            (
                "smallest_refusal",
                obj(vec![("carrier", J::from(&s.carrier)), ("n", J::from(s.n)), ("terms", J::from(s.terms.clone())), ("total", J::from(s.total))]),
            ),
            ("rows_decided_by_search_and_criterion", J::from(rc.rows_decided_by_search_and_criterion)),
            ("refusing_rows_decided_by_search", J::from(rc.refusing_rows_decided_by_search)),
            ("rows_decided_by_criterion_only", J::from(rc.rows_decided_by_criterion_only)),
            ("short_row_disagreements", J::from(rc.short_row_disagreements)),
        ]),
    ));

    // 7b, 7c. wrong criteria
    let tz: Vec<Vec<i64>> = [vec![2, -1, -1], wedge.clone()].into_iter().filter(|x| wrong_total_zero_or_single_signed(x) != brute_force(x)).collect();
    require(!tz.is_empty(), || "total-zero criterion does not disagree on a printed list".into())?;
    let ma: Vec<Vec<i64>> = [vec![2, -1, -1], wedge.clone(), wit.clone()].into_iter().filter(|x| wrong_per_magnitude_any_side(x) != brute_force(x)).collect();
    require(ma.contains(&wedge), || "any-side criterion does not disagree on the wedge".into())?;
    out.push(("wrong_total_zero_disagrees_on", lists_json(&tz)));
    out.push(("wrong_any_side_disagrees_on", lists_json(&ma)));
    out.push(("wrong_any_side_agrees_on_legacy_witness", J::from(wrong_per_magnitude_any_side(&wit) == brute_force(&wit))));
    Ok(obj(out))
}

/// Prints the sorted JSON report and `PASS` (exit code 0), or `FAIL: <reason>` on
/// standard error (exit code 1).
pub fn main() -> i32 {
    match run() {
        Ok(report) => {
            println!("{}", report.dumps(Style::SORTED));
            println!("PASS");
            0
        }
        Err(msg) => {
            eprintln!("FAIL: {msg}");
            1
        }
    }
}
