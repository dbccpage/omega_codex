//! Neville extrapolation in x = L^(-p) to x = 0, over exact rationals and intervals.
//!
//! What is computed.
//!  1. Exactness. For data g(L) = f + c1 L^(-p) + ... + c_{n-1} L^(-(n-1)p), a polynomial of
//!     degree < n in x = L^(-p), Neville's tableau at x = 0 returns f exactly. Checked on 40
//!     polynomials (n = 2..5 nodes, p = 1 and 2, rational coefficients from a fixed list) with
//!     chain lengths drawn from {4, 6, 8, 12, 16}.
//!  2. Interval cases. With interval data, the apex interval contains the point extrapolant of
//!     every corner choice of the data (all 2^n corners) for 8 cases, one for each n = 2..5
//!     and p = 1, 2. Soundness for other data rests on the inclusion property of the interval
//!     operations, not on this check.
//!  3. Status. `neville_at_zero` returns an `Extraction`, never a bare number: the apex
//!     together with the status UNCERTIFIED_EXTRACTION_PROXY, the assumptions under which it
//!     would be the limit, and its provenance (method, script, p, lengths and values). The
//!     provenance has a fixed schema and is checked at construction: an Extraction whose
//!     method or script is not this one's, or whose value is not the tableau apex of its
//!     recorded p, lengths and values, is refused. The apex is the value at x = 0 of the
//!     interpolating polynomial, not a certified thermodynamic limit. An Extraction has
//!     private fields and no arithmetic.
//!
//! Negative cases:
//!  - data with the wrong power (g = f + c L^-3 extrapolated with p = 2) do not return f;
//!  - n nodes do not return f for a polynomial of degree n in x;
//!  - one node, a repeated chain length, or a non-positive length are errors;
//!  - p = 0 and p = -1 are errors; a surplus or missing value is an error;
//!  - an Extraction with another status, with assumptions other than ASSUMPTIONS, an empty
//!    provenance, another method or script, or values it was not computed from is an error.
//! Not carried from the earlier version: the four cases where p or a value was a float, a
//! bool or a non-integer rational. Here p and the lengths are machine integers and values are
//! exact rationals or intervals by type, so those inputs cannot be written. The count of
//! refused claims is therefore 16, not 20.
//!
//! Source: atlas/finite_to_continuum/code/wilsonian_extrapolator.py. Not carried: extensive
//! data, the finite-size residuals, select_lengths, and the Meron numbers.
//!
//! Bound: the polynomials and cases listed. A pass shows Neville elimination is exact on the
//! polynomial data and encloses the corner extrapolants on the interval cases listed. It does
//! not show that any physical observable has a polynomial finite-size expansion, or the size
//! of the remainder for data that are not polynomial.

use crate::ftc_rational_intervals as ri;
use crate::pyjson::J;
use num_bigint::BigInt;
use ri::{q, qi, Interval, Q};
use std::collections::BTreeMap;

pub const LABEL: &str = "FINITE_COMPUTATION";
pub const BOUND: &str = "40 polynomial cases, 8 interval cases, lengths from {4, 6, 8, 12, 16}";
pub const STATUS: &str = "UNCERTIFIED_EXTRACTION_PROXY";
pub const LENGTHS: [i64; 5] = [4, 6, 8, 12, 16];
pub const SCRIPT: &str = "code/rust/src/checks/checks_g08/src/bin/check_ftc_neville_extrapolation.rs";
pub const ASSUMPTIONS: [&str; 3] = [
    "the data are a polynomial of degree < n in x = L^-p, n the number of lengths; not checked \
     here (declared regularity, OWED G4)",
    "no bound on the remainder of data that are not such a polynomial is given or used",
    "the value is the interpolating polynomial at x = 0, not a certified limit",
];
pub const METHOD: &str = "neville_tableau_at_x0";
pub const PROVENANCE_KEYS: [&str; 5] = ["method", "script", "p", "lengths", "values"];

pub fn coeffs() -> Vec<Q> {
    [(5, 7), (-3, 1), (11, 2), (1, 9), (-13, 4), (2, 1), (7, 3)].iter().map(|(n, d)| q(*n, *d)).collect()
}

/// A datum or an apex: an exact rational or an interval.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Value {
    Exact(Q),
    Iv(Interval),
}

impl Value {
    fn iv(&self) -> Interval {
        match self {
            Value::Exact(x) => Interval::point(x.clone()),
            Value::Iv(i) => i.clone(),
        }
    }
    pub fn exact(&self) -> Option<&Q> {
        match self {
            Value::Exact(x) => Some(x),
            Value::Iv(_) => None,
        }
    }
    pub fn interval(&self) -> Option<&Interval> {
        match self {
            Value::Iv(i) => Some(i),
            Value::Exact(_) => None,
        }
    }
}

/// One provenance field.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Prov {
    Text(String),
    P(i64),
    Lengths(Vec<i64>),
    Values(Vec<Value>),
}

pub type Provenance = Vec<(String, Prov)>;

/// An extrapolated value that keeps its epistemic status across function boundaries.
/// Fields are private; equal only to an Extraction with the same fields; no arithmetic.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Extraction {
    value: Value,
    status: String,
    assumptions: Vec<String>,
    provenance: Provenance,
}

impl Extraction {
    pub fn new(value: Value, status: &str, assumptions: &[&str], provenance: Provenance) -> Result<Extraction, String> {
        if status != STATUS {
            return Err(format!("an extraction here is {STATUS}, not {status:?}"));
        }
        if assumptions.is_empty() || assumptions.iter().any(|a| a.is_empty()) {
            return Err("an extraction must state its assumptions".into());
        }
        if assumptions != &ASSUMPTIONS[..] {
            return Err("an extraction carries exactly the canonical ASSUMPTIONS of this method".into());
        }
        let provenance = checked_provenance(&value, provenance)?;
        Ok(Extraction {
            value,
            status: status.to_string(),
            assumptions: assumptions.iter().map(|a| a.to_string()).collect(),
            provenance,
        })
    }
    pub fn value(&self) -> &Value {
        &self.value
    }
    pub fn status(&self) -> &str {
        &self.status
    }
    pub fn assumptions(&self) -> &[String] {
        &self.assumptions
    }
    pub fn provenance(&self) -> &Provenance {
        &self.provenance
    }
}

/// The complete provenance schema, checked against a recomputation from its own inputs.
///
/// Provenance is (method, script, p, lengths, values) in that order, with this module's method
/// and script; the value must be what the tableau gives on those inputs. An empty, partial,
/// reordered, relabelled or unbound record is an error.
pub fn checked_provenance(value: &Value, provenance: Provenance) -> Result<Provenance, String> {
    let keys: Vec<&str> = provenance.iter().map(|(k, _)| k.as_str()).collect();
    if keys != PROVENANCE_KEYS {
        return Err(format!("provenance must have exactly the keys {PROVENANCE_KEYS:?}, got {keys:?}"));
    }
    match &provenance[0].1 {
        Prov::Text(m) if m == METHOD => {}
        other => return Err(format!("provenance method {other:?} is not {METHOD:?}")),
    }
    match &provenance[1].1 {
        Prov::Text(s) if s == SCRIPT => {}
        other => return Err(format!("provenance script {other:?} is not {SCRIPT:?}")),
    }
    let (p, lengths, values) = match (&provenance[2].1, &provenance[3].1, &provenance[4].1) {
        (Prov::P(p), Prov::Lengths(l), Prov::Values(v)) => (*p, l, v),
        _ => return Err("provenance inputs are not in canonical form".into()),
    };
    let recomputed = neville_value(lengths, values, p)
        .map_err(|e| format!("provenance inputs are not a valid Neville input: {e}"))?;
    if recomputed != *value {
        return Err("the value is not the Neville apex of the recorded inputs".into());
    }
    Ok(provenance)
}

fn provenance_for(lengths: &[i64], values: &[Value], p: i64) -> Provenance {
    vec![
        ("method".into(), Prov::Text(METHOD.into())),
        ("script".into(), Prov::Text(SCRIPT.into())),
        ("p".into(), Prov::P(p)),
        ("lengths".into(), Prov::Lengths(lengths.to_vec())),
        ("values".into(), Prov::Values(values.to_vec())),
    ]
}

/// Extrapolate to x = 0; returns an Extraction labelled UNCERTIFIED_EXTRACTION_PROXY.
pub fn neville_at_zero(lengths: &[i64], values: &[Value], p: i64) -> Result<Extraction, String> {
    let value = neville_value(lengths, values, p)?;
    Extraction::new(value, STATUS, &ASSUMPTIONS, provenance_for(lengths, values, p))
}

/// T_{i,k} = (L_{i+k}^p T_{i+1,k-1} - L_i^p T_{i,k-1}) / (L_{i+k}^p - L_i^p).
/// The apex is exact when every datum is exact, an interval otherwise.
fn neville_value(lengths: &[i64], values: &[Value], p: i64) -> Result<Value, String> {
    if p < 1 {
        return Err("p must be >= 1".into());
    }
    if values.len() != lengths.len() {
        return Err("one value per chain length is required".into());
    }
    if lengths.len() < 2 {
        return Err("at least two chain lengths are required".into());
    }
    let mut distinct = lengths.to_vec();
    distinct.sort();
    distinct.dedup();
    if distinct.len() != lengths.len() {
        return Err("chain lengths must be distinct".into());
    }
    if lengths.iter().any(|l| *l <= 0) {
        return Err("chain lengths must be positive".into());
    }
    let mut order: Vec<usize> = (0..lengths.len()).collect();
    order.sort_by_key(|i| lengths[*i]);
    let lp: Vec<Q> =
        order.iter().map(|i| Q::from_integer(num_traits::pow(BigInt::from(lengths[*i]), p as usize))).collect();
    let all_exact = values.iter().all(|v| v.exact().is_some());
    let mut col: Vec<Interval> = order.iter().map(|i| values[*i].iv()).collect();
    for k in 1..lp.len() {
        let mut next = Vec::with_capacity(lp.len() - k);
        for i in 0..lp.len() - k {
            let num = col[i + 1].mul(&Interval::point(lp[i + k].clone())).sub(&col[i].mul(&Interval::point(lp[i].clone())));
            next.push(num.div(&Interval::point(&lp[i + k] - &lp[i]))?);
        }
        col = next;
    }
    // On exact data every interval above is a point, so its lower end is the exact apex.
    Ok(if all_exact { Value::Exact(col[0].lo().clone()) } else { Value::Iv(col[0].clone()) })
}

pub fn poly(coeffs: &[Q], l: i64, p: i64) -> Q {
    let x = Q::new(1.into(), num_traits::pow(BigInt::from(l), p as usize));
    let mut total = qi(0);
    let mut power = qi(1);
    for c in coeffs {
        total += c * &power;
        power *= &x;
    }
    total
}

/// (n, p, coefficients, lengths) for the 40 polynomial cases.
pub fn cases() -> Vec<(usize, i64, Vec<Q>, Vec<i64>)> {
    let cf = coeffs();
    let mut out = Vec::new();
    for n in 2..6 {
        for p in [1, 2] {
            for shift in 0..5 {
                let c: Vec<Q> = (0..n).map(|j| cf[(shift + j) % cf.len()].clone()).collect();
                let ls: Vec<i64> = (0..n).map(|j| LENGTHS[(shift + j) % LENGTHS.len()]).collect();
                out.push((n, p, c, ls));
            }
        }
    }
    out
}

pub fn expected() -> BTreeMap<String, J> {
    [("exact_recoveries", 40), ("interval_cases_sound", 8), ("corner_checks", 120), ("labelled_extractions", 48), ("refused_claims", 16)]
        .iter()
        .map(|(k, v)| (k.to_string(), J::from(*v)))
        .collect()
}

/// The extraction carries its status, its assumptions and the exact provenance of this call.
pub fn labelled(e: &Extraction, lengths: &[i64], values: &[Value], p: i64) -> bool {
    e.status() == STATUS
        && e.assumptions() == ASSUMPTIONS
        && *e.provenance() == provenance_for(lengths, values, p)
        && checked_provenance(e.value(), e.provenance().clone()).is_ok()
}

fn exact_vals(v: Vec<Q>) -> Vec<Value> {
    v.into_iter().map(Value::Exact).collect()
}

pub fn run_checks(expected: &BTreeMap<String, J>) -> Result<J, String> {
    let cs = cases();
    let (mut exact_ok, mut tagged) = (0i64, 0i64);
    for (_, p, c, ls) in &cs {
        let vals = exact_vals(ls.iter().map(|l| poly(c, *l, *p)).collect());
        let e = neville_at_zero(ls, &vals, *p)?;
        tagged += labelled(&e, ls, &vals, *p) as i64;
        exact_ok += (e.value().exact() == Some(&c[0])) as i64;
    }
    let (mut sound, mut corners) = (0i64, 0i64);
    for (_, p, c, ls) in cs.iter().step_by(5) {
        let radius = q(1, 1000);
        let ivs: Vec<Interval> = ls
            .iter()
            .map(|l| Interval::new(poly(c, *l, *p) - &radius, poly(c, *l, *p) + &radius))
            .collect::<Result<_, _>>()?;
        let data: Vec<Value> = ivs.iter().cloned().map(Value::Iv).collect();
        let e = neville_at_zero(ls, &data, *p)?;
        tagged += labelled(&e, ls, &data, *p) as i64;
        let apex = e.value().interval().ok_or("interval data gave an exact apex")?.clone();
        let mut ok = true;
        for pick in 0..(1u32 << ls.len()) {
            let pts = exact_vals(
                ivs.iter()
                    .enumerate()
                    .map(|(i, d)| if pick >> (ls.len() - 1 - i) & 1 == 0 { d.lo().clone() } else { d.hi().clone() })
                    .collect(),
            );
            corners += 1;
            let corner = neville_at_zero(ls, &pts, *p)?;
            ok &= apex.contains(corner.value().exact().ok_or("exact data gave an interval apex")?);
        }
        sound += ok as i64;
    }

    let mut refused = 0i64;
    let ls = [4i64, 6, 8];
    let f = q(5, 7);
    let wrong_power = exact_vals(ls.iter().map(|l| &f + q(3, l.pow(3))).collect());
    if neville_at_zero(&ls, &wrong_power, 2)?.value().exact() != Some(&f) {
        refused += 1;
    }
    let c = [q(5, 7), qi(1), qi(1), qi(1)];
    let degree_n = exact_vals(ls.iter().map(|l| poly(&c, *l, 2)).collect());
    if neville_at_zero(&ls, &degree_n, 2)?.value().exact() != Some(&f) {
        refused += 1;
    }
    let ones = |n: usize| exact_vals(vec![qi(1); n]);
    for (bad_ls, n) in [(vec![4], 1), (vec![4, 4], 2), (vec![0, 4], 2)] {
        if neville_at_zero(&bad_ls, &ones(n), 2).is_err() {
            refused += 1;
        }
    }
    for bad_p in [0, -1] {
        if neville_at_zero(&[4, 6], &ones(2), bad_p).is_err() {
            refused += 1;
        }
    }
    for (bad_ls, n) in [(vec![4, 6], 3), (vec![4, 6, 8], 2)] {
        if neville_at_zero(&bad_ls, &ones(n), 2).is_err() {
            refused += 1;
        }
    }
    // the label cannot be dropped or replaced: an extraction claiming another status, or none
    // of its assumptions, is refused at construction
    let one = Value::Exact(qi(1));
    if Extraction::new(one.clone(), "CERTIFIED_LIMIT", &ASSUMPTIONS, vec![]).is_err() {
        refused += 1;
    }
    if Extraction::new(one.clone(), STATUS, &[], vec![]).is_err() {
        refused += 1;
    }
    // the assumptions are fixed, not the caller's prose
    if Extraction::new(one, STATUS, &["This is a certified continuum limit"], vec![]).is_err() {
        refused += 1;
    }
    // provenance is not free text: an empty record, another method, another script, or values
    // the apex was not computed from are each refused
    let good = neville_at_zero(&[4, 8], &exact_vals(vec![qi(2) + q(5, 16), qi(2) + q(5, 64)]), 2)?;
    for (k, v) in [
        ("method", Prov::Text("not_neville".into())),
        ("script", Prov::Text("fabricated.py".into())),
        ("values", Prov::Values(exact_vals(vec![qi(999), qi(999)]))),
    ] {
        let forged: Provenance =
            good.provenance().iter().map(|(key, old)| (key.clone(), if key == k { v.clone() } else { old.clone() })).collect();
        if Extraction::new(good.value().clone(), STATUS, &ASSUMPTIONS, forged).is_err() {
            refused += 1;
        }
    }
    if Extraction::new(good.value().clone(), STATUS, &ASSUMPTIONS, vec![]).is_err() {
        refused += 1;
    }

    let counts: BTreeMap<String, J> = [
        ("exact_recoveries", exact_ok),
        ("interval_cases_sound", sound),
        ("corner_checks", corners),
        ("labelled_extractions", tagged),
        ("refused_claims", refused),
    ]
    .iter()
    .map(|(k, v)| (k.to_string(), J::from(*v)))
    .collect();
    let mismatches: Vec<J> = counts
        .iter()
        .filter(|(k, v)| expected.get(*k) != Some(v))
        .map(|(k, v)| {
            crate::jobj! { "count" => k, "expected" => expected.get(k).cloned().unwrap_or(J::Null), "got" => v.clone() }
        })
        .collect();
    let mut res = crate::jobj! {
        "ok" => mismatches.is_empty(), "mismatches" => J::Arr(mismatches), "label" => LABEL, "bound" => BOUND,
        "extraction_status" => STATUS,
    };
    for (k, v) in counts {
        res.set(&k, v);
    }
    Ok(res)
}

/// Print the report and the verdict; return the exit code.
pub fn main() -> i32 {
    let res = match run_checks(&expected()) {
        Ok(r) => r,
        Err(e) => {
            eprintln!("error: {e}");
            return 1;
        }
    };
    println!("{}", res.dumps(None, true));
    let ok = res["ok"] == J::Bool(true);
    println!("{}", if ok { "PASS" } else { "FAIL" });
    if ok {
        0
    } else {
        1
    }
}
