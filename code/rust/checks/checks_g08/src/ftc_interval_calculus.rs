//! Rational interval calculus: checks of the enclosures against independent exact facts.
//!
//! What is computed (exact rationals throughout).
//!  1. pi. The Machin enclosure for 2..12 series terms lies inside the Archimedes bracket
//!     223/71 < pi < 22/7, meets the reference bracket of width 10^-30 given by the published
//!     decimal digits of pi (an independent value, so a shifted or wrong pi fails), and all
//!     eleven enclosures meet pairwise; the 10-term width is below 10^-14.
//!  2. Round trips. For 17 rationals x in [-4, 4]: ln(exp([x])) contains x. For 15 positive
//!     rationals y: exp(ln([y])) contains y and sqrt([y])^2 contains y. For 9 values u in
//!     (-1, 1): exp(ln1p([u])) contains 1 + u, and the alternating and atanh routes to
//!     ln(1 + u) meet. On [-1/2, 1/2] the ln1p enclosure has its lower end below ln(1/2).
//!  3. Host amplitudes: a = 3/pi and 9/pi^2, with the deficits 1 - a^2 and 1 - (9/pi^2)^2,
//!     checked against the reference digits of pi. These are HOST_VALUE enclosures: intervals
//!     for numbers of the continuum host, not outputs of a finite cochain.
//!
//! Negative cases, each must be refused:
//!  - `ln1p_alternating` with order 1 is an error;
//!  - an exponential with its remainder dropped fails the round trip on some x > 0;
//!  - a pi enclosure shifted by 10^-6 leaves the Archimedes bracket or misses another member.
//! The fourth negative case of the earlier version (float and bool scalars are refused) is
//! not carried: the scalar type here is an exact rational and has no such values.
//!
//! Bound: the listed sample points and series orders only. A pass shows the enclosures at
//! these points and orders contain the exact values named. It does not show soundness at
//! other points or orders, any physical meaning of 3/pi, or that pi is an output of a finite
//! cochain.

use crate::ftc_rational_intervals as ri;
use crate::pyjson::J;
use ri::{q, qi, Interval, Q};
use std::collections::BTreeMap;

pub const LABEL: &str = "FINITE_COMPUTATION";
pub const BOUND: &str = "points listed in the module docstring; series orders 20 (exp), 25 (ln), 30 (ln1p)";

pub fn xs() -> Vec<Q> {
    (-8..9).map(|k| q(k, 2)).collect()
}

pub fn ys() -> Vec<Q> {
    [(1, 7), (1, 3), (1, 2), (2, 3), (9, 10), (1, 1), (11, 10), (3, 2), (2, 1), (5, 2), (3, 1), (7, 1), (10, 1), (100, 1), (1, 1000)]
        .iter()
        .map(|(n, d)| q(*n, *d))
        .collect()
}

pub fn us() -> Vec<Q> {
    [(-9, 10), (-1, 2), (-1, 3), (-1, 10), (1, 10), (1, 3), (1, 2), (2, 3), (9, 10)].iter().map(|(n, d)| q(*n, *d)).collect()
}

/// Independent reference: the first 31 significant digits of pi (published decimal
/// expansion), as a rational bracket of width 10^-30. Not computed by this repository.
pub fn pi_ref() -> Interval {
    Interval::new(
        ri::parse_exact("3.141592653589793238462643383279").unwrap(),
        ri::parse_exact("3.141592653589793238462643383280").unwrap(),
    )
    .unwrap()
}

pub fn expected() -> BTreeMap<String, J> {
    let mut e = BTreeMap::new();
    for (k, v) in [
        ("pi_enclosures_in_archimedes_bracket", J::from(11)),
        ("pi_enclosures_meet_reference_digits", J::from(11)),
        ("pi_pairs_meeting", J::from(55)),
        ("pi_width_10_below_1e-14", J::from(true)),
        ("exp_ln_round_trips", J::from(17)),
        ("ln_exp_round_trips", J::from(15)),
        ("sqrt_round_trips", J::from(15)),
        ("ln1p_round_trips", J::from(9)),
        ("ln1p_routes_meeting", J::from(9)),
        ("ln1p_straddling_interval_contains_ln_half", J::from(true)),
        ("host_amplitude_a_meets_3_over_reference_pi", J::from(true)),
        ("host_amplitude_a2d_meets_9_over_reference_pi_squared", J::from(true)),
        ("refused_claims", J::from(3)),
    ] {
        e.insert(k.to_string(), v);
    }
    e
}

type IvFn<'a> = &'a dyn Fn(&Interval) -> Result<Interval, String>;

/// Number of x with ln_fn(exp_fn([x])) containing x.
pub fn round_trip_exp_ln(exp_fn: IvFn, ln_fn: IvFn, xs: &[Q]) -> Result<i64, String> {
    let mut n = 0;
    for x in xs {
        if ln_fn(&exp_fn(&Interval::point(x.clone()))?)?.contains(x) {
            n += 1;
        }
    }
    Ok(n)
}

fn arch() -> Interval {
    Interval::new(q(223, 71), q(22, 7)).unwrap()
}

pub struct PiCensus {
    pub fam: Vec<Interval>,
    pub inside: i64,
    pub meet: i64,
    pub reference: i64,
    pub narrow: bool,
}

pub fn pi_census() -> Result<PiCensus, String> {
    let fam: Vec<Interval> = (2..13).map(ri::pi_interval).collect::<Result<_, _>>()?;
    let inside = fam.iter().filter(|p| arch().contains_interval(p)).count() as i64;
    let mut meet = 0;
    for i in 0..fam.len() {
        for j in i + 1..fam.len() {
            if fam[i].intersects(&fam[j]) {
                meet += 1;
            }
        }
    }
    let pref = pi_ref();
    let reference = fam.iter().filter(|p| p.intersects(&pref)).count() as i64;
    let narrow = ri::pi_interval(10)?.width() < Q::new(1.into(), num_traits::pow(num_bigint::BigInt::from(10), 14));
    Ok(PiCensus { fam, inside, meet, reference, narrow })
}

pub struct Host {
    /// a, deficit, a2d, deficit2d, in that order.
    pub values: Vec<(&'static str, Interval)>,
    pub a_ref: bool,
    pub a2d_ref: bool,
}

pub fn host_amplitudes() -> Result<Host, String> {
    let pi = ri::pi_interval(10)?;
    let one = Interval::point(qi(1));
    let a = Interval::point(qi(3)).div(&pi)?;
    let a2d = Interval::point(qi(9)).div(&pi.mul(&pi))?;
    let pref = pi_ref();
    // checked against the independent reference digits, not against the enclosure of pi used
    let a_ref = a.intersects(&Interval::point(qi(3)).div(&pref)?);
    let a2d_ref = a2d.intersects(&Interval::point(qi(9)).div(&pref.mul(&pref))?);
    let values = vec![
        ("a", a.clone()),
        ("deficit", one.sub(&a.mul(&a))),
        ("a2d", a2d.clone()),
        ("deficit2d", one.sub(&a2d.mul(&a2d))),
    ];
    Ok(Host { values, a_ref, a2d_ref })
}

/// Number of negative cases that were refused (3 when all are).
pub fn negatives(fam: &[Interval]) -> Result<i64, String> {
    let mut refused = 0;
    if ri::ln1p_alternating(&q(1, 2), 1).is_err() {
        refused += 1;
    }
    fn point(v: &Q, order: usize) -> Q {
        if num_traits::Zero::is_zero(v) {
            return qi(1);
        }
        if num_traits::Signed::is_negative(v) {
            return point(&-v, order).recip();
        }
        let (mut term, mut total) = (qi(1), qi(1));
        for k in 1..=order {
            term = term * v / qi(k as i64);
            total += &term;
        }
        total
    }
    let exp_no_remainder = |x: &Interval| Interval::new(point(x.lo(), 20), point(x.hi(), 20));
    let ln = |x: &Interval| ri::ln_interval(x, ri::LN_ORDER);
    if round_trip_exp_ln(&exp_no_remainder, &ln, &xs())? < xs().len() as i64 {
        refused += 1;
    }
    let eps = Q::new(1.into(), num_traits::pow(num_bigint::BigInt::from(10), 6));
    let shifted: Vec<Interval> =
        fam.iter().map(|p| Interval::new(p.lo() + &eps, p.hi() + &eps)).collect::<Result<_, _>>()?;
    if !shifted.iter().all(|p| arch().contains_interval(p))
        || !shifted.iter().all(|s| fam.iter().all(|p| s.intersects(p)))
    {
        refused += 1;
    }
    Ok(refused)
}

pub fn run_checks(expected: &BTreeMap<String, J>) -> Result<J, String> {
    let exp = |x: &Interval| ri::exp_interval(x, ri::EXP_ORDER);
    let ln = |x: &Interval| ri::ln_interval(x, ri::LN_ORDER);
    let ln1p = |x: &Interval| ri::ln1p_interval(x, ri::LN1P_ORDER);
    let pt = |x: &Q| Interval::point(x.clone());
    let census = pi_census()?;
    let mut counts: BTreeMap<String, J> = BTreeMap::new();
    let mut put = |k: &str, v: J| {
        counts.insert(k.to_string(), v);
    };
    put("pi_enclosures_in_archimedes_bracket", J::from(census.inside));
    put("pi_pairs_meeting", J::from(census.meet));
    put("pi_enclosures_meet_reference_digits", J::from(census.reference));
    put("pi_width_10_below_1e-14", J::from(census.narrow));
    put("exp_ln_round_trips", J::from(round_trip_exp_ln(&exp, &ln, &xs())?));
    let mut n = 0;
    for y in ys() {
        if exp(&ln(&pt(&y))?)?.contains(&y) {
            n += 1;
        }
    }
    put("ln_exp_round_trips", J::from(n));
    n = 0;
    for y in ys() {
        if ri::sqrt_interval(&pt(&y), ri::SQRT_STEPS)?.pow(2)?.contains(&y) {
            n += 1;
        }
    }
    put("sqrt_round_trips", J::from(n));
    n = 0;
    for u in us() {
        if exp(&ln1p(&pt(&u))?)?.contains(&(qi(1) + &u)) {
            n += 1;
        }
    }
    put("ln1p_round_trips", J::from(n));
    n = 0;
    for u in us() {
        if ln1p(&pt(&u))?.intersects(&ln(&pt(&(qi(1) + &u)))?) {
            n += 1;
        }
    }
    put("ln1p_routes_meeting", J::from(n));
    // legacy defect 2 on an interval: the lower end must lie below ln(1/2); shown by an upper
    // bound of exp at that end not exceeding 1/2 (order 40 keeps the exp width far below the gap)
    let lo = ln1p(&Interval::new(q(-1, 2), q(1, 2))?)?.lo().clone();
    put("ln1p_straddling_interval_contains_ln_half", J::from(ri::exp_point(&lo, 40)?.1 <= q(1, 2)));
    let host = host_amplitudes()?;
    put("host_amplitude_a_meets_3_over_reference_pi", J::from(host.a_ref));
    put("host_amplitude_a2d_meets_9_over_reference_pi_squared", J::from(host.a2d_ref));
    put("refused_claims", J::from(negatives(&census.fam)?));

    let mismatches: Vec<J> = counts
        .iter()
        .filter(|(k, v)| expected.get(*k) != Some(v))
        .map(|(k, v)| {
            crate::jobj! { "count" => k, "expected" => expected.get(k).cloned().unwrap_or(J::Null), "got" => v.clone() }
        })
        .collect();
    let host_values = J::Obj(
        host.values
            .iter()
            .map(|(k, v)| (k.to_string(), J::Arr(vec![J::s(v.lo().to_string()), J::s(v.hi().to_string())])))
            .collect(),
    );
    let mut res = crate::jobj! {
        "ok" => mismatches.is_empty(), "mismatches" => J::Arr(mismatches), "label" => LABEL, "bound" => BOUND,
        "host_values" => host_values, "host_status" => "HOST_VALUE",
    };
    for (k, v) in counts {
        res.set(&k, v);
    }
    Ok(res)
}

/// Print the report (without the long host intervals) and the verdict; return the exit code.
pub fn main() -> i32 {
    let res = match run_checks(&expected()) {
        Ok(r) => r,
        Err(e) => {
            eprintln!("error: {e}");
            return 1;
        }
    };
    let shown = J::Obj(res.as_obj().unwrap().iter().filter(|(k, _)| k != "host_values").cloned().collect());
    println!("{}", shown.dumps(None, true));
    let ok = res["ok"] == J::Bool(true);
    println!("{}", if ok { "PASS" } else { "FAIL" });
    if ok {
        0
    } else {
        1
    }
}
