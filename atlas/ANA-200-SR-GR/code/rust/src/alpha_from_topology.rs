//! Exact-interval re-derivation of the archived script `42_alpha_from_topology.py`
//! (anomalon_archive row 3c19f4d9-45f1-47c2-8d0a-642c428690f3, copied verbatim to
//! `code/python/42_alpha_from_topology.py`).
//!
//! AuthorityEffect: None. The script's alpha conjecture was retired by Jeremy's
//! November 2026 audit and stays quarantined. This module only evaluates the
//! three expressions the archive names, with exact rational bounds on pi and no
//! floating point anywhere:
//!
//! * `D = 1 - 9/pi^2` (the script's "transport deficit", `1 - (3/pi)^2`),
//! * `4 pi / D` (the script's "inverse coupling bound"),
//! * `4 pi^3 + pi^2 + pi` (Appendix A.4 of the constraint-closure paper).
//!
//! Each value is returned as a closed rational interval `[lo, hi]` that contains
//! the real value. The only external number is the CODATA 2022 value of the
//! inverse fine-structure constant, used solely to show that neither interval
//! contains it.
//!
//! Pi comes from Machin's formula `pi = 16 atan(1/5) - 4 atan(1/239)`. For
//! `0 < x < 1` the Taylor series of `atan x` alternates with terms decreasing in
//! size, so two consecutive partial sums bracket `atan x`.

use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{One, Signed, Zero};

/// A closed interval of rationals, `lo <= hi`, holding a real number.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Interval {
    pub lo: BigRational,
    pub hi: BigRational,
}

impl Interval {
    pub fn contains(&self, q: &BigRational) -> bool {
        &self.lo <= q && q <= &self.hi
    }

    pub fn width(&self) -> BigRational {
        &self.hi - &self.lo
    }

    /// True when the whole interval lies outside `[centre - radius, centre + radius]`.
    pub fn excludes_ball(&self, centre: &BigRational, radius: &BigRational) -> bool {
        self.lo > centre + radius || self.hi < centre - radius
    }
}

fn rat(n: i64, d: i64) -> BigRational {
    BigRational::new(BigInt::from(n), BigInt::from(d))
}

/// Consecutive partial sums `S_n`, `S_{n+1}` of `atan(1/k)`; their min and max
/// bracket `atan(1/k)` for any integer `k >= 2`.
fn atan_inv_bounds(k: i64, terms: usize) -> Interval {
    assert!(k >= 2 && terms >= 1);
    let x = rat(1, k);
    let x2 = &x * &x;
    let mut power = x.clone();
    let mut sum = BigRational::zero();
    let mut prev = BigRational::zero();
    for n in 0..=terms {
        prev = sum.clone();
        let term = &power / BigRational::from_integer(BigInt::from(2 * n as i64 + 1));
        if n % 2 == 0 {
            sum += term;
        } else {
            sum -= term;
        }
        power *= &x2;
    }
    if prev <= sum {
        Interval { lo: prev, hi: sum }
    } else {
        Interval { lo: sum, hi: prev }
    }
}

/// Rational bounds on pi from Machin's formula with `terms` series terms.
pub fn pi_interval(terms: usize) -> Interval {
    let a = atan_inv_bounds(5, terms);
    let b = atan_inv_bounds(239, terms);
    let sixteen = rat(16, 1);
    let four = rat(4, 1);
    Interval {
        lo: &sixteen * &a.lo - &four * &b.hi,
        hi: &sixteen * &a.hi - &four * &b.lo,
    }
}

/// `D = 1 - 9/pi^2`. Decreasing in 1/pi, so increasing in pi.
pub fn deficit(pi: &Interval) -> Interval {
    let one = BigRational::one();
    let nine = rat(9, 1);
    Interval {
        lo: &one - &nine / (&pi.lo * &pi.lo),
        hi: &one - &nine / (&pi.hi * &pi.hi),
    }
}

/// `4 pi / D`, valid because `D > 0` is checked here (pi > 3).
pub fn four_pi_over_deficit(pi: &Interval) -> Interval {
    let d = deficit(pi);
    assert!(d.lo.is_positive(), "D must be bounded away from zero");
    let four = rat(4, 1);
    Interval {
        lo: &four * &pi.lo / &d.hi,
        hi: &four * &pi.hi / &d.lo,
    }
}

/// `4 pi^3 + pi^2 + pi`, increasing for pi > 0.
pub fn appendix_a4(pi: &Interval) -> Interval {
    let f = |p: &BigRational| {
        let p2 = p * p;
        let p3 = &p2 * p;
        rat(4, 1) * p3 + p2 + p
    };
    assert!(pi.lo.is_positive());
    Interval { lo: f(&pi.lo), hi: f(&pi.hi) }
}

/// CODATA 2022 inverse fine-structure constant 137.035999177(21), as
/// (centre, one standard uncertainty). External input; used only for the
/// exclusion checks below.
pub fn codata_2022_alpha_inverse() -> (BigRational, BigRational) {
    (
        BigRational::new(BigInt::from(137_035_999_177_i64), BigInt::from(1_000_000_000_i64)),
        BigRational::new(BigInt::from(21), BigInt::from(1_000_000_000_i64)),
    )
}

/// Decimal string of `q` with `places` digits after the point, rounded toward
/// minus infinity (`round_up = false`) or plus infinity (`round_up = true`).
pub fn to_decimal(q: &BigRational, places: u32, round_up: bool) -> String {
    let scale = BigInt::from(10).pow(places);
    let scaled = q * BigRational::from_integer(scale.clone());
    let n = if round_up { scaled.ceil() } else { scaled.floor() }.to_integer();
    let neg = n.is_negative();
    let digits = n.abs().to_string();
    let width = places as usize + 1;
    let padded = if digits.len() < width {
        format!("{}{}", "0".repeat(width - digits.len()), digits)
    } else {
        digits
    };
    let (int_part, frac_part) = padded.split_at(padded.len() - places as usize);
    format!("{}{}.{}", if neg { "-" } else { "" }, int_part, frac_part)
}

/// One row of the report: name and outward-rounded decimal bounds.
pub fn report(terms: usize, places: u32) -> Vec<(&'static str, String, String)> {
    let pi = pi_interval(terms);
    let rows = [
        ("pi", pi.clone()),
        ("D = 1 - 9/pi^2", deficit(&pi)),
        ("4 pi / D", four_pi_over_deficit(&pi)),
        ("4 pi^3 + pi^2 + pi", appendix_a4(&pi)),
    ];
    rows.into_iter()
        .map(|(name, iv)| (name, to_decimal(&iv.lo, places, false), to_decimal(&iv.hi, places, true)))
        .collect()
}
