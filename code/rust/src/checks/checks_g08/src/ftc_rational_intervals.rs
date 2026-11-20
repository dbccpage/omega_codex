//! Exact rational interval arithmetic and enclosures with written bounds.
//!
//! Port of the repository's rational interval library, itself a port of
//! atlas/finite_to_continuum/code/interval_calculus.py with two defects fixed:
//!  1. `ln1p_alternating` with order 1 returned [0, 0] for ln(1 + u), u in (0, 1): a false
//!     enclosure. Orders below 2 are refused.
//!  2. For -1 < u < 0 the legacy series branch used the partial sum as the lower end, which
//!     there is an upper bound. The atanh series z = u / (u + 2) has terms of one sign, so for
//!     z < 0 the partial sum is the upper bound and partial sum minus the tail bound is the
//!     lower bound; both are ordered by sign here.
//! Every other formula is kept: Heron square roots, Taylor exponential with a geometric
//! remainder, atanh logarithm with range reduction by powers of two, Machin's formula for pi
//! with alternating-series bounds.
//!
//! Each enclosure rests on the bound written next to its function. The check binaries test
//! these enclosures against independent exact facts at listed points; that is a test at those
//! points, not a proof of the written bounds. All scalars are `BigRational`; there is no
//! floating point, so the earlier refusal of float and bool scalars has no counterpart here.

use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{One, Signed, Zero};

pub type Q = BigRational;

pub fn q(n: i64, d: i64) -> Q {
    Q::new(BigInt::from(n), BigInt::from(d))
}

pub fn qi(n: i64) -> Q {
    Q::from_integer(BigInt::from(n))
}

/// Parse an exact scalar: an integer, `a/b`, or a decimal with an optional exponent.
pub fn parse_exact(text: &str) -> Result<Q, String> {
    let bad = || format!("not an exact number: {text:?}");
    let t = text.trim();
    if let Some((a, b)) = t.split_once('/') {
        let n: BigInt = a.parse().map_err(|_| bad())?;
        let d: BigInt = b.parse().map_err(|_| bad())?;
        if d.is_zero() || b.starts_with(['+', '-']) {
            return Err(bad());
        }
        return Ok(Q::new(n, d));
    }
    let (mantissa, exp) = match t.split_once(['e', 'E']) {
        Some((m, e)) => (m, e.parse::<i32>().map_err(|_| bad())?),
        None => (t, 0),
    };
    let (sign, body) = match mantissa.strip_prefix('-') {
        Some(rest) => (-1, rest),
        None => (1, mantissa.strip_prefix('+').unwrap_or(mantissa)),
    };
    let (whole, frac) = body.split_once('.').unwrap_or((body, ""));
    if (whole.is_empty() && frac.is_empty()) || !whole.chars().chain(frac.chars()).all(|c| c.is_ascii_digit()) {
        return Err(bad());
    }
    let digits: BigInt = format!("{whole}{frac}").parse().map_err(|_| bad())?;
    let mut value = Q::new(digits * sign, num_traits::pow(BigInt::from(10), frac.len()));
    let scale = Q::from_integer(num_traits::pow(BigInt::from(10), exp.unsigned_abs() as usize));
    if exp >= 0 {
        value *= scale;
    } else {
        value /= scale;
    }
    Ok(value)
}

/// Closed rational interval [lo, hi] with lo <= hi. Fields are read-only.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Interval {
    lo: Q,
    hi: Q,
}

fn min4(p: [Q; 4]) -> (Q, Q) {
    let lo = p.iter().min().unwrap().clone();
    let hi = p.iter().max().unwrap().clone();
    (lo, hi)
}

impl Interval {
    pub fn new(lo: Q, hi: Q) -> Result<Interval, String> {
        if lo > hi {
            return Err(format!("lower bound {lo} exceeds upper bound {hi}"));
        }
        Ok(Interval { lo, hi })
    }
    pub fn point(x: Q) -> Interval {
        Interval { lo: x.clone(), hi: x }
    }
    pub fn lo(&self) -> &Q {
        &self.lo
    }
    pub fn hi(&self) -> &Q {
        &self.hi
    }
    pub fn width(&self) -> Q {
        &self.hi - &self.lo
    }
    pub fn midpoint(&self) -> Q {
        (&self.lo + &self.hi) / qi(2)
    }
    pub fn contains(&self, x: &Q) -> bool {
        &self.lo <= x && x <= &self.hi
    }
    pub fn contains_interval(&self, other: &Interval) -> bool {
        self.lo <= other.lo && other.hi <= self.hi
    }
    pub fn intersects(&self, other: &Interval) -> bool {
        !(self.hi < other.lo || other.hi < self.lo)
    }
    pub fn intersect(&self, other: &Interval) -> Result<Interval, String> {
        if !self.intersects(other) {
            return Err(format!("{self:?} and {other:?} are disjoint"));
        }
        Interval::new(self.lo.clone().max(other.lo.clone()), self.hi.clone().min(other.hi.clone()))
    }
    pub fn neg(&self) -> Interval {
        Interval { lo: -&self.hi, hi: -&self.lo }
    }
    pub fn add(&self, o: &Interval) -> Interval {
        Interval { lo: &self.lo + &o.lo, hi: &self.hi + &o.hi }
    }
    pub fn sub(&self, o: &Interval) -> Interval {
        Interval { lo: &self.lo - &o.hi, hi: &self.hi - &o.lo }
    }
    pub fn mul(&self, o: &Interval) -> Interval {
        let (lo, hi) = min4([&self.lo * &o.lo, &self.lo * &o.hi, &self.hi * &o.lo, &self.hi * &o.hi]);
        Interval { lo, hi }
    }
    /// Refused when the divisor contains zero.
    pub fn div(&self, o: &Interval) -> Result<Interval, String> {
        if !o.lo.is_positive() && !o.hi.is_negative() {
            return Err(format!("division by an interval containing zero: {o:?}"));
        }
        let (lo, hi) = min4([&self.lo / &o.lo, &self.lo / &o.hi, &self.hi / &o.lo, &self.hi / &o.hi]);
        Ok(Interval { lo, hi })
    }
    pub fn pow(&self, n: i32) -> Result<Interval, String> {
        if n == 0 {
            return Ok(Interval::point(Q::one()));
        }
        if n < 0 {
            return Interval::point(Q::one()).div(&self.pow(-n)?);
        }
        let a = num_traits::pow(self.lo.clone(), n as usize);
        let b = num_traits::pow(self.hi.clone(), n as usize);
        if n % 2 == 1 {
            return Ok(Interval { lo: a, hi: b });
        }
        if !self.lo.is_positive() && !self.hi.is_negative() {
            return Ok(Interval { lo: Q::zero(), hi: a.max(b) });
        }
        Ok(Interval { lo: a.clone().min(b.clone()), hi: a.max(b) })
    }
}

pub const BITS: usize = 160;

/// Widen [lo, hi] to the grid 2^-BITS (floor of lo, ceiling of hi). The result contains the
/// input; it keeps numerators from growing without bound.
pub fn round_out(lo: &Q, hi: &Q) -> (Q, Q) {
    let scale = Q::from_integer(BigInt::one() << BITS);
    ((lo * &scale).floor() / &scale, (hi * &scale).ceil() / &scale)
}

/// [v / y, y] with y the Heron iterate from y0 = max(1, v) >= sqrt v.
///
/// Written bound: y_{k+1}^2 - v = (y_k - v / y_k)^2 / 4 >= 0, so y >= sqrt v and
/// v / y <= sqrt v. Each iterate is rounded up to the grid, which keeps y >= sqrt v.
pub fn sqrt_point(v: &Q, steps: usize) -> Result<(Q, Q), String> {
    if v.is_negative() {
        return Err("negative radicand".into());
    }
    if v.is_zero() || v.is_one() {
        return Ok((v.clone(), v.clone()));
    }
    let mut y = Q::one().max(v.clone());
    for _ in 0..steps {
        if &y * &y == *v {
            return Ok((y.clone(), y));
        }
        y = round_out(&y, &((&y + v / &y) / qi(2))).1; // rounding up keeps y >= sqrt v
    }
    let other = v / &y;
    Ok(round_out(&other.clone().min(y.clone()), &other.max(y)))
}

pub fn sqrt_interval(x: &Interval, steps: usize) -> Result<Interval, String> {
    if x.lo.is_negative() {
        return Err("square root of an interval with negative values".into());
    }
    Interval::new(sqrt_point(&x.lo, steps)?.0, sqrt_point(&x.hi, steps)?.1)
}

/// Taylor sum S_N(x) <= e^x <= S_N(x) + R for x > 0, with R = t_{N+1} (N+2)/(N+2-x) when
/// x < N+2 (geometric tail), else R = t_{N+1} 3^ceil(x). For x < 0, e^x = 1 / e^-x.
pub fn exp_point(x: &Q, order: usize) -> Result<(Q, Q), String> {
    if order < 1 {
        return Err("order must be >= 1".into());
    }
    if x.is_zero() {
        return Ok((Q::one(), Q::one()));
    }
    if x.is_negative() {
        let (lo, hi) = exp_point(&-x, order)?;
        return Ok(round_out(&hi.recip(), &lo.recip()));
    }
    let (mut term, mut total) = (Q::one(), Q::one());
    for k in 1..=order {
        term = term * x / qi(k as i64);
        total += &term;
    }
    let nxt = &term * x / qi(order as i64 + 1);
    let gap = qi(order as i64 + 2) - x;
    let rem = if gap.is_positive() {
        nxt * qi(order as i64 + 2) / gap
    } else {
        let ceil_x = x.ceil().to_integer();
        let e: usize = ceil_x.try_into().map_err(|_| "exponent too large".to_string())?;
        nxt * Q::from_integer(num_traits::pow(BigInt::from(3), e))
    };
    Ok(round_out(&total, &(&total + rem)))
}

pub fn exp_interval(x: &Interval, order: usize) -> Result<Interval, String> {
    Interval::new(exp_point(&x.lo, order)?.0, exp_point(&x.hi, order)?.1)
}

/// ln y = 2 sum_{k>=0} z^(2k+1)/(2k+1), z = (y-1)/(y+1), y > 0, |z| < 1.
///
/// Written bound: truncation after `order` terms leaves a tail of the sign of z with absolute
/// value at most 2 |z|^(2M+1) / ((2M+1)(1 - z^2)).
fn atanh_log(y: &Q, order: usize) -> (Q, Q) {
    let z = (y - Q::one()) / (y + Q::one());
    let z2 = &z * &z;
    let (mut cur, mut partial) = (z.clone(), Q::zero());
    for k in 0..order {
        partial += &cur / qi(2 * k as i64 + 1);
        cur *= &z2;
    }
    let a = qi(2) * partial;
    let tail = qi(2) * (cur.abs() / qi(2 * order as i64 + 1)) / (Q::one() - z2);
    if !z.is_negative() {
        (a.clone(), a + tail)
    } else {
        (&a - tail, a)
    }
}

/// ln(1 + u) for u > -1.
///
/// For 0 < u < 1 the alternating series brackets the value between consecutive partial sums
/// (Leibniz); at least two terms are required (fix of legacy defect 1). Other u use the atanh
/// series with the sign-aware tail (fix of legacy defect 2).
pub fn ln1p_alternating(u: &Q, order: usize) -> Result<(Q, Q), String> {
    if order < 2 {
        return Err("order must be >= 2 (order 1 gave the false enclosure [0, 0])".into());
    }
    if *u <= -Q::one() {
        return Err("u must exceed -1".into());
    }
    if u.is_zero() {
        return Ok((Q::zero(), Q::zero()));
    }
    if u.is_positive() && *u < Q::one() {
        let m = order / 2 * 2;
        let mut cur = Q::one();
        let mut even = Q::zero();
        let mut odd = Q::zero();
        for k in 1..=m {
            cur *= u;
            let term = &cur / qi(k as i64) * qi(if k % 2 == 1 { 1 } else { -1 });
            if k < m {
                odd += &term;
            }
            even += term;
        }
        return Ok(round_out(&even.clone().min(odd.clone()), &even.max(odd)));
    }
    let (lo, hi) = atanh_log(&(Q::one() + u), order);
    Ok(round_out(&lo, &hi))
}

pub fn ln1p_interval(u: &Interval, order: usize) -> Result<Interval, String> {
    Interval::new(ln1p_alternating(&u.lo, order)?.0, ln1p_alternating(&u.hi, order)?.1)
}

/// ln x for x > 0: x = 2^k c with c in [1, 2), ln x = k ln 2 + ln c, both by atanh.
pub fn ln_point(x: &Q, order: usize) -> Result<(Q, Q), String> {
    if order < 1 {
        return Err("order must be >= 1".into());
    }
    if !x.is_positive() {
        return Err("logarithm needs x > 0".into());
    }
    if x.is_one() {
        return Ok((Q::zero(), Q::zero()));
    }
    if *x < Q::one() {
        let (lo, hi) = ln_point(&x.recip(), order)?;
        return Ok(round_out(&-hi, &-lo));
    }
    let (mut k, mut c) = (0i64, x.clone());
    while c >= qi(2) {
        c /= qi(2);
        k += 1;
    }
    let (clo, chi) = if c.is_one() { (Q::zero(), Q::zero()) } else { atanh_log(&c, order) };
    let (tlo, thi) = atanh_log(&qi(2), order);
    Ok(round_out(&(qi(k) * tlo + clo), &(qi(k) * thi + chi)))
}

pub fn ln_interval(x: &Interval, order: usize) -> Result<Interval, String> {
    if !x.lo.is_positive() {
        return Err("logarithm needs a positive lower bound".into());
    }
    Interval::new(ln_point(&x.lo, order)?.0, ln_point(&x.hi, order)?.1)
}

/// Machin: pi = 16 arctan(1/5) - 4 arctan(1/239); for 0 < x < 1 the partial sums
/// S_{2m-1} < arctan x < S_{2m} of the alternating series bracket the value.
pub fn pi_interval(terms: usize) -> Result<Interval, String> {
    if terms < 1 {
        return Err("terms must be >= 1".into());
    }
    let arctan_bounds = |x: Q| -> (Q, Q) {
        let x2 = &x * &x;
        let (mut cur, mut total) = (x, Q::zero());
        let mut last_two = (Q::zero(), Q::zero());
        for k in 0..2 * terms {
            let term = &cur / qi(2 * k as i64 + 1);
            if k % 2 == 0 {
                total += term;
            } else {
                total -= term;
            }
            last_two = (last_two.1, total.clone());
            cur *= &x2;
        }
        (last_two.0.clone().min(last_two.1.clone()), last_two.0.max(last_two.1))
    };
    let (lo1, hi1) = arctan_bounds(q(1, 5));
    let (lo2, hi2) = arctan_bounds(q(1, 239));
    Interval::new(qi(4) * (qi(4) * lo1 - hi2), qi(4) * (qi(4) * hi1 - lo2))
}

pub const EXP_ORDER: usize = 20;
pub const LN_ORDER: usize = 25;
pub const LN1P_ORDER: usize = 30;
pub const SQRT_STEPS: usize = 20;

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parse_exact_reads_integers_fractions_and_decimals() {
        assert_eq!(parse_exact("7").unwrap(), qi(7));
        assert_eq!(parse_exact("-3/6").unwrap(), q(-1, 2));
        assert_eq!(parse_exact("3.25").unwrap(), q(13, 4));
        assert_eq!(parse_exact("1.5e2").unwrap(), qi(150));
        assert_eq!(parse_exact("25e-1").unwrap(), q(5, 2));
        for bad in ["", ".", "1/0", "nan", "1.2.3", "0x10", "1/-2"] {
            assert!(parse_exact(bad).is_err(), "{bad}");
        }
    }

    #[test]
    fn interval_refuses_swapped_bounds_and_division_through_zero() {
        assert!(Interval::new(qi(2), qi(1)).is_err());
        let x = Interval::new(qi(1), qi(2)).unwrap();
        assert!(x.div(&Interval::new(qi(-1), qi(1)).unwrap()).is_err());
        assert_eq!(x.pow(2).unwrap(), Interval::new(qi(1), qi(4)).unwrap());
        assert_eq!(Interval::new(qi(-2), qi(1)).unwrap().pow(2).unwrap(), Interval::new(qi(0), qi(4)).unwrap());
    }

    #[test]
    fn square_roots_are_bracketed_within_the_grid() {
        for v in [q(9, 4), qi(2), q(1, 3)] {
            let (lo, hi) = sqrt_point(&v, 15).unwrap();
            assert!(&lo * &lo <= v && v <= &hi * &hi && lo <= hi, "{v}");
            assert!(&hi - &lo < Q::new(1.into(), BigInt::one() << 150usize), "{v}");
        }
        assert_eq!(sqrt_point(&qi(1), 15).unwrap(), (qi(1), qi(1)));
        assert!(sqrt_point(&qi(-1), 15).is_err());
    }
}
