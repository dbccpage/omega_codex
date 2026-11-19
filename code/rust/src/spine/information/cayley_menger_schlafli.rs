//! DER-15010, DER-15011, and DER-15012. Exact zero-float rational oracle for:
//! - Squared-link Gram / Cayley-Menger normalization and partial-inverse `QuadExt D` (`DER-15010`),
//! - Radical-free rational Schlafli identity in `d = 3, 4` and origin-subdivided regular
//!   tetrahedron Regge stiffness Hessian `K = (1/4) 1 1^T` in radian units (`DER-15011`),
//! - Three distinct refinement readouts in full-turn units (`DER-15012`):
//!   1. Closed-surface metric Gauss-Bonnet (`chi` full turns, error `0`; `2` on tetrahedron),
//!   2. Flat equilateral torus single-face 3-triangle cap (`QuadExt 3`, distortion `<= 8/N`,
//!      apex curvature blowup `(delta / A*)^2 = 4 N^4 / 3`) vs frozen symmetric rational
//!      stereographic northern hemisphere net (`N >= 12`, convex-hull triangulation, full
//!      boundary weight discrepancy in `[1/(4N), 6/N]`, refuting `C / N^2`),
//!   3. Extrinsic Schwarz lantern area divergence (`8N` rational circle sites, `m = N^3` strips,
//!      `N >= 64`, `A_lateral >= N/4`, `A_lateral - 2 pi >= N/8`, vanishing regular-lantern
//!      interior vertex deficits).
//!
//! Lean 4.33.0 core modules mirrored:
//! - `WitnessedDifference.CayleyMengerSchlafli`
//!   (`lean4/WitnessedDifference/CayleyMengerSchlafli.lean`, radian units)
//! - `WitnessedDifference.CurvatureRefinement`
//!   (`lean4/WitnessedDifference/CurvatureRefinement.lean`, full-turn units)
//!
//! Exact `BigInt` / `BigRational` / certified rational-interval arithmetic only; zero floats;
//! 100% checked arithmetic, `try_from` conversions, and bounds-checked slice lookups returning
//! typed [`GeoRefused`] values.

use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{One, Signed, Zero};
use std::collections::{BTreeMap, BTreeSet};

/// Maximum matrix dimension accepted by the checked simplex determinant and inverse helpers.
pub const MAX_SIMPLEX_DIM: usize = 8;
/// Maximum refinement parameter `N` accepted by the hemisphere convex-hull builder.
pub const MAX_HEMI_N: usize = 32;
/// Maximum refinement parameter `N` accepted by the Schwarz lantern strip evaluator.
pub const MAX_LANTERN_N: usize = 256;

/// Typed geometric refusal returned on overflow, bounds failure, split zero-divisor norm,
/// non-positive Gram minor, singular inversion, negative square-root input, or invalid model.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum GeoRefused {
    Overflow {
        op: &'static str,
    },
    IndexOutOfBounds {
        what: &'static str,
        index: usize,
        len: usize,
    },
    DomainBound {
        param: &'static str,
        given: usize,
        min: usize,
        max: usize,
    },
    InvalidTable {
        reason: &'static str,
    },
    ZeroNorm {
        radicand: i64,
    },
    NonPositiveGramMinor {
        dim: usize,
    },
    SingularMatrix {
        dim: usize,
    },
    NegativeSqrtInput,
    InvalidBracket,
    DeterminantPathMismatch,
}

pub type Q = BigRational;

pub fn q_int(n: i64) -> Q {
    Q::from_integer(BigInt::from(n))
}

pub fn q_ratio(num: i64, den: i64) -> Result<Q, GeoRefused> {
    if den == 0 {
        return Err(GeoRefused::InvalidTable {
            reason: "zero rational denominator",
        });
    }
    Ok(Q::new(BigInt::from(num), BigInt::from(den)))
}

pub fn q_from_usize(n: usize) -> Result<Q, GeoRefused> {
    let v = i64::try_from(n).map_err(|_| GeoRefused::Overflow {
        op: "i64::try_from(usize)",
    })?;
    Ok(q_int(v))
}

pub fn ck_add_usize(a: usize, b: usize) -> Result<usize, GeoRefused> {
    a.checked_add(b)
        .ok_or(GeoRefused::Overflow { op: "usize::checked_add" })
}

pub fn ck_sub_usize(a: usize, b: usize) -> Result<usize, GeoRefused> {
    a.checked_sub(b)
        .ok_or(GeoRefused::Overflow { op: "usize::checked_sub" })
}

pub fn ck_mul_usize(a: usize, b: usize) -> Result<usize, GeoRefused> {
    a.checked_mul(b)
        .ok_or(GeoRefused::Overflow { op: "usize::checked_mul" })
}

pub fn ck_i64_from_usize(n: usize) -> Result<i64, GeoRefused> {
    i64::try_from(n).map_err(|_| GeoRefused::Overflow {
        op: "i64::try_from(usize)",
    })
}

pub fn ck_add_i64(a: i64, b: i64) -> Result<i64, GeoRefused> {
    a.checked_add(b)
        .ok_or(GeoRefused::Overflow { op: "i64::checked_add" })
}

pub fn ck_sub_i64(a: i64, b: i64) -> Result<i64, GeoRefused> {
    a.checked_sub(b)
        .ok_or(GeoRefused::Overflow { op: "i64::checked_sub" })
}

pub fn ck_mul_i64(a: i64, b: i64) -> Result<i64, GeoRefused> {
    a.checked_mul(b)
        .ok_or(GeoRefused::Overflow { op: "i64::checked_mul" })
}

fn slice_get<'a, T>(s: &'a [T], idx: usize, what: &'static str) -> Result<&'a T, GeoRefused> {
    s.get(idx).ok_or(GeoRefused::IndexOutOfBounds {
        what,
        index: idx,
        len: s.len(),
    })
}

fn slice_get_mut<'a, T>(
    s: &'a mut [T],
    idx: usize,
    what: &'static str,
) -> Result<&'a mut T, GeoRefused> {
    let len = s.len();
    s.get_mut(idx).ok_or(GeoRefused::IndexOutOfBounds {
        what,
        index: idx,
        len,
    })
}

fn checked_swap<T>(s: &mut [T], i: usize, j: usize, what: &'static str) -> Result<(), GeoRefused> {
    let len = s.len();
    if i >= len {
        return Err(GeoRefused::IndexOutOfBounds { what, index: i, len });
    }
    if j >= len {
        return Err(GeoRefused::IndexOutOfBounds { what, index: j, len });
    }
    s.swap(i, j);
    Ok(())
}

fn mat_get<'a>(m: &'a [Vec<Q>], r: usize, c: usize) -> Result<&'a Q, GeoRefused> {
    let row = slice_get(m, r, "matrix_row")?;
    slice_get(row, c, "matrix_col")
}

fn mat_set(m: &mut [Vec<Q>], r: usize, c: usize, val: Q) -> Result<(), GeoRefused> {
    let row = slice_get_mut(m, r, "matrix_row_mut")?;
    let slot = slice_get_mut(row, c, "matrix_col_mut")?;
    *slot = val;
    Ok(())
}

// ============================================================================
// 1. Certified Rational Interval Arithmetic (Zero Floats)
// ============================================================================

/// Certified closed rational bracket `[lo, hi]` with `lo <= hi`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RatInterval {
    lo: Q,
    hi: Q,
}

impl RatInterval {
    pub fn new(lo: Q, hi: Q) -> Result<Self, GeoRefused> {
        if lo > hi {
            return Err(GeoRefused::InvalidBracket);
        }
        Ok(Self { lo, hi })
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

    pub fn validate(&self) -> Result<(), GeoRefused> {
        if self.lo > self.hi {
            return Err(GeoRefused::InvalidBracket);
        }
        Ok(())
    }

    pub fn exact(x: Q) -> Self {
        Self {
            lo: x.clone(),
            hi: x,
        }
    }

    pub fn add(&self, other: &Self) -> Self {
        Self {
            lo: &self.lo + &other.lo,
            hi: &self.hi + &other.hi,
        }
    }

    pub fn sub(&self, other: &Self) -> Self {
        Self {
            lo: &self.lo - &other.hi,
            hi: &self.hi - &other.lo,
        }
    }

    pub fn scale_nonneg(&self, c: &Q) -> Result<Self, GeoRefused> {
        self.validate()?;
        if c.is_negative() {
            return Err(GeoRefused::InvalidBracket);
        }
        Ok(Self {
            lo: &self.lo * c,
            hi: &self.hi * c,
        })
    }

    pub fn mul_nonneg(&self, other: &Self) -> Result<Self, GeoRefused> {
        self.validate()?;
        other.validate()?;
        if self.lo.is_negative() || other.lo.is_negative() {
            return Err(GeoRefused::InvalidBracket);
        }
        Ok(Self {
            lo: &self.lo * &other.lo,
            hi: &self.hi * &other.hi,
        })
    }

    pub fn div_pos(&self, denom: &Self) -> Result<Self, GeoRefused> {
        self.validate()?;
        denom.validate()?;
        if self.lo.is_negative() || !denom.lo.is_positive() || !denom.hi.is_positive() {
            return Err(GeoRefused::InvalidBracket);
        }
        Ok(Self {
            lo: &self.lo / &denom.hi,
            hi: &self.hi / &denom.lo,
        })
    }

    /// Certified outward dyadic rounding: returns `[lo', hi']` with
    /// `lo' <= self.lo <= self.hi <= hi'` and denominators dividing `2^prec_bits`.
    pub fn round_outward(&self, prec_bits: u32) -> Result<Self, GeoRefused> {
        self.validate()?;
        let shift = usize::try_from(prec_bits).map_err(|_| GeoRefused::Overflow {
            op: "usize::try_from(prec_bits)",
        })?;
        let den = BigInt::one() << shift;
        let lo_num = (self.lo.numer() << shift) / self.lo.denom();
        let lo_floor = if self.lo.numer().is_negative()
            && !((self.lo.numer() << shift) % self.lo.denom()).is_zero()
        {
            lo_num - BigInt::one()
        } else {
            lo_num
        };
        let hi_scaled = self.hi.numer() << shift;
        let hi_div = &hi_scaled / self.hi.denom();
        let hi_rem = &hi_scaled % self.hi.denom();
        let hi_ceil = if !hi_rem.is_zero() && !hi_scaled.is_negative() {
            hi_div + BigInt::one()
        } else {
            hi_div
        };
        RatInterval::new(Q::new(lo_floor, den.clone()), Q::new(hi_ceil, den))
    }
}

/// Exact integer floor square root `floor(sqrt(n))` for `n >= 0` using Newton iteration.
pub fn bigint_isqrt(n: &BigInt) -> Result<BigInt, GeoRefused> {
    if n.is_negative() {
        return Err(GeoRefused::NegativeSqrtInput);
    }
    if n.is_zero() {
        return Ok(BigInt::zero());
    }
    let bits = n.bits();
    let shift = bits
        .checked_add(1)
        .ok_or(GeoRefused::Overflow { op: "bits+1" })?
        / 2;
    let mut x = BigInt::one() << shift;
    loop {
        let next = (&x + n / &x) >> 1usize;
        if next >= x {
            return Ok(x);
        }
        x = next;
    }
}

/// Certified rational square-root bracket `[lo, hi]` with `0 <= lo^2 <= x <= hi^2` and
/// `hi - lo <= 1 / 2^prec_bits` (exact when `x` is a rational square).
pub fn sqrt_interval(x: &Q, prec_bits: u32) -> Result<RatInterval, GeoRefused> {
    if x.is_negative() {
        return Err(GeoRefused::NegativeSqrtInput);
    }
    if x.is_zero() {
        return Ok(RatInterval::exact(Q::zero()));
    }
    let two_bits = prec_bits
        .checked_mul(2)
        .ok_or(GeoRefused::Overflow { op: "2*prec_bits" })?;
    let shift = usize::try_from(two_bits).map_err(|_| GeoRefused::Overflow {
        op: "usize::try_from(2*prec_bits)",
    })?;
    let half_shift = usize::try_from(prec_bits).map_err(|_| GeoRefused::Overflow {
        op: "usize::try_from(prec_bits)",
    })?;
    let p = x.numer();
    let q = x.denom();
    // sqrt(p / q) = sqrt(p * q * 4^k) / (q * 2^k)
    let scaled = (p * q) << shift;
    let root = bigint_isqrt(&scaled)?;
    let den = q << half_shift;
    let lo = Q::new(root.clone(), den.clone());
    let hi = if &root * &root == scaled {
        lo.clone()
    } else {
        Q::new(root + BigInt::one(), den)
    };
    RatInterval::new(lo, hi)
}

/// Certified rational bracket for `arctan(r)` where `0 <= r <= 1/2`, via alternating Taylor series.
/// With `pairs` alternating pairs (`2 * pairs` terms):
/// odd partial sums strictly underestimate `arctan(r)` and even partial sums strictly overestimate it.
pub fn atan_small_interval(r: &Q, pairs: usize) -> Result<RatInterval, GeoRefused> {
    if r.is_negative() || *r > q_ratio(1, 2)? {
        return Err(GeoRefused::InvalidBracket);
    }
    if pairs == 0 || pairs > 64 {
        return Err(GeoRefused::DomainBound {
            param: "atan_pairs",
            given: pairs,
            min: 1,
            max: 64,
        });
    }
    if r.is_zero() {
        return Ok(RatInterval::exact(Q::zero()));
    }
    let r2 = r * r;
    let mut pow = r.clone();
    let mut acc = Q::zero();
    let mut lo = Q::zero();
    let mut hi = Q::zero();
    let total_terms = ck_mul_usize(pairs, 2)?;
    for k in 0..total_terms {
        let two_k = ck_mul_usize(k, 2)?;
        let denom_u = ck_add_usize(two_k, 1)?;
        let denom_q = q_from_usize(denom_u)?;
        let term = &pow / &denom_q;
        if k % 2 == 0 {
            acc += &term;
            hi = acc.clone();
        } else {
            acc -= &term;
            lo = acc.clone();
        }
        pow *= &r2;
    }
    RatInterval::new(lo, hi)
}

/// Certified rational bracket for `arctan(x)` on `[0, 1]` using 3 half-angle reductions
/// `t -> t / (1 + sqrt(1 + t^2))` (shrinking `[0, 1]` into `[0, 0.10]`), followed by
/// alternating Taylor bracketing.
pub fn atan_unit_interval(x: &RatInterval, prec_bits: u32, pairs: usize) -> Result<RatInterval, GeoRefused> {
    if x.lo.is_negative() || x.hi > Q::one() {
        return Err(GeoRefused::InvalidBracket);
    }
    let work_bits = prec_bits.checked_add(12).ok_or(GeoRefused::Overflow {
        op: "prec_bits+12",
    })?;
    let mut cur = x.round_outward(work_bits)?;
    if cur.lo.is_negative() {
        cur.lo = Q::zero();
    }
    if cur.hi > Q::one() {
        cur.hi = Q::one();
    }
    let halvings: usize = 3;
    for _ in 0..halvings {
        let lo_rad = Q::one() + &cur.lo * &cur.lo;
        let lo_sqrt = sqrt_interval(&lo_rad, work_bits)?;
        let next_lo = &cur.lo / &(Q::one() + &lo_sqrt.hi);

        let hi_rad = Q::one() + &cur.hi * &cur.hi;
        let hi_sqrt = sqrt_interval(&hi_rad, work_bits)?;
        let next_hi = &cur.hi / &(Q::one() + &hi_sqrt.lo);

        cur = RatInterval::new(next_lo, next_hi)?.round_outward(work_bits)?;
        if cur.lo.is_negative() {
            cur.lo = Q::zero();
        }
    }
    let a_lo = atan_small_interval(&cur.lo, pairs)?;
    let a_hi = atan_small_interval(&cur.hi, pairs)?;
    let scale = q_int(8); // 2^3
    RatInterval::new(&a_lo.lo * &scale, &a_hi.hi * &scale)?.round_outward(prec_bits)
}

/// Certified rational bracket for `pi` via Machin's identity `pi = 16 atan(1/5) - 4 atan(1/239)`.
pub fn pi_interval(pairs: usize) -> Result<RatInterval, GeoRefused> {
    let a5 = atan_small_interval(&q_ratio(1, 5)?, pairs)?;
    let a239 = atan_small_interval(&q_ratio(1, 239)?, pairs)?;
    let t1 = a5.scale_nonneg(&q_int(16))?;
    let t2 = a239.scale_nonneg(&q_int(4))?;
    Ok(t1.sub(&t2))
}

/// Certified rational bracket for `2 * pi`.
pub fn two_pi_interval(pairs: usize) -> Result<RatInterval, GeoRefused> {
    pi_interval(pairs)?.scale_nonneg(&q_int(2))
}

/// Certified rational bracket for an interior triangle corner angle (in **full-turn units**)
/// opposite squared link `a`, between squared links `b` and `c`, with `positive_branch = true`
/// selecting the lifted upper-half-plane root `y = +sqrt(triYSq) > 0`.
/// Passing `positive_branch = false` implements the negative square-root branch mutation.
pub fn triangle_corner_full_turn_interval(
    a: &Q,
    b: &Q,
    c: &Q,
    positive_branch: bool,
    prec_bits: u32,
    pairs: usize,
) -> Result<RatInterval, GeoRefused> {
    if !a.is_positive() || !b.is_positive() || !c.is_positive() {
        return Err(GeoRefused::InvalidTable {
            reason: "triangle squared link must be positive",
        });
    }
    let x_a = (b + c - a) / q_int(2);
    let y_sq = (q_int(2) * a * b + q_int(2) * b * c + q_int(2) * c * a - a * a - b * b - c * c)
        / q_int(4);
    if !y_sq.is_positive() {
        return Err(GeoRefused::NonPositiveGramMinor { dim: 2 });
    }
    let y = sqrt_interval(&y_sq, prec_bits)?;
    let r = sqrt_interval(&(b * c), prec_bits)?;
    let pi = pi_interval(pairs)?;
    let two_pi = pi.scale_nonneg(&q_int(2))?;

    let rad_interval = if !x_a.is_negative() {
        // Acute or right angle: tan(theta / 2) = y / (r + x_a) in (0, 1]
        let denom = RatInterval::new(&r.lo + &x_a, &r.hi + &x_a)?;
        let t = y.div_pos(&denom)?;
        let clamped_hi = if t.hi > Q::one() { Q::one() } else { t.hi };
        let t_unit = RatInterval::new(t.lo, clamped_hi)?;
        atan_unit_interval(&t_unit, prec_bits, pairs)?.scale_nonneg(&q_int(2))?
    } else {
        // Obtuse angle: theta = pi - 2 * atan(y / (r - x_a)) with -x_a > 0
        let neg_x = -&x_a;
        let denom = RatInterval::new(&r.lo + &neg_x, &r.hi + &neg_x)?;
        let t = y.div_pos(&denom)?;
        let clamped_hi = if t.hi > Q::one() { Q::one() } else { t.hi };
        let t_unit = RatInterval::new(t.lo, clamped_hi)?;
        let supp = atan_unit_interval(&t_unit, prec_bits, pairs)?.scale_nonneg(&q_int(2))?;
        pi.sub(&supp)
    };

    let turn = rad_interval.div_pos(&two_pi)?.round_outward(prec_bits)?;
    if positive_branch {
        Ok(turn)
    } else {
        // Negative square-root branch mutation: flips sign of angle!
        RatInterval::new(-turn.hi, -turn.lo)
    }
}

// ============================================================================
// 2. Partial-Inverse QuadExt D (DER-15010)
// ============================================================================

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct QuadExt {
    pub radicand: i64,
    pub re: Q,
    pub im: Q,
}

impl QuadExt {
    pub fn new(radicand: i64, re: Q, im: Q) -> Self {
        Self { radicand, re, im }
    }

    pub fn of_q(radicand: i64, r: Q) -> Self {
        Self {
            radicand,
            re: r,
            im: Q::zero(),
        }
    }

    pub fn zero(radicand: i64) -> Self {
        Self::of_q(radicand, Q::zero())
    }

    pub fn one(radicand: i64) -> Self {
        Self::of_q(radicand, Q::one())
    }

    pub fn conj(&self) -> Self {
        Self {
            radicand: self.radicand,
            re: self.re.clone(),
            im: -&self.im,
        }
    }

    pub fn norm(&self) -> Q {
        &self.re * &self.re - q_int(self.radicand) * &self.im * &self.im
    }

    pub fn add(&self, other: &Self) -> Result<Self, GeoRefused> {
        if self.radicand != other.radicand {
            return Err(GeoRefused::InvalidTable {
                reason: "mismatched QuadExt radicands",
            });
        }
        Ok(Self {
            radicand: self.radicand,
            re: &self.re + &other.re,
            im: &self.im + &other.im,
        })
    }

    pub fn mul(&self, other: &Self) -> Result<Self, GeoRefused> {
        if self.radicand != other.radicand {
            return Err(GeoRefused::InvalidTable {
                reason: "mismatched QuadExt radicands",
            });
        }
        let d = q_int(self.radicand);
        Ok(Self {
            radicand: self.radicand,
            re: &self.re * &other.re + d * &self.im * &other.im,
            im: &self.re * &other.im + &self.im * &other.re,
        })
    }

    /// Norm-checked partial inversion; refuses zero-norm elements (including `D = 1` split divisors).
    pub fn inv(&self) -> Result<Self, GeoRefused> {
        let n = self.norm();
        if n.is_zero() {
            return Err(GeoRefused::ZeroNorm {
                radicand: self.radicand,
            });
        }
        Ok(Self {
            radicand: self.radicand,
            re: &self.re / &n,
            im: (-&self.im) / &n,
        })
    }
}

/// Checks whether a rational `q >= 0` is the exact square of a rational number.
pub fn is_rational_square(x: &Q) -> Result<bool, GeoRefused> {
    if x.is_negative() {
        return Ok(false);
    }
    let p = x.numer();
    let q = x.denom();
    let sp = bigint_isqrt(p)?;
    let sq = bigint_isqrt(q)?;
    Ok(&sp * &sp == *p && &sq * &sq == *q)
}

/// Returns `true` iff `QuadExt D` contains a solution `x^2 = target` (`target > 0`, non-square in `Q`).
pub fn quad_ext_contains_sqrt(d: i64, target: &Q) -> Result<bool, GeoRefused> {
    if !target.is_positive() {
        return Err(GeoRefused::NegativeSqrtInput);
    }
    if is_rational_square(target)? {
        return Ok(true);
    }
    if d == 0 {
        return Ok(false);
    }
    let ratio = target / q_int(d);
    is_rational_square(&ratio)
}

// ============================================================================
// 3. Squared-Link Gram, Cayley-Menger, Barycentric Gradient, & Schlafli (DER-15010..15011)
// ============================================================================

/// Symmetric zero-diagonal rational squared-link table for a `d`-simplex (`d + 1` vertices).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SqLinkTable {
    dim: usize,
    s: Vec<Vec<Q>>,
}

impl SqLinkTable {
    pub fn dim(&self) -> usize {
        self.dim
    }

    pub fn s(&self) -> &[Vec<Q>] {
        &self.s
    }

    pub fn validate(&self) -> Result<(), GeoRefused> {
        let n = self.s.len();
        if n < 2 || n > ck_add_usize(MAX_SIMPLEX_DIM, 1)? {
            return Err(GeoRefused::DomainBound {
                param: "simplex_vertices",
                given: n,
                min: 2,
                max: MAX_SIMPLEX_DIM + 1,
            });
        }
        if self.dim == 0 || ck_add_usize(self.dim, 1)? != n {
            return Err(GeoRefused::InvalidTable {
                reason: "simplex dimension inconsistent with squared-link matrix size",
            });
        }
        for i in 0..n {
            let row = slice_get(&self.s, i, "sq_table_row")?;
            if row.len() != n {
                return Err(GeoRefused::InvalidTable {
                    reason: "non-square squared-link table",
                });
            }
            if !slice_get(row, i, "sq_table_diag")?.is_zero() {
                return Err(GeoRefused::InvalidTable {
                    reason: "nonzero diagonal in squared-link table",
                });
            }
            for j in (i + 1)..n {
                let sij = mat_get(&self.s, i, j)?;
                let sji = mat_get(&self.s, j, i)?;
                if sij != sji {
                    return Err(GeoRefused::InvalidTable {
                        reason: "asymmetric squared-link table",
                    });
                }
            }
        }
        Ok(())
    }

    pub fn with_dim_checked(dim: usize, s: Vec<Vec<Q>>) -> Result<Self, GeoRefused> {
        let table = Self { dim, s };
        table.validate()?;
        Ok(table)
    }

    pub fn new(s: Vec<Vec<Q>>) -> Result<Self, GeoRefused> {
        let n = s.len();
        if n < 2 || n > ck_add_usize(MAX_SIMPLEX_DIM, 1)? {
            return Err(GeoRefused::DomainBound {
                param: "simplex_vertices",
                given: n,
                min: 2,
                max: MAX_SIMPLEX_DIM + 1,
            });
        }
        Self::with_dim_checked(n - 1, s)
    }

    pub fn from_coords(coords: &[Vec<Q>]) -> Result<Self, GeoRefused> {
        let n = coords.len();
        let mut s = vec![vec![Q::zero(); n]; n];
        for i in 0..n {
            let pi = slice_get(coords, i, "coord_i")?;
            for j in (i + 1)..n {
                let pj = slice_get(coords, j, "coord_j")?;
                if pi.len() != pj.len() {
                    return Err(GeoRefused::InvalidTable {
                        reason: "coordinate dimension mismatch",
                    });
                }
                let mut d2 = Q::zero();
                for k in 0..pi.len() {
                    let diff = slice_get(pi, k, "pi_k")? - slice_get(pj, k, "pj_k")?;
                    d2 += &diff * &diff;
                }
                mat_set(&mut s, i, j, d2.clone())?;
                mat_set(&mut s, j, i, d2)?;
            }
        }
        Self::new(s)
    }

    pub fn gram_matrix(&self) -> Result<Vec<Vec<Q>>, GeoRefused> {
        self.validate()?;
        let d = self.dim;
        let two = q_int(2);
        let mut g = vec![vec![Q::zero(); d]; d];
        for i in 0..d {
            for j in 0..d {
                let val = (mat_get(&self.s, 0, i + 1)? + mat_get(&self.s, 0, j + 1)?
                    - mat_get(&self.s, i + 1, j + 1)?)
                    / &two;
                mat_set(&mut g, i, j, val)?;
            }
        }
        Ok(g)
    }

    pub fn cayley_menger_matrix(&self) -> Result<Vec<Vec<Q>>, GeoRefused> {
        self.validate()?;
        let n = ck_add_usize(self.dim, 1)?;
        let sz = ck_add_usize(n, 1)?;
        let mut cm = vec![vec![Q::zero(); sz]; sz];
        for i in 1..sz {
            mat_set(&mut cm, 0, i, Q::one())?;
            mat_set(&mut cm, i, 0, Q::one())?;
        }
        for i in 0..n {
            for j in 0..n {
                mat_set(&mut cm, i + 1, j + 1, mat_get(&self.s, i, j)?.clone())?;
            }
        }
        Ok(cm)
    }
}

pub fn det_gauss(matrix: &[Vec<Q>]) -> Result<Q, GeoRefused> {
    let n = matrix.len();
    if n > MAX_SIMPLEX_DIM + 2 {
        return Err(GeoRefused::DomainBound {
            param: "matrix_size",
            given: n,
            min: 0,
            max: MAX_SIMPLEX_DIM + 2,
        });
    }
    let mut rows: Vec<Vec<Q>> = matrix.to_vec();
    for r in 0..n {
        if slice_get(&rows, r, "det_row")?.len() != n {
            return Err(GeoRefused::InvalidTable {
                reason: "non-square matrix",
            });
        }
    }
    let mut out = Q::one();
    for col in 0..n {
        let mut piv_opt = None;
        for r in col..n {
            if !mat_get(&rows, r, col)?.is_zero() {
                piv_opt = Some(r);
                break;
            }
        }
        let Some(piv) = piv_opt else {
            return Ok(Q::zero());
        };
        if piv != col {
            checked_swap(&mut rows, col, piv, "det_swap")?;
            out = -out;
        }
        let piv_val = mat_get(&rows, col, col)?.clone();
        out *= &piv_val;
        let pivot_row = slice_get(&rows, col, "pivot_row")?.clone();
        for r in (col + 1)..n {
            let fac = mat_get(&rows, r, col)? / &piv_val;
            if !fac.is_zero() {
                for c in col..n {
                    let updated = mat_get(&rows, r, c)? - &fac * slice_get(&pivot_row, c, "piv_c")?;
                    mat_set(&mut rows, r, c, updated)?;
                }
            }
        }
    }
    Ok(out)
}

fn perm_sign(p: &[usize]) -> Result<i64, GeoRefused> {
    let mut sign = 1i64;
    let mut seen = vec![false; p.len()];
    for i in 0..p.len() {
        if !*slice_get(&seen, i, "seen")? {
            let mut j = i;
            let mut len = 0usize;
            while !*slice_get(&seen, j, "seen")? {
                *slice_get_mut(&mut seen, j, "seen_mut")? = true;
                j = *slice_get(p, j, "perm_j")?;
                len = ck_add_usize(len, 1)?;
            }
            if len % 2 == 0 {
                sign = -sign;
            }
        }
    }
    Ok(sign)
}

fn gen_perms(n: usize, cur: &mut Vec<usize>, out: &mut Vec<Vec<usize>>) {
    if cur.len() == n {
        out.push(cur.clone());
        return;
    }
    for i in 0..n {
        if !cur.contains(&i) {
            cur.push(i);
            gen_perms(n, cur, out);
            cur.pop();
        }
    }
}

pub fn det_leibniz(matrix: &[Vec<Q>]) -> Result<Q, GeoRefused> {
    let n = matrix.len();
    if n > 6 {
        return Err(GeoRefused::DomainBound {
            param: "leibniz_dim",
            given: n,
            min: 0,
            max: 6,
        });
    }
    let mut perms = Vec::new();
    gen_perms(n, &mut Vec::new(), &mut perms);
    let mut total = Q::zero();
    for p in &perms {
        let mut prod = q_int(perm_sign(p)?);
        for i in 0..n {
            let col = *slice_get(p, i, "perm_col")?;
            prod *= mat_get(matrix, i, col)?;
            if prod.is_zero() {
                break;
            }
        }
        total += prod;
    }
    Ok(total)
}

/// Cross-checked exact determinant (Gauss elimination + Leibniz expansion when `n <= 6`).
pub fn det_checked(matrix: &[Vec<Q>]) -> Result<Q, GeoRefused> {
    let g = det_gauss(matrix)?;
    if matrix.len() <= 6 {
        let l = det_leibniz(matrix)?;
        if g != l {
            return Err(GeoRefused::DeterminantPathMismatch);
        }
    }
    Ok(g)
}

/// Checks Sylvester positive-definiteness (all leading principal minors strictly positive).
pub fn leading_minors_checked(g: &[Vec<Q>]) -> Result<Vec<Q>, GeoRefused> {
    let d = g.len();
    let mut minors = Vec::with_capacity(d);
    for k in 1..=d {
        let mut sub = Vec::with_capacity(k);
        for r in 0..k {
            let row = slice_get(g, r, "minor_row")?;
            let slice = row.get(0..k).ok_or(GeoRefused::IndexOutOfBounds {
                what: "minor_col_slice",
                index: k,
                len: row.len(),
            })?;
            sub.push(slice.to_vec());
        }
        let mk = det_checked(&sub)?;
        if !mk.is_positive() {
            return Err(GeoRefused::NonPositiveGramMinor { dim: k });
        }
        minors.push(mk);
    }
    Ok(minors)
}

/// Exact Gauss-Jordan inverse over `BigRational`.
pub fn mat_inv(matrix: &[Vec<Q>]) -> Result<Vec<Vec<Q>>, GeoRefused> {
    let n = matrix.len();
    if n == 0 || n > MAX_SIMPLEX_DIM {
        return Err(GeoRefused::DomainBound {
            param: "inv_dim",
            given: n,
            min: 1,
            max: MAX_SIMPLEX_DIM,
        });
    }
    let mut a = matrix.to_vec();
    let mut inv = vec![vec![Q::zero(); n]; n];
    for i in 0..n {
        if slice_get(&a, i, "inv_row")?.len() != n {
            return Err(GeoRefused::InvalidTable {
                reason: "non-square matrix",
            });
        }
        mat_set(&mut inv, i, i, Q::one())?;
    }
    for col in 0..n {
        let mut piv_opt = None;
        for r in col..n {
            if !mat_get(&a, r, col)?.is_zero() {
                piv_opt = Some(r);
                break;
            }
        }
        let Some(piv) = piv_opt else {
            return Err(GeoRefused::SingularMatrix { dim: n });
        };
        if piv != col {
            checked_swap(&mut a, col, piv, "inv_a_swap")?;
            checked_swap(&mut inv, col, piv, "inv_i_swap")?;
        }
        let pv = mat_get(&a, col, col)?.clone();
        for c in 0..n {
            let va = mat_get(&a, col, c)? / &pv;
            let vi = mat_get(&inv, col, c)? / &pv;
            mat_set(&mut a, col, c, va)?;
            mat_set(&mut inv, col, c, vi)?;
        }
        let piv_a = slice_get(&a, col, "piv_a")?.clone();
        let piv_inv = slice_get(&inv, col, "piv_inv")?.clone();
        for r in 0..n {
            if r == col {
                continue;
            }
            let fac = mat_get(&a, r, col)?.clone();
            if !fac.is_zero() {
                for c in 0..n {
                    let va = mat_get(&a, r, c)? - &fac * slice_get(&piv_a, c, "piv_ac")?;
                    let vi = mat_get(&inv, r, c)? - &fac * slice_get(&piv_inv, c, "piv_invc")?;
                    mat_set(&mut a, r, c, va)?;
                    mat_set(&mut inv, r, c, vi)?;
                }
            }
        }
    }
    Ok(inv)
}

pub fn mat_mul(a: &[Vec<Q>], b: &[Vec<Q>]) -> Result<Vec<Vec<Q>>, GeoRefused> {
    let n = a.len();
    let mut out = vec![vec![Q::zero(); n]; n];
    for i in 0..n {
        for j in 0..n {
            let mut acc = Q::zero();
            for k in 0..n {
                acc += mat_get(a, i, k)? * mat_get(b, k, j)?;
            }
            mat_set(&mut out, i, j, acc)?;
        }
    }
    Ok(out)
}

/// Extend `d x d` matrix `A` to `(d + 1) x (d + 1)` zero-row/col-sum barycentric matrix `B`.
pub fn barycentric_gram(a: &[Vec<Q>]) -> Result<Vec<Vec<Q>>, GeoRefused> {
    let d = a.len();
    let n = ck_add_usize(d, 1)?;
    let mut b = vec![vec![Q::zero(); n]; n];
    let mut total = Q::zero();
    for i in 0..d {
        let mut row_sum = Q::zero();
        for j in 0..d {
            let val = mat_get(a, i, j)?;
            mat_set(&mut b, i + 1, j + 1, val.clone())?;
            row_sum += val;
        }
        mat_set(&mut b, i + 1, 0, -&row_sum)?;
        mat_set(&mut b, 0, i + 1, -&row_sum)?;
        total += row_sum;
    }
    mat_set(&mut b, 0, 0, total)?;
    Ok(b)
}

/// Rational Schlafli audit report for one `(s, ds)` simplex and tangent jet.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SchlafliAudit {
    pub dim: usize,
    pub det_gram: Q,
    pub det_cm: Q,
    pub b_mat: Vec<Vec<Q>>,
    pub db_mat: Vec<Vec<Q>>,
    pub p_upper: Vec<(usize, usize, Q)>,
    pub t_upper: Vec<(usize, usize, Q)>,
    pub t_sum: Q,
    pub all_hinge_jacobi_match: bool,
}

/// Evaluate exact rational Schlafli (`DER-15011`). Set `flip_normal_sign = true` to run
/// Mutation #1 (flipped interior normal sign in `T_{ij}`).
pub fn evaluate_schlafli(
    base: &SqLinkTable,
    jet: &SqLinkTable,
    flip_normal_sign: bool,
) -> Result<SchlafliAudit, GeoRefused> {
    base.validate()?;
    jet.validate()?;
    if base.dim != jet.dim {
        return Err(GeoRefused::InvalidTable {
            reason: "base and tangent jet dimensions differ",
        });
    }
    let d = base.dim;
    let n = ck_add_usize(d, 1)?;
    let g = base.gram_matrix()?;
    let minors = leading_minors_checked(&g)?;
    let det_gram = slice_get(&minors, d - 1, "det_gram")?.clone();
    let det_cm = det_checked(&base.cayley_menger_matrix()?)?;
    let g_inv = mat_inv(&g)?;
    let dg = jet.gram_matrix()?;
    let tmp = mat_mul(&g_inv, &dg)?;
    let prod = mat_mul(&tmp, &g_inv)?;
    let mut dg_inv = vec![vec![Q::zero(); d]; d];
    for i in 0..d {
        for j in 0..d {
            mat_set(&mut dg_inv, i, j, -mat_get(&prod, i, j)?.clone())?;
        }
    }
    let b_mat = barycentric_gram(&g_inv)?;
    let db_mat = barycentric_gram(&dg_inv)?;

    let two = q_int(2);
    let mut p_upper = Vec::new();
    let mut t_upper = Vec::new();
    let mut t_sum = Q::zero();
    let mut all_hinge_jacobi_match = true;

    for i in 0..n {
        for j in (i + 1)..n {
            let bii = mat_get(&b_mat, i, i)?;
            let bjj = mat_get(&b_mat, j, j)?;
            let bij = mat_get(&b_mat, i, j)?;
            let dbii = mat_get(&db_mat, i, i)?;
            let dbjj = mat_get(&db_mat, j, j)?;
            let dbij = mat_get(&db_mat, i, j)?;

            let pij = bii * bjj - bij * bij;
            if !pij.is_positive() {
                return Err(GeoRefused::NonPositiveGramMinor { dim: d });
            }
            let corr = (bij / &two) * (dbii / bii + dbjj / bjj);
            let tij = if flip_normal_sign {
                dbij + corr
            } else {
                dbij - corr
            };
            t_sum += &tij;
            p_upper.push((i, j, pij.clone()));
            t_upper.push((i, j, tij));

            // Verify Jacobi hinge content identity ((d - 2)!)^2 H_{ij}^2 = det(G) * P_{ij}
            if d >= 3 {
                let mut others = Vec::with_capacity(d - 1);
                for v in 0..n {
                    if v != i && v != j {
                        others.push(v);
                    }
                }
                let h_len = others.len();
                let mut h_tab = vec![vec![Q::zero(); h_len]; h_len];
                for a in 0..h_len {
                    for b in 0..h_len {
                        let va = *slice_get(&others, a, "hinge_va")?;
                        let vb = *slice_get(&others, b, "hinge_vb")?;
                        mat_set(&mut h_tab, a, b, mat_get(&base.s, va, vb)?.clone())?;
                    }
                }
                let h_sq = SqLinkTable::new(h_tab)?;
                let h_gram_det = det_checked(&h_sq.gram_matrix()?)?;
                if h_gram_det != &det_gram * &pij {
                    all_hinge_jacobi_match = false;
                }
            }
        }
    }

    Ok(SchlafliAudit {
        dim: d,
        det_gram,
        det_cm,
        b_mat,
        db_mat,
        p_upper,
        t_upper,
        t_sum,
        all_hinge_jacobi_match,
    })
}

/// Exact `4 x 4` stellar Regge squared-link Hessian audit (`DER-15011`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StellarHessianAudit {
    pub hessian: Vec<Vec<Q>>,
    pub gauge_modes: Vec<Vec<Q>>,
    pub gauge_modes_in_kernel: bool,
    pub gauge_modes_rank: usize,
    pub all_2x2_minors_zero: bool,
    pub leading_1x1_minor: Q,
}

pub fn audit_stellar_regge_hessian() -> Result<StellarHessianAudit, GeoRefused> {
    let outer: [[i64; 3]; 4] = [
        [1, 1, 1],
        [1, -1, -1],
        [-1, 1, -1],
        [-1, -1, 1],
    ];
    // Build each sub-tetrahedron sigma_omitted = (origin, v_p, v_q, v_r)
    let sub_tets: [[usize; 3]; 4] = [
        [1, 2, 3], // omits 0
        [0, 2, 3], // omits 1
        [0, 1, 3], // omits 2
        [0, 1, 2], // omits 3
    ];
    // For each internal link i in 0..4 and basis perturbation e_j (j in 0..4), sum T_{link i}
    // across the 3 sub-tetrahedra containing vertex i, then scale by -(2/3).
    let mut hessian = vec![vec![Q::zero(); 4]; 4];
    let scale = q_ratio(-2, 3)?;

    for j in 0..4 {
        let mut t_sums = [Q::zero(), Q::zero(), Q::zero(), Q::zero()];
        for tet_verts in &sub_tets {
            let mut coords = vec![vec![q_int(0), q_int(0), q_int(0)]];
            for &ov in tet_verts {
                let pt = slice_get(&outer, ov, "outer_vert")?;
                coords.push(vec![q_int(pt[0]), q_int(pt[1]), q_int(pt[2])]);
            }
            let base = SqLinkTable::from_coords(&coords)?;
            let mut ds = vec![vec![Q::zero(); 4]; 4];
            for (local_idx, &ov) in tet_verts.iter().enumerate() {
                if ov == j {
                    mat_set(&mut ds, 0, local_idx + 1, Q::one())?;
                    mat_set(&mut ds, local_idx + 1, 0, Q::one())?;
                }
            }
            let jet = SqLinkTable::new(ds)?;
            let audit = evaluate_schlafli(&base, &jet, false)?;
            // Internal link (0, local_idx + 1) is opposite facets {a, b} = {1,2,3} \ {local_idx + 1}
            for (local_idx, &ov) in tet_verts.iter().enumerate() {
                let v_loc = local_idx + 1;
                let (fa, fb) = match v_loc {
                    1 => (2usize, 3usize),
                    2 => (1usize, 3usize),
                    _ => (1usize, 2usize),
                };
                let mut found = None;
                for (u, v, tval) in &audit.t_upper {
                    if *u == fa && *v == fb {
                        found = Some(tval.clone());
                        break;
                    }
                }
                let tval = found.ok_or(GeoRefused::InvalidTable {
                    reason: "missing hinge T entry",
                })?;
                let slot = slice_get_mut(&mut t_sums, ov, "t_sums_ov")?;
                *slot += tval;
            }
        }
        for i in 0..4 {
            let val = &scale * slice_get(&t_sums, i, "t_sums_i")?;
            mat_set(&mut hessian, i, j, val)?;
        }
    }

    // 3 interior-vertex translation gauge modes ds_i = -2 (v_i . e_axis)
    let mut gauge_modes = Vec::with_capacity(3);
    for axis in 0..3 {
        let mut mode = Vec::with_capacity(4);
        for v in &outer {
            let coord = *slice_get(v, axis, "outer_axis")?;
            mode.push(q_int(ck_mul_i64(-2, coord)?));
        }
        gauge_modes.push(mode);
    }

    let mut gauge_modes_in_kernel = true;
    for mode in &gauge_modes {
        for r in 0..4 {
            let mut acc = Q::zero();
            for c in 0..4 {
                acc += mat_get(&hessian, r, c)? * slice_get(mode, c, "mode_c")?;
            }
            if !acc.is_zero() {
                gauge_modes_in_kernel = false;
            }
        }
    }

    // Check 3x3 minor of the 3 gauge modes on components (0, 1, 2) to verify rank 3
    let mut g3 = vec![vec![Q::zero(); 3]; 3];
    for r in 0..3 {
        let m = slice_get(&gauge_modes, r, "gmode")?;
        for c in 0..3 {
            mat_set(&mut g3, r, c, slice_get(m, c, "gmode_c")?.clone())?;
        }
    }
    let gauge_modes_rank = if det_checked(&g3)?.is_zero() { 0 } else { 3 };

    let mut all_2x2_minors_zero = true;
    for r1 in 0..4 {
        for r2 in (r1 + 1)..4 {
            for c1 in 0..4 {
                for c2 in (c1 + 1)..4 {
                    let m2 = mat_get(&hessian, r1, c1)? * mat_get(&hessian, r2, c2)?
                        - mat_get(&hessian, r1, c2)? * mat_get(&hessian, r2, c1)?;
                    if !m2.is_zero() {
                        all_2x2_minors_zero = false;
                    }
                }
            }
        }
    }

    let leading_1x1_minor = mat_get(&hessian, 0, 0)?.clone();
    Ok(StellarHessianAudit {
        hessian,
        gauge_modes,
        gauge_modes_in_kernel,
        gauge_modes_rank,
        all_2x2_minors_zero,
        leading_1x1_minor,
    })
}

/// Result of checking abstract `SchlafliAngleBridge` field equations alongside
/// the additional positive-branch and determinant/factorial normalization laws
/// needed for geometric realization (`DER-15011`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SchlafliBridgeLawsReport {
    pub abstract_bridge_satisfied: bool,
    pub rt_b_positive: bool,
    pub rt_p_positive_and_sq_match: bool,
    pub vol_factor_positive_and_det_match: bool,
    pub geometric_laws_satisfied: bool,
}

fn check_sq_matrix_dim(m: &[Vec<Q>], n: usize, what: &'static str) -> Result<(), GeoRefused> {
    if m.len() != n {
        return Err(GeoRefused::InvalidTable { reason: what });
    }
    for row in m {
        if row.len() != n {
            return Err(GeoRefused::InvalidTable { reason: what });
        }
    }
    Ok(())
}

/// Checks whether a candidate `Q`-valued `SchlafliAngleBridge` tuple satisfies both
/// the abstract `SchlafliAngleBridge` equations (`rtB^2 = B_ii`, `dCos_law`, `chain_rule`,
/// `hinge_law`) and the additional geometric branch and normalization laws
/// (`rtB_i > 0`, `rtP_ij > 0`, `rtP_ij^2 = P_ij`, `volFactor > 0`,
/// `((d - 2)!)^2 * volFactor^2 = det(G)`).
pub fn verify_schlafli_bridge_geometric_laws(
    d: usize,
    b_mat: &[Vec<Q>],
    db_mat: &[Vec<Q>],
    det_g: &Q,
    vol_factor: &Q,
    rt_b: &[Q],
    rt_p: &[Vec<Q>],
    d_cos: &[Vec<Q>],
    d_theta: &[Vec<Q>],
    hinge_content: &[Vec<Q>],
) -> Result<SchlafliBridgeLawsReport, GeoRefused> {
    if d < 2 {
        return Err(GeoRefused::InvalidTable {
            reason: "Schlafli bridge requires dimension d >= 2",
        });
    }
    let n = ck_add_usize(d, 1)?;
    if rt_b.len() != n {
        return Err(GeoRefused::InvalidTable {
            reason: "rt_b vector length mismatch",
        });
    }
    check_sq_matrix_dim(b_mat, n, "b_mat dimension mismatch")?;
    check_sq_matrix_dim(db_mat, n, "db_mat dimension mismatch")?;
    check_sq_matrix_dim(rt_p, n, "rt_p dimension mismatch")?;
    check_sq_matrix_dim(d_cos, n, "d_cos dimension mismatch")?;
    check_sq_matrix_dim(d_theta, n, "d_theta dimension mismatch")?;
    check_sq_matrix_dim(hinge_content, n, "hinge_content dimension mismatch")?;

    let mut abstract_bridge_satisfied = true;
    let mut rt_b_positive = true;
    for i in 0..n {
        let rbi = slice_get(rt_b, i, "rt_b_i")?;
        let bii = mat_get(b_mat, i, i)?;
        if bii.is_zero() || rbi.is_zero() || rbi * rbi != *bii {
            abstract_bridge_satisfied = false;
        }
        if !rbi.is_positive() {
            rt_b_positive = false;
        }
    }

    let two = q_int(2);
    let mut rt_p_positive_and_sq_match = true;
    for i in 0..n {
        for j in 0..n {
            if i == j {
                continue;
            }
            let rbi = slice_get(rt_b, i, "rt_b_i")?;
            let rbj = slice_get(rt_b, j, "rt_b_j")?;
            let rbij = rbi * rbj;
            let rpij = mat_get(rt_p, i, j)?;
            let bii = mat_get(b_mat, i, i)?;
            let bjj = mat_get(b_mat, j, j)?;
            let bij = mat_get(b_mat, i, j)?;
            let dbii = mat_get(db_mat, i, i)?;
            let dbjj = mat_get(db_mat, j, j)?;
            let dbij = mat_get(db_mat, i, j)?;
            let dcos_ij = mat_get(d_cos, i, j)?;
            let dth_ij = mat_get(d_theta, i, j)?;
            let h_ij = mat_get(hinge_content, i, j)?;

            if rbij.is_zero() || bii.is_zero() || bjj.is_zero() || rpij.is_zero() {
                abstract_bridge_satisfied = false;
            } else {
                let expected_dcos =
                    -(dbij / &rbij) + (bij / (&two * &rbij)) * (dbii / bii + dbjj / bjj);
                if *dcos_ij != expected_dcos {
                    abstract_bridge_satisfied = false;
                }
                if -(rpij / &rbij) * dth_ij != *dcos_ij {
                    abstract_bridge_satisfied = false;
                }
            }
            if *h_ij != vol_factor * rpij {
                abstract_bridge_satisfied = false;
            }

            let pij = bii * bjj - bij * bij;
            if !rpij.is_positive() || rpij * rpij != pij {
                rt_p_positive_and_sq_match = false;
            }
        }
    }

    let mut dm2_fact: usize = 1;
    for factor in 2..=(d - 2) {
        dm2_fact = ck_mul_usize(dm2_fact, factor)?;
    }
    let dm2_q = q_from_usize(dm2_fact)?;
    let scaled_vol = &dm2_q * vol_factor;
    let vol_factor_positive_and_det_match =
        vol_factor.is_positive() && &scaled_vol * &scaled_vol == *det_g;
    let geometric_laws_satisfied = abstract_bridge_satisfied
        && rt_b_positive
        && rt_p_positive_and_sq_match
        && vol_factor_positive_and_det_match;

    Ok(SchlafliBridgeLawsReport {
        abstract_bridge_satisfied,
        rt_b_positive,
        rt_p_positive_and_sq_match,
        vol_factor_positive_and_det_match,
        geometric_laws_satisfied,
    })
}

// ============================================================================
// 4. Readout 1 & 2a: Metric Gauss-Bonnet & Flat Equilateral Torus Cap (DER-15012)
// ============================================================================

/// Checks the lifted upper-half-plane complex triangle identity `(x_A + i y)(x_B + i y) = c(-x_C + i y)`.
pub fn verify_lifted_triangle_identity(a: &Q, b: &Q, c: &Q) -> Result<bool, GeoRefused> {
    let x_a = (b + c - a) / q_int(2);
    let x_b = (c + a - b) / q_int(2);
    let x_c = (a + b - c) / q_int(2);
    let y_sq = (q_int(2) * a * b + q_int(2) * b * c + q_int(2) * c * a - a * a - b * b - c * c)
        / q_int(4);
    let re_ok = &x_a * &x_b - &y_sq == -(c * &x_c);
    let im_ok = &x_a + &x_b == *c;
    let norm_a_ok = &x_a * &x_a + &y_sq == b * c;
    let norm_b_ok = &x_b * &x_b + &y_sq == c * a;
    let norm_c_ok = &x_c * &x_c + &y_sq == a * b;
    let triple_re_ok = &x_a * &x_b * &x_c - (&x_a + &x_b + &x_c) * &y_sq == -(a * b * c);
    let triple_im_ok = &x_a * &x_b + &x_b * &x_c + &x_c * &x_a - &y_sq == Q::zero();
    Ok(re_ok && im_ok && norm_a_ok && norm_b_ok && norm_c_ok && triple_re_ok && triple_im_ok)
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GaussBonnetAudit {
    pub vertices: usize,
    pub links: usize,
    pub faces: usize,
    pub euler_chi: i64,
    pub total_deficit_full_turn: RatInterval,
    pub matches_chi: bool,
}

/// Evaluates closed-surface metric Gauss-Bonnet in full-turn units by summing certified
/// rational-interval corner angles across all triangles.
/// Mutations:
/// - `factor_two_bug = true` claims `2 * chi` instead of `chi` (Mutation #2),
/// - `positive_sqrt_branch = false` selects the negative `y = -sqrt(triYSq)` branch (Mutation #3).
pub fn audit_closed_surface_gauss_bonnet(
    vertices: usize,
    faces: &[(usize, usize, usize)],
    link_sq: &BTreeMap<(usize, usize), Q>,
    positive_sqrt_branch: bool,
    factor_two_bug: bool,
    prec_bits: u32,
    pairs: usize,
) -> Result<GaussBonnetAudit, GeoRefused> {
    if vertices < 4 || faces.is_empty() {
        return Err(GeoRefused::InvalidTable {
            reason: "closed surface requires at least 4 vertices and 4 faces",
        });
    }
    let mut seen_faces: BTreeSet<(usize, usize, usize)> = BTreeSet::new();
    let mut link_incidence: BTreeMap<(usize, usize), usize> = BTreeMap::new();
    let mut vertex_links: Vec<BTreeMap<usize, Vec<usize>>> = vec![BTreeMap::new(); vertices];
    let mut vert_angle_sums: Vec<RatInterval> = vec![RatInterval::exact(Q::zero()); vertices];

    for &(u, v, w) in faces {
        if u >= vertices || v >= vertices || w >= vertices || u == v || v == w || u == w {
            return Err(GeoRefused::InvalidTable {
                reason: "invalid triangle vertex indices",
            });
        }
        let mut tri = [u, v, w];
        tri.sort_unstable();
        if !seen_faces.insert((tri[0], tri[1], tri[2])) {
            return Err(GeoRefused::InvalidTable {
                reason: "duplicate triangle face in closed surface",
            });
        }
        let k_vw = (v.min(w), v.max(w));
        let k_wu = (w.min(u), w.max(u));
        let k_uv = (u.min(v), u.max(v));
        for k in [k_vw, k_wu, k_uv] {
            let slot = link_incidence.entry(k).or_insert(0);
            *slot = ck_add_usize(*slot, 1)?;
        }
        for (center, p, q) in [(u, v, w), (v, w, u), (w, u, v)] {
            let adj = slice_get_mut(&mut vertex_links, center, "vert_link_mut")?;
            adj.entry(p).or_default().push(q);
            adj.entry(q).or_default().push(p);
        }

        let a = link_sq.get(&k_vw).ok_or(GeoRefused::InvalidTable {
            reason: "missing link vw",
        })?;
        let b = link_sq.get(&k_wu).ok_or(GeoRefused::InvalidTable {
            reason: "missing link wu",
        })?;
        let c = link_sq.get(&k_uv).ok_or(GeoRefused::InvalidTable {
            reason: "missing link uv",
        })?;

        if !verify_lifted_triangle_identity(a, b, c)? {
            return Err(GeoRefused::InvalidTable {
                reason: "lifted triangle identity failed",
            });
        }
        let ang_u =
            triangle_corner_full_turn_interval(a, b, c, positive_sqrt_branch, prec_bits, pairs)?;
        let ang_v =
            triangle_corner_full_turn_interval(b, c, a, positive_sqrt_branch, prec_bits, pairs)?;
        let ang_w =
            triangle_corner_full_turn_interval(c, a, b, positive_sqrt_branch, prec_bits, pairs)?;

        let su = slice_get_mut(&mut vert_angle_sums, u, "vert_sum_u")?;
        *su = su.add(&ang_u);
        let sv = slice_get_mut(&mut vert_angle_sums, v, "vert_sum_v")?;
        *sv = sv.add(&ang_v);
        let sw = slice_get_mut(&mut vert_angle_sums, w, "vert_sum_w")?;
        *sw = sw.add(&ang_w);
    }

    let links = link_incidence.len();
    let f_count = faces.len();
    if ck_mul_usize(3, f_count)? != ck_mul_usize(2, links)? {
        return Err(GeoRefused::InvalidTable {
            reason: "closed triangulation incidence 3F = 2L violated",
        });
    }
    for &inc in link_incidence.values() {
        if inc != 2 {
            return Err(GeoRefused::InvalidTable {
                reason: "link does not have exact two incident faces",
            });
        }
    }
    for adj in &vertex_links {
        let total_nbrs = adj.len();
        if total_nbrs < 3 {
            return Err(GeoRefused::InvalidTable {
                reason: "vertex link is empty or has degree below 3",
            });
        }
        for nbrs in adj.values() {
            if nbrs.len() != 2 || slice_get(nbrs, 0, "link_n0")? == slice_get(nbrs, 1, "link_n1")? {
                return Err(GeoRefused::InvalidTable {
                    reason: "vertex link is not a closed 2-regular cycle",
                });
            }
        }
        let start = *adj.keys().next().ok_or(GeoRefused::InvalidTable {
            reason: "vertex link is empty",
        })?;
        let mut visited: BTreeSet<usize> = BTreeSet::new();
        let mut prev: Option<usize> = None;
        let mut cur = start;
        loop {
            if !visited.insert(cur) {
                if cur == start {
                    break;
                }
                return Err(GeoRefused::InvalidTable {
                    reason: "vertex link is not a single closed cycle",
                });
            }
            let nbrs = adj.get(&cur).ok_or(GeoRefused::InvalidTable {
                reason: "vertex link missing vertex",
            })?;
            let n0 = *slice_get(nbrs, 0, "link_step_0")?;
            let n1 = *slice_get(nbrs, 1, "link_step_1")?;
            let next = match prev {
                None => n0,
                Some(p) if n0 == p => n1,
                Some(p) if n1 == p => n0,
                _ => {
                    return Err(GeoRefused::InvalidTable {
                        reason: "vertex link traversal mismatch",
                    });
                }
            };
            prev = Some(cur);
            cur = next;
        }
        if visited.len() != total_nbrs {
            return Err(GeoRefused::InvalidTable {
                reason: "vertex link is disconnected (not a single closed cycle)",
            });
        }
    }

    let mut total_deficit = RatInterval::exact(Q::zero());
    for v_sum in &vert_angle_sums {
        let delta_v = RatInterval::exact(Q::one()).sub(v_sum);
        total_deficit = total_deficit.add(&delta_v);
    }

    let v_i = ck_i64_from_usize(vertices)?;
    let l_i = ck_i64_from_usize(links)?;
    let f_i = ck_i64_from_usize(f_count)?;
    let chi = ck_add_i64(ck_sub_i64(v_i, l_i)?, f_i)?;
    let target_chi = if factor_two_bug {
        ck_mul_i64(2, chi)?
    } else {
        chi
    };
    let target_q = q_int(target_chi);
    let matches_chi = total_deficit.lo <= target_q && target_q <= total_deficit.hi;

    Ok(GaussBonnetAudit {
        vertices,
        links,
        faces: f_count,
        euler_chi: chi,
        total_deficit_full_turn: total_deficit,
        matches_chi,
    })
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TorusCapAudit {
    pub n: usize,
    pub face_area_quad3: QuadExt,
    pub global_deficit_sum: Q,
    pub apex_curvature_sq: Q,
    pub expected_curvature_sq: Q,
    pub max_graph_distortion_steps: usize,
    pub distortion_bound_holds: bool,
}

/// Exact audit of the flat equilateral torus + single-face 3-triangle cap (`h = 1 / N`, `N >= 3`),
/// including exact BFS graph shortest-path distortion check across all vertex pairs on the `N x N`
/// equilateral torus grid.
pub fn audit_flat_torus_cap(n: usize) -> Result<TorusCapAudit, GeoRefused> {
    if n < 3 || n > 24 {
        return Err(GeoRefused::DomainBound {
            param: "torus_n",
            given: n,
            min: 3,
            max: 24,
        });
    }
    let nq = q_from_usize(n)?;
    let n2 = &nq * &nq;
    let n4 = &n2 * &n2;
    let face_area_quad3 = QuadExt::new(3, Q::zero(), Q::one() / (q_int(4) * &n2));
    let face_area_sq = face_area_quad3.mul(&face_area_quad3)?.re;
    let expected_area_sq = q_int(3) / (q_int(16) * &n4);
    if face_area_sq != expected_area_sq {
        return Err(GeoRefused::InvalidTable {
            reason: "QuadExt 3 face area mismatch",
        });
    }

    let apex_deficit = q_ratio(1, 2)?;
    let base_deficit = q_ratio(-1, 6)?;
    let global_deficit_sum = &apex_deficit + q_int(3) * &base_deficit;
    let apex_curvature_sq = (&apex_deficit * &apex_deficit) / &face_area_sq;
    let expected_curvature_sq = q_int(4) * &n4 / q_int(3);

    // Exact link-metric BFS distortion on the N x N triangular torus (vertices 0..N*N, apex = N*N)
    let nv = ck_mul_usize(n, n)?;
    let mut adj_flat: Vec<Vec<usize>> = vec![Vec::new(); nv];
    let idx = |r: usize, c: usize| -> Result<usize, GeoRefused> {
        ck_add_usize(ck_mul_usize(r % n, n)?, c % n)
    };
    for r in 0..n {
        for c in 0..n {
            let u = idx(r, c)?;
            let nbrs = [
                idx(r, (c + 1) % n)?,
                idx((r + 1) % n, c)?,
                idx((r + 1) % n, (c + 1) % n)?,
                idx(r, (c + n - 1) % n)?,
                idx((r + n - 1) % n, c)?,
                idx((r + n - 1) % n, (c + n - 1) % n)?,
            ];
            let slot = slice_get_mut(&mut adj_flat, u, "adj_flat_u")?;
            for v in nbrs {
                if !slot.contains(&v) {
                    slot.push(v);
                }
            }
        }
    }

    // Capped torus keeps all flat links and adds apex P connected to base triangle {(0,0),(0,1),(1,1)}
    let mut adj_cap: Vec<Vec<usize>> = adj_flat.clone();
    let apex = nv;
    let base_a = idx(0, 0)?;
    let base_b = idx(0, 1)?;
    let base_c = idx(1, 1)?;
    adj_cap.push(vec![base_a, base_b, base_c]);
    slice_get_mut(&mut adj_cap, base_a, "cap_a")?.push(apex);
    slice_get_mut(&mut adj_cap, base_b, "cap_b")?.push(apex);
    slice_get_mut(&mut adj_cap, base_c, "cap_c")?.push(apex);

    let bfs = |adj: &[Vec<usize>], start: usize| -> Result<Vec<usize>, GeoRefused> {
        let m = adj.len();
        let mut dist = vec![usize::MAX; m];
        *slice_get_mut(&mut dist, start, "bfs_start")? = 0;
        let mut queue = std::collections::VecDeque::new();
        queue.push_back(start);
        while let Some(u) = queue.pop_front() {
            let du = *slice_get(&dist, u, "bfs_du")?;
            let next_d = ck_add_usize(du, 1)?;
            for &v in slice_get(adj, u, "bfs_adj")? {
                let dv = slice_get_mut(&mut dist, v, "bfs_dv")?;
                if *dv == usize::MAX {
                    *dv = next_d;
                    queue.push_back(v);
                }
            }
        }
        Ok(dist)
    };

    // Correspondence phi: v -> v for v < nv, apex -> base_a
    let mut max_step_diff = 0usize;
    let total_cap_verts = ck_add_usize(nv, 1)?;
    for u in 0..total_cap_verts {
        let d_cap = bfs(&adj_cap, u)?;
        let phi_u = if u == apex { base_a } else { u };
        let d_flat = bfs(&adj_flat, phi_u)?;
        for v in 0..total_cap_verts {
            let phi_v = if v == apex { base_a } else { v };
            let c_uv = *slice_get(&d_cap, v, "d_cap_v")?;
            let f_uv = *slice_get(&d_flat, phi_v, "d_flat_v")?;
            let diff = c_uv.abs_diff(f_uv);
            if diff > max_step_diff {
                max_step_diff = diff;
            }
        }
    }
    let distortion_bound_holds = max_step_diff <= 8;

    Ok(TorusCapAudit {
        n,
        face_area_quad3,
        global_deficit_sum,
        apex_curvature_sq,
        expected_curvature_sq,
        max_graph_distortion_steps: max_step_diff,
        distortion_bound_holds,
    })
}

// ============================================================================
// 5. Readout 2b: Frozen Symmetric Rational Stereographic Hemisphere Net (DER-15012)
// ============================================================================

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Point2Q {
    pub u: Q,
    pub v: Q,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Point3Q {
    pub x: Q,
    pub y: Q,
    pub z: Q,
}

impl Point3Q {
    pub fn norm_sq(&self) -> Q {
        &self.x * &self.x + &self.y * &self.y + &self.z * &self.z
    }

    pub fn dot(&self, other: &Self) -> Q {
        &self.x * &other.x + &self.y * &other.y + &self.z * &other.z
    }

    pub fn sub(&self, other: &Self) -> Self {
        Self {
            x: &self.x - &other.x,
            y: &self.y - &other.y,
            z: &self.z - &other.z,
        }
    }

    pub fn sq_dist(&self, other: &Self) -> Q {
        self.sub(other).norm_sq()
    }

    pub fn cross(&self, other: &Self) -> Self {
        Self {
            x: &self.y * &other.z - &self.z * &other.y,
            y: &self.z * &other.x - &self.x * &other.z,
            z: &self.x * &other.y - &self.y * &other.x,
        }
    }
}

pub fn stereo_north(u: &Q, v: &Q) -> Point3Q {
    let r2 = u * u + v * v;
    let d = Q::one() + &r2;
    Point3Q {
        x: (q_int(2) * u) / &d,
        y: (q_int(2) * v) / &d,
        z: (Q::one() - &r2) / &d,
    }
}

pub fn eq_param_2d(t: &Q) -> Point2Q {
    let t2 = t * t;
    let d = Q::one() + &t2;
    Point2Q {
        u: (Q::one() - &t2) / &d,
        v: (q_int(2) * t) / &d,
    }
}

fn rot_quad_2d(q: usize, p: &Point2Q) -> Point2Q {
    match q % 4 {
        0 => p.clone(),
        1 => Point2Q {
            u: -&p.v,
            v: p.u.clone(),
        },
        2 => Point2Q {
            u: -&p.u,
            v: -&p.v,
        },
        _ => Point2Q {
            u: p.v.clone(),
            v: -&p.u,
        },
    }
}

/// Exact 2D orientation determinant `(b - a) x (c - a)`.
fn orient2d(a: &Point2Q, b: &Point2Q, c: &Point2Q) -> Q {
    (&b.u - &a.u) * (&c.v - &a.v) - (&b.v - &a.v) * (&c.u - &a.u)
}

/// Exact 2D incircle predicate (`> 0` iff `d` lies strictly inside the CCW circumcircle of `(a, b, c)`).
fn incircle_det(a: &Point2Q, b: &Point2Q, c: &Point2Q, d: &Point2Q) -> Q {
    let adx = &a.u - &d.u;
    let ady = &a.v - &d.v;
    let bdx = &b.u - &d.u;
    let bdy = &b.v - &d.v;
    let cdx = &c.u - &d.u;
    let cdy = &c.v - &d.v;
    let ad2 = &adx * &adx + &ady * &ady;
    let bd2 = &bdx * &bdx + &bdy * &bdy;
    let cd2 = &cdx * &cdx + &cdy * &cdy;
    &adx * (&bdy * &cd2 - &bd2 * &cdy)
        - &ady * (&bdx * &cd2 - &bd2 * &cdx)
        + &ad2 * (&bdx * &cdy - &bdy * &cdx)
}

/// Homogeneous integer representation `(x, y, w)` of `Point2Q(x / w, y / w)` with `w > 0`
/// for fast exact `i128` predicates (falling back to `BigRational` if any checked op overflows).
#[derive(Clone, Copy, Debug)]
struct HomPoint2I {
    x: i128,
    y: i128,
    w: i128,
}

fn try_hom_point(p: &Point2Q) -> Option<HomPoint2I> {
    let du = i128::try_from(p.u.denom()).ok()?;
    let dv = i128::try_from(p.v.denom()).ok()?;
    let nu = i128::try_from(p.u.numer()).ok()?;
    let nv = i128::try_from(p.v.numer()).ok()?;
    // Compute gcd(du, dv) so w = lcm(du, dv) stays minimal
    let mut ga = du.abs();
    let mut gb = dv.abs();
    while gb != 0 {
        let r = ga % gb;
        ga = gb;
        gb = r;
    }
    let w = (du / ga).checked_mul(dv)?;
    let x = nu.checked_mul(dv / ga)?;
    let y = nv.checked_mul(du / ga)?;
    if w <= 0 {
        return None;
    }
    Some(HomPoint2I { x, y, w })
}

fn orient2d_fast(a: HomPoint2I, b: HomPoint2I, c: HomPoint2I) -> Option<i8> {
    // Sign of (b - a) x (c - a) = (bx*wa - ax*wb)(cy*wa - ay*wc) - (by*wa - ay*wb)(cx*wa - ax*wc)
    let abx = b.x.checked_mul(a.w)?.checked_sub(a.x.checked_mul(b.w)?)?;
    let aby = b.y.checked_mul(a.w)?.checked_sub(a.y.checked_mul(b.w)?)?;
    let acx = c.x.checked_mul(a.w)?.checked_sub(a.x.checked_mul(c.w)?)?;
    let acy = c.y.checked_mul(a.w)?.checked_sub(a.y.checked_mul(c.w)?)?;
    let det = abx.checked_mul(acy)?.checked_sub(aby.checked_mul(acx)?)?;
    Some(if det > 0 { 1 } else if det < 0 { -1 } else { 0 })
}

fn incircle_pos_fast(a: HomPoint2I, b: HomPoint2I, c: HomPoint2I, d: HomPoint2I) -> Option<bool> {
    // All w > 0, so scaling row a by wa^2*wd^2, row b by wb^2*wd^2, row c by wc^2*wd^2
    // preserves the sign of the 3x3 incircle determinant exactly!
    let adx = a.x.checked_mul(d.w)?.checked_sub(d.x.checked_mul(a.w)?)?;
    let ady = a.y.checked_mul(d.w)?.checked_sub(d.y.checked_mul(a.w)?)?;
    let bdx = b.x.checked_mul(d.w)?.checked_sub(d.x.checked_mul(b.w)?)?;
    let bdy = b.y.checked_mul(d.w)?.checked_sub(d.y.checked_mul(b.w)?)?;
    let cdx = c.x.checked_mul(d.w)?.checked_sub(d.x.checked_mul(c.w)?)?;
    let cdy = c.y.checked_mul(d.w)?.checked_sub(d.y.checked_mul(c.w)?)?;

    let ad2 = adx.checked_mul(adx)?.checked_add(ady.checked_mul(ady)?)?;
    let bd2 = bdx.checked_mul(bdx)?.checked_add(bdy.checked_mul(bdy)?)?;
    let cd2 = cdx.checked_mul(cdx)?.checked_add(cdy.checked_mul(cdy)?)?;

    // Column 1 is dx/(w*dw), Column 2 is dy/(w*dw), Column 3 is d2/(w^2*dw^2).
    // Multiply row i by w_i^2 * dw^2 -> (w_i * dx_i, w_i * dy_i, d2_i) (ignoring common dw factor > 0).
    let a1 = a.w.checked_mul(adx)?;
    let a2 = a.w.checked_mul(ady)?;
    let b1 = b.w.checked_mul(bdx)?;
    let b2 = b.w.checked_mul(bdy)?;
    let c1 = c.w.checked_mul(cdx)?;
    let c2 = c.w.checked_mul(cdy)?;

    let m1 = b2.checked_mul(cd2)?.checked_sub(bd2.checked_mul(c2)?)?;
    let m2 = b1.checked_mul(cd2)?.checked_sub(bd2.checked_mul(c1)?)?;
    let m3 = b1.checked_mul(c2)?.checked_sub(b2.checked_mul(c1)?)?;

    let t1 = a1.checked_mul(m1)?;
    let t2 = a2.checked_mul(m2)?;
    let t3 = ad2.checked_mul(m3)?;
    let det = t1.checked_sub(t2)?.checked_add(t3)?;
    Some(det > 0)
}

/// Deterministic exact 2D Bowyer-Watson Delaunay triangulation of rational points in the unit disk,
/// returning CCW triangles `(a, b, c)` with indices into `pts`.
/// Co-circular points (e.g. stereographic grid squares) are broken consistently by strict `> 0`.
pub fn delaunay_2d_exact(pts: &[Point2Q]) -> Result<Vec<(usize, usize, usize)>, GeoRefused> {
    let n = pts.len();
    if n < 3 {
        return Err(GeoRefused::InvalidTable {
            reason: "fewer than 3 points for triangulation",
        });
    }
    // Super-triangle containing [-10, 10]^2 comfortably
    let mut all_pts = pts.to_vec();
    let s0 = n;
    let s1 = ck_add_usize(n, 1)?;
    let s2 = ck_add_usize(n, 2)?;
    all_pts.push(Point2Q {
        u: q_int(-20),
        v: q_int(-20),
    });
    all_pts.push(Point2Q {
        u: q_int(40),
        v: q_int(-20),
    });
    all_pts.push(Point2Q {
        u: q_int(-20),
        v: q_int(40),
    });

    let hom_pts: Vec<Option<HomPoint2I>> = all_pts.iter().map(try_hom_point).collect();
    let mut tris: Vec<(usize, usize, usize)> = vec![(s0, s1, s2)];

    for p_idx in 0..n {
        let p = slice_get(&all_pts, p_idx, "delaunay_p")?;
        let hp = *slice_get(&hom_pts, p_idx, "delaunay_hp")?;
        let mut bad_tris = Vec::new();
        let mut keep_tris = Vec::new();
        for &(a, b, c) in &tris {
            let is_in = if let (Some(ha), Some(hb), Some(hc), Some(hd)) = (
                *slice_get(&hom_pts, a, "ha")?,
                *slice_get(&hom_pts, b, "hb")?,
                *slice_get(&hom_pts, c, "hc")?,
                hp,
            ) {
                if let Some(res) = incircle_pos_fast(ha, hb, hc, hd) {
                    res
                } else {
                    let pa = slice_get(&all_pts, a, "tri_a")?;
                    let pb = slice_get(&all_pts, b, "tri_b")?;
                    let pc = slice_get(&all_pts, c, "tri_c")?;
                    incircle_det(pa, pb, pc, p).is_positive()
                }
            } else {
                let pa = slice_get(&all_pts, a, "tri_a")?;
                let pb = slice_get(&all_pts, b, "tri_b")?;
                let pc = slice_get(&all_pts, c, "tri_c")?;
                incircle_det(pa, pb, pc, p).is_positive()
            };
            if is_in {
                bad_tris.push((a, b, c));
            } else {
                keep_tris.push((a, b, c));
            }
        }
        // Boundary of polygonal hole = directed links appearing once (not cancelled by reverse)
        let mut dir_links: BTreeSet<(usize, usize)> = BTreeSet::new();
        for &(a, b, c) in &bad_tris {
            for (u, v) in [(a, b), (b, c), (c, a)] {
                if !dir_links.remove(&(v, u)) {
                    dir_links.insert((u, v));
                }
            }
        }
        tris = keep_tris;
        for (u, v) in dir_links {
            let sign = if let (Some(hu), Some(hv), Some(hd)) = (
                *slice_get(&hom_pts, u, "hu")?,
                *slice_get(&hom_pts, v, "hv")?,
                hp,
            ) {
                if let Some(s) = orient2d_fast(hu, hv, hd) {
                    s
                } else {
                    let pu = slice_get(&all_pts, u, "hole_u")?;
                    let pv = slice_get(&all_pts, v, "hole_v")?;
                    let o = orient2d(pu, pv, p);
                    if o.is_positive() { 1 } else if o.is_negative() { -1 } else { 0 }
                }
            } else {
                let pu = slice_get(&all_pts, u, "hole_u")?;
                let pv = slice_get(&all_pts, v, "hole_v")?;
                let o = orient2d(pu, pv, p);
                if o.is_positive() { 1 } else if o.is_negative() { -1 } else { 0 }
            };
            if sign > 0 {
                tris.push((u, v, p_idx));
            } else if sign < 0 {
                tris.push((v, u, p_idx));
            }
            // Collinear zero-area slivers on super-triangle boundary are skipped
        }
    }

    // Remove triangles referencing any super-triangle vertex
    let mut final_tris = Vec::new();
    for (a, b, c) in tris {
        if a < n && b < n && c < n {
            final_tris.push((a, b, c));
        }
    }
    Ok(final_tris)
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HemisphereNetAudit {
    pub n: usize,
    pub equatorial_sites: usize,
    pub interior_north_sites: usize,
    pub north_faces: usize,
    pub all_on_unit_sphere: bool,
    pub all_faces_outward_and_locally_convex: bool,
    pub min_link_sq: Q,
    pub max_link_sq: Q,
    pub min_sin_sq: Q,
    pub d_pos_full_turn: RatInterval,
    pub d_eq_full_turn: RatInterval,
    pub half_weight_sum: RatInterval,
    pub full_weight_discrepancy: RatInterval,
    pub omitted_eq_discrepancy: RatInterval,
    pub lower_bound_1_over_4n: Q,
    pub upper_bound_6_over_n: Q,
    pub two_sided_bound_holds: bool,
}

/// Builds and certifies the frozen symmetric rational stereographic northern hemisphere net
/// (`N >= 12`), constructs its exact 3D convex-hull triangulation via exact 2D stereographic
/// Delaunay lifting, checks all sphere/convexity/link/sine bounds, and brackets the full-turn
/// hemisphere deficit sum under full weight (`z_v >= 0`), half weight, and omitted equator.
pub fn audit_hemisphere_net(
    n: usize,
    prec_bits: u32,
    pairs: usize,
) -> Result<HemisphereNetAudit, GeoRefused> {
    if n < 12 || n > MAX_HEMI_N {
        return Err(GeoRefused::DomainBound {
            param: "hemi_n",
            given: n,
            min: 12,
            max: MAX_HEMI_N,
        });
    }
    let n_i = ck_i64_from_usize(n)?;
    let nq = q_int(n_i);
    let cut = ck_sub_i64(n_i, 2)?;
    let cut_sq = ck_mul_i64(cut, cut)?;

    let mut disk_pts: Vec<Point2Q> = Vec::new();
    let mut is_equatorial: Vec<bool> = Vec::new();

    // 4N equatorial sites
    for q in 0..4 {
        for j in 0..n {
            let t = q_from_usize(j)? / &nq;
            let p2 = rot_quad_2d(q, &eq_param_2d(&t));
            disk_pts.push(p2);
            is_equatorial.push(true);
        }
    }
    let equatorial_sites = disk_pts.len();

    // Interior northern grid sites (a/N, b/N) with a^2 + b^2 <= (N - 2)^2
    for a in -cut..=cut {
        let a2 = ck_mul_i64(a, a)?;
        for b in -cut..=cut {
            let b2 = ck_mul_i64(b, b)?;
            if ck_add_i64(a2, b2)? <= cut_sq {
                disk_pts.push(Point2Q {
                    u: q_int(a) / &nq,
                    v: q_int(b) / &nq,
                });
                is_equatorial.push(false);
            }
        }
    }
    let total_north = disk_pts.len();
    let interior_north_sites = ck_sub_usize(total_north, equatorial_sites)?;

    let mut sphere_pts: Vec<Point3Q> = Vec::with_capacity(total_north);
    let mut all_on_unit_sphere = true;
    for p2 in &disk_pts {
        let p3 = stereo_north(&p2.u, &p2.v);
        if p3.norm_sq() != Q::one() {
            all_on_unit_sphere = false;
        }
        sphere_pts.push(p3);
    }

    let north_tris = delaunay_2d_exact(&disk_pts)?;
    let north_faces = north_tris.len();

    // Verify outward orientation and local convexity across every shared northern link
    // (including reflection across the equator!)
    let mut link_faces: BTreeMap<(usize, usize), Vec<(Point3Q, usize, usize)>> = BTreeMap::new();
    let mut all_faces_outward_and_locally_convex = true;

    let mut min_link_sq = q_int(100);
    let mut max_link_sq = Q::zero();
    let mut min_sin_sq = Q::one();

    let mut north_angle_sums: Vec<RatInterval> =
        vec![RatInterval::exact(Q::zero()); total_north];

    for &(a, b, c) in &north_tris {
        let pa = slice_get(&sphere_pts, a, "pa")?;
        let pb = slice_get(&sphere_pts, b, "pb")?;
        let pc = slice_get(&sphere_pts, c, "pc")?;
        let normal = pb.sub(pa).cross(&pc.sub(pa));
        if !normal.dot(pa).is_positive() {
            all_faces_outward_and_locally_convex = false;
        }

        let s_bc = pb.sq_dist(pc);
        let s_ca = pc.sq_dist(pa);
        let s_ab = pa.sq_dist(pb);
        for s_val in [&s_bc, &s_ca, &s_ab] {
            if *s_val < min_link_sq {
                min_link_sq = s_val.clone();
            }
            if *s_val > max_link_sq {
                max_link_sq = s_val.clone();
            }
        }

        // Exact sin^2 at all three corners: sin^2(A) = y_sq / (s_ca * s_ab)
        let y_sq = (q_int(2) * &s_bc * &s_ca
            + q_int(2) * &s_ca * &s_ab
            + q_int(2) * &s_ab * &s_bc
            - &s_bc * &s_bc
            - &s_ca * &s_ca
            - &s_ab * &s_ab)
            / q_int(4);
        if !y_sq.is_positive() {
            return Err(GeoRefused::NonPositiveGramMinor { dim: 2 });
        }
        for sin2 in [
            &y_sq / (&s_ca * &s_ab),
            &y_sq / (&s_ab * &s_bc),
            &y_sq / (&s_bc * &s_ca),
        ] {
            if sin2 < min_sin_sq {
                min_sin_sq = sin2;
            }
        }

        let ang_a = triangle_corner_full_turn_interval(&s_bc, &s_ca, &s_ab, true, prec_bits, pairs)?;
        let ang_b = triangle_corner_full_turn_interval(&s_ca, &s_ab, &s_bc, true, prec_bits, pairs)?;
        let ang_c = triangle_corner_full_turn_interval(&s_ab, &s_bc, &s_ca, true, prec_bits, pairs)?;
        let sa = slice_get_mut(&mut north_angle_sums, a, "nsum_a")?;
        *sa = sa.add(&ang_a);
        let sb = slice_get_mut(&mut north_angle_sums, b, "nsum_b")?;
        *sb = sb.add(&ang_b);
        let sc = slice_get_mut(&mut north_angle_sums, c, "nsum_c")?;
        *sc = sc.add(&ang_c);

        for (u, v, opp) in [(a, b, c), (b, c, a), (c, a, b)] {
            let key = (u.min(v), u.max(v));
            link_faces
                .entry(key)
                .or_default()
                .push((normal.clone(), u, opp));
        }
    }

    for (&(u, v), inc) in &link_faces {
        if inc.len() == 2 {
            let (ref n0, anchor0, opp0) = *slice_get(inc, 0, "inc_0")?;
            let (ref n1, anchor1, opp1) = *slice_get(inc, 1, "inc_1")?;
            let p_anc0 = slice_get(&sphere_pts, anchor0, "anc0")?;
            let p_opp1 = slice_get(&sphere_pts, opp1, "opp1")?;
            let p_anc1 = slice_get(&sphere_pts, anchor1, "anc1")?;
            let p_opp0 = slice_get(&sphere_pts, opp0, "opp0")?;
            if n0.dot(&p_opp1.sub(p_anc0)).is_positive()
                || n1.dot(&p_opp0.sub(p_anc1)).is_positive()
            {
                all_faces_outward_and_locally_convex = false;
            }
        } else if inc.len() == 1 {
            // Must be an equatorial boundary link, convex against its own z-reflection!
            let eq_u = *slice_get(&is_equatorial, u, "eq_u")?;
            let eq_v = *slice_get(&is_equatorial, v, "eq_v")?;
            if !eq_u || !eq_v {
                all_faces_outward_and_locally_convex = false;
            } else {
                let (ref n0, anchor0, opp0) = *slice_get(inc, 0, "inc_eq")?;
                let p_anc0 = slice_get(&sphere_pts, anchor0, "eq_anc")?;
                let p_opp0 = slice_get(&sphere_pts, opp0, "eq_opp")?;
                let p_opp_south = Point3Q {
                    x: p_opp0.x.clone(),
                    y: p_opp0.y.clone(),
                    z: -&p_opp0.z,
                };
                if n0.dot(&p_opp_south.sub(p_anc0)).is_positive() {
                    all_faces_outward_and_locally_convex = false;
                }
            }
        } else {
            all_faces_outward_and_locally_convex = false;
        }
    }
    // Check topological disk Euler characteristic V - L + F = 1 on northern hemisphere
    let disk_v = ck_i64_from_usize(total_north)?;
    let disk_l = ck_i64_from_usize(link_faces.len())?;
    let disk_f = ck_i64_from_usize(north_faces)?;
    if ck_add_i64(ck_sub_i64(disk_v, disk_l)?, disk_f)? != 1 {
        all_faces_outward_and_locally_convex = false;
    }

    let mut d_pos = RatInterval::exact(Q::zero());
    let mut d_eq = RatInterval::exact(Q::zero());
    for i in 0..total_north {
        let ang_north = slice_get(&north_angle_sums, i, "nsum_i")?;
        if *slice_get(&is_equatorial, i, "is_eq_i")? {
            // By exact z-reflection symmetry, total angle at an equatorial vertex is 2 * north angle
            let ang_total = ang_north.scale_nonneg(&q_int(2))?;
            let delta = RatInterval::exact(Q::one()).sub(&ang_total);
            d_eq = d_eq.add(&delta);
        } else {
            let delta = RatInterval::exact(Q::one()).sub(ang_north);
            d_pos = d_pos.add(&delta);
        }
    }

    let half_eq = d_eq.scale_nonneg(&q_ratio(1, 2)?)?;
    let half_weight_sum = d_pos.add(&half_eq);
    let full_weight_discrepancy = d_pos.add(&d_eq).sub(&RatInterval::exact(Q::one()));
    let omitted_eq_discrepancy = d_pos.sub(&RatInterval::exact(Q::one()));

    let lower_bound_1_over_4n = Q::one() / (q_int(4) * &nq);
    let upper_bound_6_over_n = q_int(6) / &nq;
    let two_sided_bound_holds = full_weight_discrepancy.lo >= lower_bound_1_over_4n
        && full_weight_discrepancy.hi <= upper_bound_6_over_n;

    Ok(HemisphereNetAudit {
        n,
        equatorial_sites,
        interior_north_sites,
        north_faces,
        all_on_unit_sphere,
        all_faces_outward_and_locally_convex,
        min_link_sq,
        max_link_sq,
        min_sin_sq,
        d_pos_full_turn: d_pos,
        d_eq_full_turn: d_eq,
        half_weight_sum,
        full_weight_discrepancy,
        omitted_eq_discrepancy,
        lower_bound_1_over_4n,
        upper_bound_6_over_n,
        two_sided_bound_holds,
    })
}

// ============================================================================
// 6. Readout 3: Extrinsic Schwarz Lantern (DER-15012)
// ============================================================================

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SchwarzLanternAudit {
    pub n: usize,
    pub strips_m: usize,
    pub sites_per_circle: usize,
    pub max_link_sq: Q,
    pub max_link_sq_bound: Q,
    pub min_xy_proj_area: Q,
    pub min_xy_proj_bound: Q,
    pub min_sin_sq: Q,
    pub lateral_area: RatInterval,
    pub excess_over_two_pi: RatInterval,
    pub exceeds_quarter_n: bool,
    pub excess_ge_eighth_n: bool,
}

/// Evaluates the rational alternating-ring Schwarz lantern (`8N` rational circle sites,
/// `strips_m` axial strips of height `1 / strips_m`).
/// Standard divergent lantern uses `strips_m = N^3`; Mutation #5 tests convergent `strips_m = N`.
pub fn audit_schwarz_lantern(
    n: usize,
    strips_m: usize,
    prec_bits: u32,
    pairs: usize,
) -> Result<SchwarzLanternAudit, GeoRefused> {
    if n < 2 || n > MAX_LANTERN_N {
        return Err(GeoRefused::DomainBound {
            param: "lantern_n",
            given: n,
            min: 2,
            max: MAX_LANTERN_N,
        });
    }
    if strips_m == 0 {
        return Err(GeoRefused::DomainBound {
            param: "strips_m",
            given: 0,
            min: 1,
            max: usize::MAX,
        });
    }
    let n_i = ck_i64_from_usize(n)?;
    let nq = q_int(n_i);
    let two_nq = q_int(2) * &nq;
    let m_q = q_from_usize(strips_m)?;
    let hz = Q::one() / &m_q;

    let two_n = ck_mul_usize(2, n)?;
    let sites_per_circle = ck_mul_usize(8, n)?;
    let mut ring_xy: Vec<Point2Q> = Vec::with_capacity(sites_per_circle);
    for q in 0..4 {
        for k in 0..two_n {
            let t = q_from_usize(k)? / &two_nq;
            ring_xy.push(rot_quad_2d(q, &eq_param_2d(&t)));
        }
    }

    let lift_pt = |idx: usize, z: &Q| -> Result<Point3Q, GeoRefused> {
        let p = slice_get(&ring_xy, idx % sites_per_circle, "lantern_ring")?;
        Ok(Point3Q {
            x: p.u.clone(),
            y: p.v.clone(),
            z: z.clone(),
        })
    };

    let mut max_link_sq = Q::zero();
    let mut min_xy_proj_area = q_int(100);
    let mut min_sin_sq = Q::one();
    let mut strip_area = RatInterval::exact(Q::zero());

    let z0 = Q::zero();
    let z1 = hz;

    // 8N triangles per strip: 4N upward (base 2j, 2j+2 on z0; apex 2j+1 on z1)
    // and 4N downward (base 2j+1, 2j+3 on z1; apex 2j+2 on z0)
    let four_n = ck_mul_usize(4, n)?;
    for j in 0..four_n {
        let i0 = ck_mul_usize(2, j)?;
        let i1 = ck_add_usize(i0, 1)?;
        let i2 = ck_add_usize(i0, 2)?;
        let i3 = ck_add_usize(i0, 3)?;

        let tris_in_pair = [
            (lift_pt(i0, &z0)?, lift_pt(i2, &z0)?, lift_pt(i1, &z1)?),
            (lift_pt(i1, &z1)?, lift_pt(i3, &z1)?, lift_pt(i2, &z0)?),
        ];

        for (pa, pb, pc) in &tris_in_pair {
            let s_ab = pa.sq_dist(pb);
            let s_bc = pb.sq_dist(pc);
            let s_ca = pc.sq_dist(pa);
            for s_val in [&s_ab, &s_bc, &s_ca] {
                if *s_val > max_link_sq {
                    max_link_sq = s_val.clone();
                }
            }
            let cross = pb.sub(pa).cross(&pc.sub(pa));
            let xy_area = cross.z.abs() / q_int(2);
            if xy_area < min_xy_proj_area {
                min_xy_proj_area = xy_area;
            }
            let area_sq = cross.norm_sq() / q_int(4);
            let area_iv = sqrt_interval(&area_sq, prec_bits)?;
            strip_area = strip_area.add(&area_iv);

            // sin^2(angle at C) = 4 * Area^2 / (s_bc * s_ca) etc.
            let four_a2 = cross.norm_sq();
            for sin2 in [
                &four_a2 / (&s_ab * &s_ca),
                &four_a2 / (&s_ab * &s_bc),
                &four_a2 / (&s_bc * &s_ca),
            ] {
                if sin2 < min_sin_sq {
                    min_sin_sq = sin2;
                }
            }
        }
    }

    let lateral_area = strip_area.scale_nonneg(&m_q)?;
    let two_pi = two_pi_interval(pairs)?;
    let excess_over_two_pi = lateral_area.sub(&two_pi);

    let max_link_sq_bound = q_int(4) / (&nq * &nq);
    let min_xy_proj_bound = Q::one() / (q_int(16) * &nq * &nq * &nq);
    let exceeds_quarter_n = lateral_area.lo >= &nq / q_int(4);
    let excess_ge_eighth_n = excess_over_two_pi.lo >= &nq / q_int(8);

    Ok(SchwarzLanternAudit {
        n,
        strips_m,
        sites_per_circle,
        max_link_sq,
        max_link_sq_bound,
        min_xy_proj_area,
        min_xy_proj_bound,
        min_sin_sq,
        lateral_area,
        excess_over_two_pi,
        exceeds_quarter_n,
        excess_ge_eighth_n,
    })
}

#[cfg(test)]
mod unit_tests {
    use super::*;

    #[test]
    fn unit_internal_invariant_bypass_refusals() {
        let bad = RatInterval {
            lo: q_int(1),
            hi: q_int(0),
        };
        assert_eq!(
            RatInterval::exact(q_int(1)).div_pos(&bad),
            Err(GeoRefused::InvalidBracket)
        );
        let empty = SqLinkTable {
            dim: 0,
            s: vec![],
        };
        assert!(evaluate_schlafli(&empty, &empty, false).is_err());
        let mismatch = SqLinkTable {
            dim: 3,
            s: vec![vec![q_int(0), q_int(1)], vec![q_int(1), q_int(0)]],
        };
        assert!(evaluate_schlafli(&mismatch, &mismatch, false).is_err());
    }
}
