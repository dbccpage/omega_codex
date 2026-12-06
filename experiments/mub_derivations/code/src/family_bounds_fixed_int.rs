//! Stack-allocated exact 256-bit outward fixed-point interval arithmetic (`S = 10^55`),
//! `BigInt` fallback intervals, exact rational matrix inversion, LDL pivots, and
//! bivariate Taylor jets (`Jet2`, `Jet3`).
//!
//! Zero floating-point operations anywhere in this module.
//!
//! AuthorityEffect: None.

#![allow(dead_code)]

use std::cmp::Ordering;
use std::ops::{Add, Div, Mul, Neg, Sub};

use num_bigint::{BigInt, Sign};
use num_rational::BigRational;
use num_traits::{One, Signed, Zero};

use crate::archive_io::{div_ceil_bigint, div_floor_bigint, parse_decimal_rational};

/// Decimal scale `S = 10^55` in little-endian 64-bit limbs (`3` nonzero limbs).
pub(crate) const SCALE_LIMBS: [u64; 3] = [
    0xb680_0000_0000_0000,
    0xb2ff_fa5a_71fb_a0e7,
    0x0068_67a5_a867_f103,
];

/// `S = 10^55` as `U256`.
pub(crate) const SCALE_U256: U256 = U256([SCALE_LIMBS[0], SCALE_LIMBS[1], SCALE_LIMBS[2], 0]);

/// `S^2 = 10^110` in little-endian 64-bit limbs (`6` limbs).
pub(crate) const SCALE_SQ_LIMBS: [u64; 6] = [
    0x0000_0000_0000_0000,
    0xdd1a_4000_0000_0000,
    0xdc59_61bf_cc9f_54da,
    0xf505_440c_c75c_abab,
    0xfbb7_af52_d1bc_1667,
    0x0000_2a94_608f_8d29,
];

pub(crate) fn scale_bigint() -> BigInt {
    BigInt::from(10u32).pow(55)
}

pub(crate) fn format_rational(r: &BigRational) -> String {
    if r.denom().is_one() {
        r.numer().to_string()
    } else {
        format!("{}/{}", r.numer(), r.denom())
    }
}

/// Exact round-half-to-even of a `BigRational`, matching Python 3's `round(Fraction)`.
pub(crate) fn round_half_to_even(r: &BigRational) -> BigInt {
    let p = r.numer();
    let q = r.denom();
    let quot = div_floor_bigint(p, q);
    let rem = p - &quot * q;
    let twice_rem = &rem << 1usize;
    match twice_rem.cmp(q) {
        Ordering::Less => quot,
        Ordering::Greater => quot + BigInt::one(),
        Ordering::Equal => {
            if (&quot & BigInt::one()).is_zero() {
                quot
            } else {
                quot + BigInt::one()
            }
        }
    }
}

// ---------------------------------------------------------------------------
// Stack-allocated U256 and signed-magnitude I256
// ---------------------------------------------------------------------------

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) struct U256(pub [u64; 4]);

impl U256 {
    pub(crate) const ZERO: Self = Self([0, 0, 0, 0]);
    pub(crate) const ONE: Self = Self([1, 0, 0, 0]);

    #[inline]
    pub(crate) const fn from_u64(v: u64) -> Self {
        Self([v, 0, 0, 0])
    }

    #[inline]
    pub(crate) const fn from_u128(v: u128) -> Self {
        Self([v as u64, (v >> 64) as u64, 0, 0])
    }

    #[inline]
    pub(crate) fn is_zero(self) -> bool {
        (self.0[0] | self.0[1] | self.0[2] | self.0[3]) == 0
    }

    #[inline]
    pub(crate) fn checked_add(self, rhs: Self) -> Option<Self> {
        let mut out = [0u64; 4];
        let mut carry = 0u128;
        for idx in 0..4 {
            let sum = self.0[idx] as u128 + rhs.0[idx] as u128 + carry;
            out[idx] = sum as u64;
            carry = sum >> 64;
        }
        if carry != 0 {
            None
        } else {
            Some(Self(out))
        }
    }

    #[inline]
    pub(crate) fn add_unchecked(self, rhs: Self) -> Self {
        self.checked_add(rhs).expect("U256 addition overflow")
    }

    #[inline]
    pub(crate) fn sub_assuming_ge(self, rhs: Self) -> Self {
        let mut out = [0u64; 4];
        let mut borrow = 0u128;
        for idx in 0..4 {
            let a = self.0[idx] as u128;
            let b = rhs.0[idx] as u128 + borrow;
            if a >= b {
                out[idx] = (a - b) as u64;
                borrow = 0;
            } else {
                out[idx] = ((1u128 << 64) + a - b) as u64;
                borrow = 1;
            }
        }
        debug_assert_eq!(borrow, 0, "U256 underflow");
        Self(out)
    }

    #[inline]
    pub(crate) fn shr1(self) -> Self {
        Self([
            (self.0[0] >> 1) | (self.0[1] << 63),
            (self.0[1] >> 1) | (self.0[2] << 63),
            (self.0[2] >> 1) | (self.0[3] << 63),
            self.0[3] >> 1,
        ])
    }

    #[inline]
    pub(crate) fn add_u64(self, v: u64) -> Self {
        self.add_unchecked(Self::from_u64(v))
    }

    #[inline]
    pub(crate) fn mul_full(self, rhs: Self) -> [u64; 8] {
        let mut out = [0u64; 8];
        for i in 0..4 {
            let a = self.0[i] as u128;
            if a == 0 {
                continue;
            }
            let mut carry = 0u128;
            for j in 0..4 {
                let prod = a * (rhs.0[j] as u128) + (out[i + j] as u128) + carry;
                out[i + j] = prod as u64;
                carry = prod >> 64;
            }
            out[i + 4] = carry as u64;
        }
        out
    }

    #[inline]
    pub(crate) fn mul_scale(self) -> [u64; 8] {
        let mut out = [0u64; 8];
        for i in 0..4 {
            let a = self.0[i] as u128;
            if a == 0 {
                continue;
            }
            let mut carry = 0u128;
            for j in 0..3 {
                let prod = a * (SCALE_LIMBS[j] as u128) + (out[i + j] as u128) + carry;
                out[i + j] = prod as u64;
                carry = prod >> 64;
            }
            out[i + 3] = carry as u64;
        }
        out
    }

    pub(crate) fn to_bigint(self) -> BigInt {
        let mut bytes = [0u8; 32];
        for i in 0..4 {
            bytes[i * 8..(i + 1) * 8].copy_from_slice(&self.0[i].to_le_bytes());
        }
        BigInt::from_bytes_le(Sign::Plus, &bytes)
    }

    pub(crate) fn from_bigint(val: &BigInt) -> Result<Self, String> {
        if val.is_negative() {
            return Err("U256::from_bigint called on negative integer".to_string());
        }
        let mut limbs = [0u64; 4];
        let mut iter = val.iter_u64_digits();
        for slot in &mut limbs {
            *slot = iter.next().unwrap_or(0);
        }
        if iter.next().is_some() {
            return Err(format!("integer exceeds 256 bits: {val}"));
        }
        Ok(Self(limbs))
    }

    #[inline]
    pub(crate) fn active_limbs(&self) -> usize {
        for idx in (0..4).rev() {
            if self.0[idx] != 0 {
                return idx + 1;
            }
        }
        0
    }
}

impl Ord for U256 {
    #[inline]
    fn cmp(&self, other: &Self) -> Ordering {
        for idx in (0..4).rev() {
            match self.0[idx].cmp(&other.0[idx]) {
                Ordering::Equal => continue,
                ord => return ord,
            }
        }
        Ordering::Equal
    }
}

impl PartialOrd for U256 {
    #[inline]
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

/// Divide unsigned `num` (up to 8 limbs, little-endian) by `den` (1..=4 limbs, non-zero).
/// Returns `(quotient: [u64; 8], remainder_is_nonzero: bool)`.
pub(crate) fn div_rem_limbs(num: &[u64], den: &[u64]) -> ([u64; 8], bool) {
    let mut n_len = num.len();
    while n_len > 0 && num[n_len - 1] == 0 {
        n_len -= 1;
    }
    let mut d_len = den.len();
    while d_len > 0 && den[d_len - 1] == 0 {
        d_len -= 1;
    }
    assert!(d_len > 0, "div_rem_limbs: division by zero");

    let mut q = [0u64; 8];
    if n_len < d_len {
        return (q, n_len > 0);
    }

    if d_len == 1 {
        let d = den[0] as u128;
        let mut rem = 0u128;
        for idx in (0..n_len).rev() {
            let cur = (rem << 64) | (num[idx] as u128);
            q[idx] = (cur / d) as u64;
            rem = cur % d;
        }
        return (q, rem != 0);
    }

    // Knuth Algorithm D on stack buffers (max 9 limbs for shifted numerator, 4 for divisor).
    let shift = den[d_len - 1].leading_zeros();
    let mut vn = [0u64; 4];
    let mut un = [0u64; 9];

    if shift == 0 {
        vn[..d_len].copy_from_slice(&den[..d_len]);
        un[..n_len].copy_from_slice(&num[..n_len]);
    } else {
        let rshift = 64 - shift;
        for idx in (1..d_len).rev() {
            vn[idx] = (den[idx] << shift) | (den[idx - 1] >> rshift);
        }
        vn[0] = den[0] << shift;

        un[n_len] = num[n_len - 1] >> rshift;
        for idx in (1..n_len).rev() {
            un[idx] = (num[idx] << shift) | (num[idx - 1] >> rshift);
        }
        un[0] = num[0] << shift;
    }

    let vn_top = vn[d_len - 1] as u128;
    let vn_next = vn[d_len - 2] as u128;
    let m = n_len - d_len;

    for j in (0..=m).rev() {
        let top_limb = un[j + d_len] as u128;
        let next_limb = un[j + d_len - 1] as u128;
        let (mut qhat, mut rhat) = if top_limb >= vn_top {
            (u64::MAX as u128, next_limb + vn_top)
        } else {
            let num_hi = (top_limb << 64) | next_limb;
            (num_hi / vn_top, num_hi % vn_top)
        };

        while rhat < (1u128 << 64) && qhat * vn_next > ((rhat << 64) | (un[j + d_len - 2] as u128))
        {
            qhat -= 1;
            rhat += vn_top;
        }

        // Multiply and subtract qhat * vn from un[j..=j + d_len].
        // Since qhat <= 2^64 - 1, vn[i] <= 2^64 - 1, and borrow <= 2^64 - 1,
        // qhat * vn[i] + borrow <= 2^128 - 2^64 < u128::MAX.
        let mut borrow = 0u128;
        for i in 0..d_len {
            let prod = qhat * (vn[i] as u128) + borrow;
            let sub_lo = (prod as u64) as u128;
            let mut next_borrow = prod >> 64;
            let u_val = un[j + i] as u128;
            if u_val >= sub_lo {
                un[j + i] = (u_val - sub_lo) as u64;
            } else {
                un[j + i] = ((1u128 << 64) + u_val - sub_lo) as u64;
                next_borrow += 1;
            }
            borrow = next_borrow;
        }
        let top_u = un[j + d_len] as u128;
        if top_u < borrow {
            // qhat was 1 too large; add back vn.
            un[j + d_len] = top_u.wrapping_sub(borrow) as u64;
            qhat -= 1;
            let mut carry = 0u128;
            for i in 0..d_len {
                let sum = (un[j + i] as u128) + (vn[i] as u128) + carry;
                un[j + i] = sum as u64;
                carry = sum >> 64;
            }
            un[j + d_len] = un[j + d_len].wrapping_add(carry as u64);
        } else {
            un[j + d_len] = (top_u - borrow) as u64;
        }
        q[j] = qhat as u64;
    }

    let rem_nonzero = un[..d_len].iter().any(|&limb| limb != 0);
    (q, rem_nonzero)
}

/// Floor integer square root of a 512-bit unsigned integer (returning `(floor_sqrt, exact)`).
/// Assumes the true square root fits in `U256` (always true for all 512-bit inputs).
pub(crate) fn isqrt_u512(n: [u64; 8]) -> (U256, bool) {
    let mut top = 8usize;
    while top > 0 && n[top - 1] == 0 {
        top -= 1;
    }
    if top == 0 {
        return (U256::ZERO, true);
    }
    let bit_len = (top - 1) * 64 + (64 - n[top - 1].leading_zeros() as usize);
    let root_bits = bit_len.div_ceil(2);
    // Initial overestimate: 1 << root_bits (or U256::MAX if root_bits == 256).
    let mut x = if root_bits >= 256 {
        U256([u64::MAX; 4])
    } else {
        let mut limbs = [0u64; 4];
        limbs[root_bits / 64] = 1u64 << (root_bits % 64);
        U256(limbs)
    };

    loop {
        let d_len = x.active_limbs();
        let (q_arr, _) = div_rem_limbs(&n[..top], &x.0[..d_len]);
        // next = (x + q) >> 1, avoiding 256-bit overflow via carry.
        let mut sum = [0u64; 5];
        let mut carry = 0u128;
        for idx in 0..4 {
            let s = (x.0[idx] as u128) + (q_arr[idx] as u128) + carry;
            sum[idx] = s as u64;
            carry = s >> 64;
        }
        sum[4] = (q_arr[4] as u128 + carry) as u64;
        let next = U256([
            (sum[0] >> 1) | (sum[1] << 63),
            (sum[1] >> 1) | (sum[2] << 63),
            (sum[2] >> 1) | (sum[3] << 63),
            (sum[3] >> 1) | (sum[4] << 63),
        ]);
        if sum[4] >= 2 || next >= x {
            let sq = x.mul_full(x);
            let exact = sq == n;
            return (x, exact);
        }
        x = next;
    }
}

#[inline]
fn u512_fits_u256(arr: [u64; 8]) -> U256 {
    assert!(
        (arr[4] | arr[5] | arr[6] | arr[7]) == 0,
        "intermediate ScaleR quotient exceeded 256 bits"
    );
    U256([arr[0], arr[1], arr[2], arr[3]])
}

/// Signed-magnitude 256-bit exact integer (`|v| < 2^256`).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) struct I256 {
    pub neg: bool,
    pub mag: U256,
}

impl I256 {
    pub(crate) const ZERO: Self = Self {
        neg: false,
        mag: U256::ZERO,
    };

    #[inline]
    pub(crate) fn from_parts(neg: bool, mag: U256) -> Self {
        if mag.is_zero() {
            Self::ZERO
        } else {
            Self { neg, mag }
        }
    }

    #[inline]
    pub(crate) fn from_i128(v: i128) -> Self {
        if v == 0 {
            Self::ZERO
        } else if v < 0 {
            Self {
                neg: true,
                mag: U256::from_u128(v.unsigned_abs()),
            }
        } else {
            Self {
                neg: false,
                mag: U256::from_u128(v as u128),
            }
        }
    }

    #[inline]
    pub(crate) fn from_u256(mag: U256) -> Self {
        Self::from_parts(false, mag)
    }

    #[inline]
    pub(crate) fn is_zero(self) -> bool {
        self.mag.is_zero()
    }

    #[inline]
    pub(crate) fn is_positive(self) -> bool {
        !self.neg && !self.mag.is_zero()
    }

    #[inline]
    pub(crate) fn is_negative(self) -> bool {
        self.neg && !self.mag.is_zero()
    }

    #[inline]
    pub(crate) fn neg_val(self) -> Self {
        Self::from_parts(!self.neg, self.mag)
    }

    #[inline]
    pub(crate) fn abs_u256(self) -> U256 {
        self.mag
    }

    #[inline]
    pub(crate) fn add_val(self, rhs: Self) -> Self {
        if self.neg == rhs.neg {
            Self::from_parts(self.neg, self.mag.add_unchecked(rhs.mag))
        } else {
            match self.mag.cmp(&rhs.mag) {
                Ordering::Equal => Self::ZERO,
                Ordering::Greater => Self::from_parts(self.neg, self.mag.sub_assuming_ge(rhs.mag)),
                Ordering::Less => Self::from_parts(rhs.neg, rhs.mag.sub_assuming_ge(self.mag)),
            }
        }
    }

    #[inline]
    pub(crate) fn sub_val(self, rhs: Self) -> Self {
        self.add_val(rhs.neg_val())
    }

    /// Floor division by 2 (matching Python's `// 2`).
    #[inline]
    pub(crate) fn floor_div_2(self) -> Self {
        if self.is_zero() {
            return Self::ZERO;
        }
        let shifted = self.mag.shr1();
        if self.neg && (self.mag.0[0] & 1) != 0 {
            Self::from_parts(true, shifted.add_u64(1))
        } else {
            Self::from_parts(self.neg, shifted)
        }
    }

    pub(crate) fn from_bigint(val: &BigInt) -> Result<Self, String> {
        match val.sign() {
            Sign::NoSign => Ok(Self::ZERO),
            Sign::Plus => Ok(Self::from_parts(false, U256::from_bigint(val)?)),
            Sign::Minus => Ok(Self::from_parts(true, U256::from_bigint(&(-val))?)),
        }
    }

    pub(crate) fn to_bigint(self) -> BigInt {
        if self.is_zero() {
            BigInt::zero()
        } else if self.neg {
            -self.mag.to_bigint()
        } else {
            self.mag.to_bigint()
        }
    }
}

impl Ord for I256 {
    #[inline]
    fn cmp(&self, other: &Self) -> Ordering {
        match (self.neg, other.neg) {
            (true, false) => Ordering::Less,
            (false, true) => Ordering::Greater,
            (false, false) => self.mag.cmp(&other.mag),
            (true, true) => other.mag.cmp(&self.mag),
        }
    }
}

impl PartialOrd for I256 {
    #[inline]
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

/// Format an `I256` scaled by `S = 10^55` exactly like Python's `R.bounds()` decimal string.
pub(crate) fn format_scale_decimal(val: I256) -> String {
    let sign = if val.is_negative() { "-" } else { "" };
    let abs_big = val.mag.to_bigint();
    let s = scale_bigint();
    let int_part = &abs_big / &s;
    let frac_part = &abs_big % &s;
    format!("{sign}{int_part}.{:0>55}", frac_part.to_string())
}

// ---------------------------------------------------------------------------
// Outward Fixed-Point Real Interval `ScaleR` (`[lo / 10^55, hi / 10^55]`)
// ---------------------------------------------------------------------------

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) struct ScaleR {
    pub lo: I256,
    pub hi: I256,
}

#[inline]
fn signed_prod_512(a: I256, b: I256) -> (bool, [u64; 8]) {
    let mag = a.mag.mul_full(b.mag);
    let zero = mag.iter().all(|&l| l == 0);
    (!zero && (a.neg ^ b.neg), mag)
}

#[inline]
fn cmp_signed_512(a: (bool, [u64; 8]), b: (bool, [u64; 8])) -> Ordering {
    match (a.0, b.0) {
        (true, false) => Ordering::Less,
        (false, true) => Ordering::Greater,
        (false, false) => {
            for idx in (0..8).rev() {
                match a.1[idx].cmp(&b.1[idx]) {
                    Ordering::Equal => continue,
                    ord => return ord,
                }
            }
            Ordering::Equal
        }
        (true, true) => {
            for idx in (0..8).rev() {
                match b.1[idx].cmp(&a.1[idx]) {
                    Ordering::Equal => continue,
                    ord => return ord,
                }
            }
            Ordering::Equal
        }
    }
}

#[inline]
fn div_floor_by_scale(val: (bool, [u64; 8])) -> I256 {
    let (q_arr, rem_nz) = div_rem_limbs(&val.1, &SCALE_LIMBS);
    let mut q = u512_fits_u256(q_arr);
    if val.0 && rem_nz {
        q = q.add_u64(1);
    }
    I256::from_parts(val.0, q)
}

#[inline]
fn div_ceil_by_scale(val: (bool, [u64; 8])) -> I256 {
    let (q_arr, rem_nz) = div_rem_limbs(&val.1, &SCALE_LIMBS);
    let mut q = u512_fits_u256(q_arr);
    if !val.0 && rem_nz {
        q = q.add_u64(1);
    }
    I256::from_parts(val.0, q)
}

impl ScaleR {
    pub(crate) const ZERO: Self = Self {
        lo: I256::ZERO,
        hi: I256::ZERO,
    };

    pub(crate) const ONE: Self = Self {
        lo: I256 {
            neg: false,
            mag: SCALE_U256,
        },
        hi: I256 {
            neg: false,
            mag: SCALE_U256,
        },
    };

    #[inline]
    pub(crate) fn from_raw(lo: I256, hi: I256) -> Self {
        debug_assert!(lo <= hi, "ScaleR inverted endpoints");
        Self { lo, hi }
    }

    #[inline]
    pub(crate) fn from_int(v: i128) -> Self {
        if v == 0 {
            return Self::ZERO;
        }
        let neg = v < 0;
        let mag_u = U256::from_u128(v.unsigned_abs());
        let prod = mag_u.mul_scale();
        let q = u512_fits_u256(prod);
        let x = I256::from_parts(neg, q);
        Self { lo: x, hi: x }
    }

    /// Outward enclosure of an exact `BigRational`.
    pub(crate) fn from_rational(q: &BigRational) -> Result<Self, String> {
        let num = q.numer() * scale_bigint();
        let den = q.denom();
        let lo = I256::from_bigint(&div_floor_bigint(&num, den))?;
        let hi = I256::from_bigint(&div_ceil_bigint(&num, den))?;
        Ok(Self { lo, hi })
    }

    /// Outward enclosure of `num / den` (`den > 0`).
    pub(crate) fn from_ratio_bigint(num: &BigInt, den: &BigInt) -> Result<Self, String> {
        if !den.is_positive() {
            return Err("ScaleR::from_ratio_bigint requires positive denominator".to_string());
        }
        let scaled = num * scale_bigint();
        let lo = I256::from_bigint(&div_floor_bigint(&scaled, den))?;
        let hi = I256::from_bigint(&div_ceil_bigint(&scaled, den))?;
        Ok(Self { lo, hi })
    }

    /// Outward enclosure of `num / den` for `i128` (`den > 0`).
    pub(crate) fn from_ratio_i128(num: i128, den: i128) -> Result<Self, String> {
        if den <= 0 {
            return Err("ScaleR::from_ratio_i128 requires positive denominator".to_string());
        }
        let neg = num < 0;
        let mag_u = U256::from_u128(num.unsigned_abs());
        let scaled = mag_u.mul_scale();
        let den_limbs = [den as u64, ((den as u128) >> 64) as u64];
        let (q_arr, rem_nz) = div_rem_limbs(&scaled, &den_limbs);
        let q = u512_fits_u256(q_arr);
        let lo = if neg && rem_nz {
            I256::from_parts(true, q.add_u64(1))
        } else {
            I256::from_parts(neg, q)
        };
        let hi = if !neg && rem_nz {
            I256::from_parts(false, q.add_u64(1))
        } else {
            I256::from_parts(neg, q)
        };
        Ok(Self { lo, hi })
    }

    /// Outward enclosure of `[a, b]` from exact rationals.
    pub(crate) fn from_rational_pair(a: &BigRational, b: &BigRational) -> Result<Self, String> {
        let s = scale_bigint();
        let lo_num = a.numer() * &s;
        let hi_num = b.numer() * &s;
        let lo = I256::from_bigint(&div_floor_bigint(&lo_num, a.denom()))?;
        let hi = I256::from_bigint(&div_ceil_bigint(&hi_num, b.denom()))?;
        if lo > hi {
            return Err("ScaleR::from_rational_pair inverted interval".to_string());
        }
        Ok(Self { lo, hi })
    }

    pub(crate) fn from_decimal_str(raw: &str) -> Result<Self, String> {
        let q = parse_decimal_rational(raw)?;
        Self::from_rational(&q)
    }

    /// Parse a decimal string that lies exactly on the `10^-55` grid into an exact `I256`.
    pub(crate) fn parse_exact_grid(raw: &str) -> Result<I256, String> {
        let q = parse_decimal_rational(raw)?;
        let scaled = q * BigRational::from_integer(scale_bigint());
        if !scaled.denom().is_one() {
            return Err(format!("decimal string {raw:?} is not on the 10^-55 grid"));
        }
        I256::from_bigint(scaled.numer())
    }

    #[inline]
    pub(crate) fn exact_mid(self) -> Self {
        let k = self.lo.add_val(self.hi).floor_div_2();
        Self { lo: k, hi: k }
    }

    #[inline]
    pub(crate) fn max_abs(self) -> U256 {
        self.lo.abs_u256().max(self.hi.abs_u256())
    }

    #[inline]
    pub(crate) fn sqrt(self) -> Result<Self, String> {
        if self.lo.is_negative() {
            return Err(format!(
                "ScaleR::sqrt called on interval with negative lower endpoint {}",
                format_scale_decimal(self.lo)
            ));
        }
        let (lo_root, _) = isqrt_u512(self.lo.mag.mul_scale());
        let (hi_root, exact) = isqrt_u512(self.hi.mag.mul_scale());
        let hi = if exact { hi_root } else { hi_root.add_u64(1) };
        Ok(Self {
            lo: I256::from_u256(lo_root),
            hi: I256::from_u256(hi),
        })
    }

    #[inline]
    pub(crate) fn checked_div(self, rhs: Self) -> Result<Self, String> {
        if !rhs.lo.is_positive() {
            return Err(format!(
                "ScaleR division by nonpositive interval [{}, {}]",
                format_scale_decimal(rhs.lo),
                format_scale_decimal(rhs.hi)
            ));
        }
        let hi_len = rhs.hi.mag.active_limbs();
        let lo_len = rhs.lo.mag.active_limbs();
        let (r_lo_arr, _) = div_rem_limbs(&SCALE_SQ_LIMBS, &rhs.hi.mag.0[..hi_len]);
        let (r_hi_arr, rem_nz) = div_rem_limbs(&SCALE_SQ_LIMBS, &rhs.lo.mag.0[..lo_len]);
        let r_lo = u512_fits_u256(r_lo_arr);
        let r_hi_base = u512_fits_u256(r_hi_arr);
        let r_hi = if rem_nz {
            r_hi_base.add_u64(1)
        } else {
            r_hi_base
        };
        let recip = Self {
            lo: I256::from_u256(r_lo),
            hi: I256::from_u256(r_hi),
        };
        Ok(self * recip)
    }

    pub(crate) fn bounds_decimal(self) -> (String, String) {
        (format_scale_decimal(self.lo), format_scale_decimal(self.hi))
    }

    pub(crate) fn lo_rational(self) -> BigRational {
        BigRational::new(self.lo.to_bigint(), scale_bigint())
    }

    pub(crate) fn hi_rational(self) -> BigRational {
        BigRational::new(self.hi.to_bigint(), scale_bigint())
    }

    #[inline]
    pub(crate) fn contains_zero(self) -> bool {
        !self.lo.is_positive() && !self.hi.is_negative()
    }
}

impl Add for ScaleR {
    type Output = Self;
    #[inline]
    fn add(self, rhs: Self) -> Self {
        Self {
            lo: self.lo.add_val(rhs.lo),
            hi: self.hi.add_val(rhs.hi),
        }
    }
}

impl Neg for ScaleR {
    type Output = Self;
    #[inline]
    fn neg(self) -> Self {
        Self {
            lo: self.hi.neg_val(),
            hi: self.lo.neg_val(),
        }
    }
}

impl Sub for ScaleR {
    type Output = Self;
    #[inline]
    fn sub(self, rhs: Self) -> Self {
        self + (-rhs)
    }
}

impl Mul for ScaleR {
    type Output = Self;
    #[inline]
    fn mul(self, rhs: Self) -> Self {
        let p0 = signed_prod_512(self.lo, rhs.lo);
        let p1 = signed_prod_512(self.lo, rhs.hi);
        let p2 = signed_prod_512(self.hi, rhs.lo);
        let p3 = signed_prod_512(self.hi, rhs.hi);
        let mut min_p = p0;
        let mut max_p = p0;
        for p in [p1, p2, p3] {
            if cmp_signed_512(p, min_p) == Ordering::Less {
                min_p = p;
            }
            if cmp_signed_512(p, max_p) == Ordering::Greater {
                max_p = p;
            }
        }
        Self {
            lo: div_floor_by_scale(min_p),
            hi: div_ceil_by_scale(max_p),
        }
    }
}

impl Div for ScaleR {
    type Output = Self;
    #[inline]
    fn div(self, rhs: Self) -> Self {
        self.checked_div(rhs)
            .expect("ScaleR division by nonpositive interval")
    }
}

// ---------------------------------------------------------------------------
// Complex Interval `ScaleZ`
// ---------------------------------------------------------------------------

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) struct ScaleZ {
    pub r: ScaleR,
    pub i: ScaleR,
}

impl ScaleZ {
    pub(crate) const ZERO: Self = Self {
        r: ScaleR::ZERO,
        i: ScaleR::ZERO,
    };

    pub(crate) const ONE: Self = Self {
        r: ScaleR::ONE,
        i: ScaleR::ZERO,
    };

    pub(crate) const IMAG: Self = Self {
        r: ScaleR::ZERO,
        i: ScaleR::ONE,
    };

    #[inline]
    pub(crate) fn new(r: ScaleR, i: ScaleR) -> Self {
        Self { r, i }
    }

    #[inline]
    pub(crate) fn from_re(r: ScaleR) -> Self {
        Self { r, i: ScaleR::ZERO }
    }

    #[inline]
    pub(crate) fn from_int(re: i128, im: i128) -> Self {
        Self {
            r: ScaleR::from_int(re),
            i: ScaleR::from_int(im),
        }
    }

    #[inline]
    pub(crate) fn conj(self) -> Self {
        Self {
            r: self.r,
            i: -self.i,
        }
    }

    #[inline]
    pub(crate) fn abs2(self) -> ScaleR {
        self.r * self.r + self.i * self.i
    }

    #[inline]
    pub(crate) fn div_real(self, d: ScaleR) -> Self {
        Self {
            r: self.r / d,
            i: self.i / d,
        }
    }

    #[inline]
    pub(crate) fn checked_div_real(self, d: ScaleR) -> Result<Self, String> {
        Ok(Self {
            r: self.r.checked_div(d)?,
            i: self.i.checked_div(d)?,
        })
    }

    #[inline]
    pub(crate) fn mul_real(self, s: ScaleR) -> Self {
        Self {
            r: self.r * s,
            i: self.i * s,
        }
    }

    #[inline]
    pub(crate) fn real_inner(self, other: Self) -> ScaleR {
        self.r * other.r + self.i * other.i
    }

    #[inline]
    pub(crate) fn l1_upper_u256(self) -> U256 {
        self.r.max_abs().add_unchecked(self.i.max_abs())
    }
}

impl Add for ScaleZ {
    type Output = Self;
    #[inline]
    fn add(self, rhs: Self) -> Self {
        Self {
            r: self.r + rhs.r,
            i: self.i + rhs.i,
        }
    }
}

impl Neg for ScaleZ {
    type Output = Self;
    #[inline]
    fn neg(self) -> Self {
        Self {
            r: -self.r,
            i: -self.i,
        }
    }
}

impl Sub for ScaleZ {
    type Output = Self;
    #[inline]
    fn sub(self, rhs: Self) -> Self {
        Self {
            r: self.r - rhs.r,
            i: self.i - rhs.i,
        }
    }
}

impl Mul for ScaleZ {
    type Output = Self;
    #[inline]
    fn mul(self, rhs: Self) -> Self {
        Self {
            r: self.r * rhs.r - self.i * rhs.i,
            i: self.r * rhs.i + self.i * rhs.r,
        }
    }
}

#[inline]
pub(crate) fn dot_z(a: &[ScaleZ], b: &[ScaleZ]) -> ScaleZ {
    debug_assert_eq!(a.len(), b.len());
    let mut acc = ScaleZ::ZERO;
    for (x, y) in a.iter().zip(b.iter()) {
        acc = acc + x.conj() * *y;
    }
    acc
}

pub(crate) fn norm2_z(a: &[ScaleZ]) -> ScaleR {
    let mut acc = ScaleR::ZERO;
    for x in a {
        acc = acc + x.abs2();
    }
    acc
}

pub(crate) fn omega_roots() -> Result<[ScaleZ; 3], String> {
    let half = ScaleR::from_int(1).checked_div(ScaleR::from_int(2))?;
    let rt3_half = ScaleR::from_int(3)
        .sqrt()?
        .checked_div(ScaleR::from_int(2))?;
    let omega = ScaleZ::new(-half, rt3_half);
    Ok([ScaleZ::ONE, omega, omega.conj()])
}

// ---------------------------------------------------------------------------
// Unbounded BigInt-backed Interval `BigR` / `BigZ` (for unscaled ~10^10 states)
// ---------------------------------------------------------------------------

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct BigR {
    pub lo: BigInt,
    pub hi: BigInt,
}

impl BigR {
    pub(crate) fn zero() -> Self {
        Self {
            lo: BigInt::zero(),
            hi: BigInt::zero(),
        }
    }

    pub(crate) fn from_scale_r(x: ScaleR) -> Self {
        Self {
            lo: x.lo.to_bigint(),
            hi: x.hi.to_bigint(),
        }
    }

    pub(crate) fn from_int(v: i128) -> Self {
        let s = BigInt::from(v) * scale_bigint();
        Self {
            lo: s.clone(),
            hi: s,
        }
    }

    pub(crate) fn add(&self, rhs: &Self) -> Self {
        Self {
            lo: &self.lo + &rhs.lo,
            hi: &self.hi + &rhs.hi,
        }
    }

    pub(crate) fn neg(&self) -> Self {
        Self {
            lo: -&self.hi,
            hi: -&self.lo,
        }
    }

    pub(crate) fn sub(&self, rhs: &Self) -> Self {
        Self {
            lo: &self.lo - &rhs.hi,
            hi: &self.hi - &rhs.lo,
        }
    }

    pub(crate) fn mul(&self, rhs: &Self) -> Self {
        let s = scale_bigint();
        let prods = [
            &self.lo * &rhs.lo,
            &self.lo * &rhs.hi,
            &self.hi * &rhs.lo,
            &self.hi * &rhs.hi,
        ];
        let min_p = prods.iter().min().expect("4 products");
        let max_p = prods.iter().max().expect("4 products");
        Self {
            lo: div_floor_bigint(min_p, &s),
            hi: div_ceil_bigint(max_p, &s),
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct BigZ {
    pub r: BigR,
    pub i: BigR,
}

impl BigZ {
    pub(crate) fn zero() -> Self {
        Self {
            r: BigR::zero(),
            i: BigR::zero(),
        }
    }

    pub(crate) fn from_scale_z(z: ScaleZ) -> Self {
        Self {
            r: BigR::from_scale_r(z.r),
            i: BigR::from_scale_r(z.i),
        }
    }

    pub(crate) fn from_int(re: i128, im: i128) -> Self {
        Self {
            r: BigR::from_int(re),
            i: BigR::from_int(im),
        }
    }

    pub(crate) fn conj(&self) -> Self {
        Self {
            r: self.r.clone(),
            i: self.i.neg(),
        }
    }

    pub(crate) fn add(&self, rhs: &Self) -> Self {
        Self {
            r: self.r.add(&rhs.r),
            i: self.i.add(&rhs.i),
        }
    }

    pub(crate) fn mul(&self, rhs: &Self) -> Self {
        Self {
            r: self.r.mul(&rhs.r).sub(&self.i.mul(&rhs.i)),
            i: self.r.mul(&rhs.i).add(&self.i.mul(&rhs.r)),
        }
    }

    pub(crate) fn abs2(&self) -> BigR {
        self.r.mul(&self.r).add(&self.i.mul(&self.i))
    }
}

/// Exact homogeneous quartic agreement upper bound matching `strongest.py::upper(u, v, state)`
/// and `tip.py`'s trial check (handles unscaled Gaussian integer coordinates up to `10^10`).
pub(crate) fn upper_unscaled_state(
    rays: &[[ScaleZ; 6]],
    state: &[(i128, i128); 6],
) -> Result<BigRational, String> {
    let mut norm = BigInt::zero();
    let mut x = Vec::with_capacity(6);
    for &(re, im) in state {
        let re_b = BigInt::from(re);
        let im_b = BigInt::from(im);
        norm += &re_b * &re_b + &im_b * &im_b;
        x.push(BigZ::from_int(re, im));
    }
    if norm.is_zero() {
        return Err("zero trial state vector".to_string());
    }
    let mut total = BigR::zero();
    for ray in rays {
        let mut amp = BigZ::zero();
        for (ry, sx) in ray.iter().zip(x.iter()) {
            let rz = BigZ::from_scale_z(*ry);
            amp = amp.add(&rz.conj().mul(sx));
        }
        let p = amp.abs2();
        total = total.add(&p.mul(&p));
    }
    let den = BigInt::from(3u32) * scale_bigint() * &norm * &norm;
    Ok(BigRational::new(total.hi, den))
}

// ---------------------------------------------------------------------------
// Exact Rational Matrix Inversion & Real Interval LDL Pivots
// ---------------------------------------------------------------------------

/// Invert the exact rational midpoint matrix of `mat` via Gauss-Jordan elimination and enclose
/// the inverse entries into `ScaleR`. Matches `local_boundary.py::inv_rational`.
pub(crate) fn inv_rational_matrix(mat: &[Vec<ScaleR>]) -> Result<Vec<Vec<ScaleR>>, String> {
    let n = mat.len();
    let s = scale_bigint();
    let mut aug: Vec<Vec<BigRational>> = Vec::with_capacity(n);
    for (i, row) in mat.iter().enumerate() {
        if row.len() != n {
            return Err("inv_rational_matrix: non-square matrix".to_string());
        }
        let mut line = Vec::with_capacity(2 * n);
        for &val in row {
            let mid = val.exact_mid().lo.to_bigint();
            line.push(BigRational::new(mid, s.clone()));
        }
        for j in 0..n {
            line.push(if i == j {
                BigRational::one()
            } else {
                BigRational::zero()
            });
        }
        aug.push(line);
    }

    for i in 0..n {
        let pivot_row = (i..n)
            .find(|&j| !aug[j][i].is_zero())
            .ok_or_else(|| format!("inv_rational_matrix: singular matrix at col {i}"))?;
        if pivot_row != i {
            aug.swap(i, pivot_row);
        }
        let pivot = aug[i][i].clone();
        for col in 0..2 * n {
            aug[i][col] = &aug[i][col] / &pivot;
        }
        let pivot_line = aug[i].clone();
        for j in 0..n {
            if j != i {
                let factor = aug[j][i].clone();
                if !factor.is_zero() {
                    for col in 0..2 * n {
                        aug[j][col] = &aug[j][col] - &factor * &pivot_line[col];
                    }
                }
            }
        }
    }

    let mut out = vec![vec![ScaleR::ZERO; n]; n];
    for i in 0..n {
        for j in 0..n {
            out[i][j] = ScaleR::from_rational(&aug[i][n + j])?;
        }
    }
    Ok(out)
}

/// Real symmetric interval LDL elimination verifying all pivots strictly positive (`lo > 0`).
/// Matches `local_boundary.py::pd_pivots`.
pub(crate) fn pd_pivots(mat: &[Vec<ScaleR>]) -> Result<Vec<ScaleR>, String> {
    let n = mat.len();
    let mut k = mat.to_vec();
    let mut pivots = Vec::with_capacity(n);
    for i in 0..n {
        if !k[i][i].lo.is_positive() {
            return Err(format!(
                "pd_pivots failed at pivot {i}/{n}: lo={}",
                format_scale_decimal(k[i][i].lo)
            ));
        }
        let diag = k[i][i];
        pivots.push(diag);
        for j in (i + 1)..n {
            let kj_i = k[j][i];
            for l in (i + 1)..=j {
                let prod = (kj_i * k[l][i]).checked_div(diag)?;
                let updated = k[j][l] - prod;
                k[j][l] = updated;
                k[l][j] = updated;
            }
        }
    }
    Ok(pivots)
}

// ---------------------------------------------------------------------------
// Bivariate Taylor Jets over `ScaleZ` (`Jet2`: 6 terms, `Jet3`: 10 terms)
// ---------------------------------------------------------------------------

/// Order-2 bivariate Taylor jet indexed by `((0,0),(1,0),(0,1),(2,0),(1,1),(0,2))`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) struct Jet2 {
    pub c: [ScaleZ; 6],
}

const JET2_CONVOL: &[(usize, usize, usize)] = &[
    (0, 0, 0),
    (0, 1, 1),
    (0, 2, 2),
    (0, 3, 3),
    (0, 4, 4),
    (0, 5, 5),
    (1, 0, 1),
    (1, 1, 3),
    (1, 2, 4),
    (2, 0, 2),
    (2, 1, 4),
    (2, 2, 5),
    (3, 0, 3),
    (4, 0, 4),
    (5, 0, 5),
];

impl Jet2 {
    pub(crate) const ZERO: Self = Self {
        c: [ScaleZ::ZERO; 6],
    };

    pub(crate) fn term(z: ScaleZ, idx: usize) -> Self {
        let mut out = Self::ZERO;
        out.c[idx] = z;
        out
    }

    pub(crate) fn conj(self) -> Self {
        let mut out = Self::ZERO;
        for i in 0..6 {
            out.c[i] = self.c[i].conj();
        }
        out
    }

    pub(crate) fn scale(self, z: ScaleZ) -> Self {
        let mut out = Self::ZERO;
        for i in 0..6 {
            out.c[i] = self.c[i] * z;
        }
        out
    }

    pub(crate) fn div_real(self, d: ScaleR) -> Result<Self, String> {
        let mut out = Self::ZERO;
        for i in 0..6 {
            out.c[i] = self.c[i].checked_div_real(d)?;
        }
        Ok(out)
    }
}

impl Add for Jet2 {
    type Output = Self;
    fn add(self, rhs: Self) -> Self {
        let mut out = Self::ZERO;
        for i in 0..6 {
            out.c[i] = self.c[i] + rhs.c[i];
        }
        out
    }
}

impl Neg for Jet2 {
    type Output = Self;
    fn neg(self) -> Self {
        let mut out = Self::ZERO;
        for i in 0..6 {
            out.c[i] = -self.c[i];
        }
        out
    }
}

impl Sub for Jet2 {
    type Output = Self;
    fn sub(self, rhs: Self) -> Self {
        self + (-rhs)
    }
}

impl Mul for Jet2 {
    type Output = Self;
    fn mul(self, rhs: Self) -> Self {
        let mut out = Self::ZERO;
        for &(i, j, k) in JET2_CONVOL {
            out.c[k] = out.c[k] + self.c[i] * rhs.c[j];
        }
        out
    }
}

/// Order-3 bivariate Taylor jet indexed by
/// `((0,0),(1,0),(0,1),(2,0),(1,1),(0,2),(3,0),(2,1),(1,2),(0,3))`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) struct Jet3 {
    pub v: [ScaleZ; 10],
}

pub(crate) const JET3_POWERS: [(usize, usize); 10] = [
    (0, 0),
    (1, 0),
    (0, 1),
    (2, 0),
    (1, 1),
    (0, 2),
    (3, 0),
    (2, 1),
    (1, 2),
    (0, 3),
];

const JET3_CONVOL: &[(usize, usize, usize)] = &[
    // i=0 (0,0)
    (0, 0, 0),
    (0, 1, 1),
    (0, 2, 2),
    (0, 3, 3),
    (0, 4, 4),
    (0, 5, 5),
    (0, 6, 6),
    (0, 7, 7),
    (0, 8, 8),
    (0, 9, 9),
    // i=1 (1,0)
    (1, 0, 1),
    (1, 1, 3),
    (1, 2, 4),
    (1, 3, 6),
    (1, 4, 7),
    (1, 5, 8),
    // i=2 (0,1)
    (2, 0, 2),
    (2, 1, 4),
    (2, 2, 5),
    (2, 3, 7),
    (2, 4, 8),
    (2, 5, 9),
    // i=3 (2,0)
    (3, 0, 3),
    (3, 1, 6),
    (3, 2, 7),
    // i=4 (1,1)
    (4, 0, 4),
    (4, 1, 7),
    (4, 2, 8),
    // i=5 (0,2)
    (5, 0, 5),
    (5, 1, 8),
    (5, 2, 9),
    // i=6..9
    (6, 0, 6),
    (7, 0, 7),
    (8, 0, 8),
    (9, 0, 9),
];

impl Jet3 {
    pub(crate) const ZERO: Self = Self {
        v: [ScaleZ::ZERO; 10],
    };

    pub(crate) fn constant(z: ScaleZ, idx: usize) -> Self {
        let mut out = Self::ZERO;
        out.v[idx] = z;
        out
    }

    pub(crate) fn conj(self) -> Self {
        let mut out = Self::ZERO;
        for i in 0..10 {
            out.v[i] = self.v[i].conj();
        }
        out
    }

    pub(crate) fn re(self) -> Self {
        let mut out = Self::ZERO;
        for i in 0..10 {
            out.v[i] = ScaleZ::from_re(self.v[i].r);
        }
        out
    }

    pub(crate) fn im(self) -> Self {
        let mut out = Self::ZERO;
        for i in 0..10 {
            out.v[i] = ScaleZ::from_re(self.v[i].i);
        }
        out
    }

    pub(crate) fn scale(self, z: ScaleZ) -> Self {
        let mut out = Self::ZERO;
        for i in 0..10 {
            out.v[i] = self.v[i] * z;
        }
        out
    }

    pub(crate) fn div_real(self, d: ScaleR) -> Result<Self, String> {
        let mut out = Self::ZERO;
        for i in 0..10 {
            out.v[i] = self.v[i].checked_div_real(d)?;
        }
        Ok(out)
    }

    pub(crate) fn power_index(a: usize, b: usize) -> usize {
        match (a, b) {
            (0, 0) => 0,
            (1, 0) => 1,
            (0, 1) => 2,
            (2, 0) => 3,
            (1, 1) => 4,
            (0, 2) => 5,
            (3, 0) => 6,
            (2, 1) => 7,
            (1, 2) => 8,
            (0, 3) => 9,
            _ => panic!("invalid Jet3 derivative order ({a}, {b})"),
        }
    }

    pub(crate) fn derivative(self, a: usize, b: usize) -> ScaleR {
        let idx = Self::power_index(a, b);
        let fac: i128 = factorial_small(a) * factorial_small(b);
        self.v[idx].r * ScaleR::from_int(fac)
    }

    /// Real power expansion (`e = -1`: `v^-1`, `e = 1`: `v^(1/2)`, `e = -2`: `v^(-1/2)`).
    /// Matches `centered_caps.py::pw`.
    pub(crate) fn pw(self, exp_code: i32) -> Result<Self, String> {
        let n = self.v[0].r;
        if !n.lo.is_positive() {
            return Err("Jet3::pw called with nonpositive constant term".to_string());
        }
        let mut x = self;
        x.v[0] = ScaleZ::ZERO;
        x = x.div_real(n)?;
        let x2 = x * x;
        let x3 = x2 * x;
        let one = Self::constant(ScaleZ::ONE, 0);
        match exp_code {
            -1 => (one - x + x2 - x3).div_real(n),
            1 => {
                let s = n.sqrt()?;
                let term = one + x.div_real(ScaleR::from_int(2))?
                    - x2.div_real(ScaleR::from_int(8))?
                    + x3.div_real(ScaleR::from_int(16))?;
                Ok(term.scale(ScaleZ::from_re(s)))
            }
            -2 => {
                let s = n.sqrt()?;
                let term = one - x.div_real(ScaleR::from_int(2))?
                    + x2.scale(ScaleZ::from_int(3, 0))
                        .div_real(ScaleR::from_int(8))?
                    - x3.scale(ScaleZ::from_int(5, 0))
                        .div_real(ScaleR::from_int(16))?;
                term.div_real(s)
            }
            other => Err(format!("unsupported Jet3::pw exponent code {other}")),
        }
    }
}

fn factorial_small(n: usize) -> i128 {
    match n {
        0 | 1 => 1,
        2 => 2,
        3 => 6,
        _ => panic!("factorial_small out of range: {n}"),
    }
}

impl Add for Jet3 {
    type Output = Self;
    fn add(self, rhs: Self) -> Self {
        let mut out = Self::ZERO;
        for i in 0..10 {
            out.v[i] = self.v[i] + rhs.v[i];
        }
        out
    }
}

impl Neg for Jet3 {
    type Output = Self;
    fn neg(self) -> Self {
        let mut out = Self::ZERO;
        for i in 0..10 {
            out.v[i] = -self.v[i];
        }
        out
    }
}

impl Sub for Jet3 {
    type Output = Self;
    fn sub(self, rhs: Self) -> Self {
        self + (-rhs)
    }
}

impl Mul for Jet3 {
    type Output = Self;
    fn mul(self, rhs: Self) -> Self {
        let mut out = Self::ZERO;
        for &(i, j, k) in JET3_CONVOL {
            out.v[k] = out.v[k] + self.v[i] * rhs.v[j];
        }
        out
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn isqrt_u512_handles_max_512_bit_boundary_without_overflow() {
        let u256_max = U256([u64::MAX; 4]);
        assert_eq!(isqrt_u512([u64::MAX; 8]), (u256_max, false));
        assert_eq!(
            isqrt_u512([
                u64::MAX - 1,
                u64::MAX,
                u64::MAX,
                u64::MAX,
                u64::MAX,
                u64::MAX,
                u64::MAX,
                u64::MAX,
            ]),
            (u256_max, false)
        );
        let max_sq = u256_max.mul_full(u256_max);
        assert_eq!(isqrt_u512(max_sq), (u256_max, true));

        let mut max_sq_minus_1 = max_sq;
        max_sq_minus_1[0] -= 1;
        assert_eq!(
            isqrt_u512(max_sq_minus_1),
            (U256([u64::MAX - 1, u64::MAX, u64::MAX, u64::MAX]), false)
        );
        assert_eq!(isqrt_u512([0; 8]), (U256::ZERO, true));
        assert_eq!(isqrt_u512([1, 0, 0, 0, 0, 0, 0, 0]), (U256::ONE, true));
    }
}
