//! Stack-allocated 256-bit / 384-bit pure-integer outward-rounded interval arithmetic
//! (`S = 10^55`), `BigInt`-backed fallback intervals (`BigR`, `BigZ`), and certified
//! zero-float trigonometric enclosures (`cos_cycles`, `sin_cycles`, `exp_2pi_i`).
//!
//! Zero floating-point operations (binary32/binary64) anywhere in this module.

use std::cmp::Ordering;
use std::ops::{Add, Div, Mul, Neg, Sub};
use std::sync::OnceLock;

use num_bigint::{BigInt, Sign};
use num_rational::BigRational;
use num_traits::{One, Signed, Zero};

/// Decimal scale `S = 10^55` in little-endian 64-bit limbs (`3` nonzero limbs).
pub const SCALE_LIMBS: [u64; 3] = [
    0xb680_0000_0000_0000,
    0xb2ff_fa5a_71fb_a0e7,
    0x0068_67a5_a867_f103,
];

/// `S = 10^55` as `U256`.
pub const SCALE_U256: U256 = U256([SCALE_LIMBS[0], SCALE_LIMBS[1], SCALE_LIMBS[2], 0]);

/// `S^2 = 10^110` in little-endian 64-bit limbs (`6` limbs).
pub const SCALE_SQ_LIMBS: [u64; 6] = [
    0x0000_0000_0000_0000,
    0xdd1a_4000_0000_0000,
    0xdc59_61bf_cc9f_54da,
    0xf505_440c_c75c_abab,
    0xfbb7_af52_d1bc_1667,
    0x0000_2a94_608f_8d29,
];

pub fn scale_bigint() -> BigInt {
    BigInt::from(10u32).pow(55)
}

/// Floor division `floor(a / b)` matching mathematical floor for all signs (`b != 0`).
pub fn div_floor_bigint(a: &BigInt, b: &BigInt) -> BigInt {
    assert!(!b.is_zero(), "div_floor_bigint: division by zero");
    let q = a / b;
    let r = a % b;
    if !r.is_zero() && (r.sign() != b.sign()) {
        q - BigInt::one()
    } else {
        q
    }
}

/// Ceiling division `ceil(a / b)` for all signs (`b != 0`).
pub fn div_ceil_bigint(a: &BigInt, b: &BigInt) -> BigInt {
    -div_floor_bigint(&(-a), b)
}

/// Parse an exact rational or decimal/scientific string (e.g. `"-7/3"`, `"0.125"`, `"-1.25e-3"`).
pub fn parse_decimal_rational(raw: &str) -> Result<BigRational, String> {
    let s = raw.trim();
    if s.is_empty() {
        return Err("empty rational/decimal string".to_string());
    }
    if let Some((num_str, den_str)) = s.split_once('/') {
        let num: BigInt = num_str
            .trim()
            .parse()
            .map_err(|e| format!("invalid fraction numerator {num_str:?}: {e}"))?;
        let den: BigInt = den_str
            .trim()
            .parse()
            .map_err(|e| format!("invalid fraction denominator {den_str:?}: {e}"))?;
        if den.is_zero() {
            return Err("zero denominator in fraction".to_string());
        }
        return Ok(BigRational::new(num, den));
    }

    let (mantissa, exp_str) = match s.find(['e', 'E']) {
        Some(idx) => (&s[..idx], Some(&s[idx + 1..])),
        None => (s, None),
    };
    let exp: i32 = match exp_str {
        Some(e_raw) => e_raw
            .trim()
            .parse::<i32>()
            .map_err(|e| format!("invalid exponent {e_raw:?}: {e}"))?,
        None => 0,
    };
    if exp.unsigned_abs() > 10_000 {
        return Err(format!("decimal exponent {exp} exceeds 10000 budget"));
    }

    let (neg, unsigned_mant) = if let Some(rest) = mantissa.strip_prefix('-') {
        (true, rest)
    } else if let Some(rest) = mantissa.strip_prefix('+') {
        (false, rest)
    } else {
        (false, mantissa)
    };

    let (int_part, frac_part) = match unsigned_mant.split_once('.') {
        Some((i, f)) => (i, f),
        None => (unsigned_mant, ""),
    };
    if int_part.is_empty() && frac_part.is_empty() {
        return Err(format!("missing digits in decimal {raw:?}"));
    }
    if !int_part.bytes().all(|b| b.is_ascii_digit())
        || !frac_part.bytes().all(|b| b.is_ascii_digit())
    {
        return Err(format!("invalid digits in decimal {raw:?}"));
    }

    let digits = format!("{int_part}{frac_part}");
    let mut num: BigInt = digits
        .parse()
        .map_err(|e| format!("invalid digits in {raw:?}: {e}"))?;
    if neg {
        num = -num;
    }

    let frac_len: i32 = i32::try_from(frac_part.len())
        .map_err(|_| "fractional length overflow".to_string())?;
    let net_exp = exp
        .checked_sub(frac_len)
        .ok_or_else(|| "exponent underflow".to_string())?;
    if net_exp.unsigned_abs() > 10_000 {
        return Err(format!("net decimal exponent {net_exp} exceeds 10000 budget"));
    }

    let ten = BigInt::from(10u32);
    if net_exp >= 0 {
        let scale = ten.pow(net_exp as u32);
        Ok(BigRational::from_integer(num * scale))
    } else {
        let den = ten.pow((-net_exp) as u32);
        Ok(BigRational::new(num, den))
    }
}

// ---------------------------------------------------------------------------
// Stack-allocated U256, signed-magnitude I256, and accumulator I384
// ---------------------------------------------------------------------------

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct U256(pub [u64; 4]);

impl U256 {
    pub const ZERO: Self = Self([0, 0, 0, 0]);
    pub const ONE: Self = Self([1, 0, 0, 0]);
    pub const MAX: Self = Self([u64::MAX, u64::MAX, u64::MAX, u64::MAX]);

    #[inline]
    pub const fn from_u64(v: u64) -> Self {
        Self([v, 0, 0, 0])
    }

    #[inline]
    pub const fn from_u128(v: u128) -> Self {
        Self([v as u64, (v >> 64) as u64, 0, 0])
    }

    #[inline]
    pub fn is_zero(self) -> bool {
        (self.0[0] | self.0[1] | self.0[2] | self.0[3]) == 0
    }

    #[inline]
    pub fn checked_add(self, rhs: Self) -> Option<Self> {
        let mut out = [0u64; 4];
        let mut carry = 0u128;
        for (slot, (a_l, b_l)) in out.iter_mut().zip(self.0.iter().zip(rhs.0.iter())) {
            let sum = *a_l as u128 + *b_l as u128 + carry;
            *slot = sum as u64;
            carry = sum >> 64;
        }
        if carry != 0 {
            None
        } else {
            Some(Self(out))
        }
    }

    #[inline]
    pub fn add_unchecked(self, rhs: Self) -> Self {
        self.checked_add(rhs).expect("U256 addition overflow")
    }

    #[inline]
    pub fn sub_assuming_ge(self, rhs: Self) -> Self {
        let mut out = [0u64; 4];
        let mut borrow = 0u128;
        for (slot, (a_l, b_l)) in out.iter_mut().zip(self.0.iter().zip(rhs.0.iter())) {
            let a = *a_l as u128;
            let b = *b_l as u128 + borrow;
            if a >= b {
                *slot = (a - b) as u64;
                borrow = 0;
            } else {
                *slot = ((1u128 << 64) + a - b) as u64;
                borrow = 1;
            }
        }
        debug_assert_eq!(borrow, 0, "U256 underflow");
        Self(out)
    }

    #[inline]
    pub fn shr1(self) -> Self {
        Self([
            (self.0[0] >> 1) | (self.0[1] << 63),
            (self.0[1] >> 1) | (self.0[2] << 63),
            (self.0[2] >> 1) | (self.0[3] << 63),
            self.0[3] >> 1,
        ])
    }

    #[inline]
    pub fn add_u64(self, v: u64) -> Self {
        self.add_unchecked(Self::from_u64(v))
    }

    #[inline]
    pub fn mul_full(self, rhs: Self) -> [u64; 8] {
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
    pub fn mul_scale(self) -> [u64; 8] {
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

    pub fn to_bigint(self) -> BigInt {
        let mut bytes = [0u8; 32];
        for i in 0..4 {
            bytes[i * 8..(i + 1) * 8].copy_from_slice(&self.0[i].to_le_bytes());
        }
        BigInt::from_bytes_le(Sign::Plus, &bytes)
    }

    pub fn from_bigint(val: &BigInt) -> Result<Self, String> {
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
    pub fn active_limbs(&self) -> usize {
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
pub fn div_rem_limbs(num: &[u64], den: &[u64]) -> ([u64; 8], bool) {
    let mut n_len = num.len();
    while n_len > 0 && num[n_len - 1] == 0 {
        n_len -= 1;
    }
    let mut d_len = den.len();
    while d_len > 0 && den[d_len - 1] == 0 {
        d_len -= 1;
    }
    assert!(d_len > 0 && d_len <= 4, "div_rem_limbs: invalid divisor length");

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

        while rhat < (1u128 << 64)
            && qhat * vn_next > ((rhat << 64) | (un[j + d_len - 2] as u128))
        {
            qhat -= 1;
            rhat += vn_top;
        }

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
pub fn isqrt_u512(n: [u64; 8]) -> (U256, bool) {
    let mut top = 8usize;
    while top > 0 && n[top - 1] == 0 {
        top -= 1;
    }
    if top == 0 {
        return (U256::ZERO, true);
    }
    let bit_len = (top - 1) * 64 + (64 - n[top - 1].leading_zeros() as usize);
    let root_bits = bit_len.div_ceil(2);
    let mut x = if root_bits >= 256 {
        U256::MAX
    } else {
        let mut limbs = [0u64; 4];
        limbs[root_bits / 64] = 1u64 << (root_bits % 64);
        U256(limbs)
    };

    loop {
        let d_len = x.active_limbs();
        let (q_arr, _) = div_rem_limbs(&n[..top], &x.0[..d_len]);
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
pub struct I256 {
    pub neg: bool,
    pub mag: U256,
}

impl I256 {
    pub const ZERO: Self = Self {
        neg: false,
        mag: U256::ZERO,
    };

    #[inline]
    pub fn from_parts(neg: bool, mag: U256) -> Self {
        if mag.is_zero() {
            Self::ZERO
        } else {
            Self { neg, mag }
        }
    }

    #[inline]
    pub fn from_i128(v: i128) -> Self {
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
    pub fn from_u256(mag: U256) -> Self {
        Self::from_parts(false, mag)
    }

    #[inline]
    pub fn is_zero(self) -> bool {
        self.mag.is_zero()
    }

    #[inline]
    pub fn is_positive(self) -> bool {
        !self.neg && !self.mag.is_zero()
    }

    #[inline]
    pub fn is_negative(self) -> bool {
        self.neg && !self.mag.is_zero()
    }

    #[inline]
    pub fn neg_val(self) -> Self {
        Self::from_parts(!self.neg, self.mag)
    }

    #[inline]
    pub fn abs_u256(self) -> U256 {
        self.mag
    }

    #[inline]
    pub fn add_val(self, rhs: Self) -> Self {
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
    pub fn sub_val(self, rhs: Self) -> Self {
        self.add_val(rhs.neg_val())
    }

    /// Floor division by 2.
    #[inline]
    pub fn floor_div_2(self) -> Self {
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

    /// Floor division by `S = 10^55`.
    #[inline]
    pub fn div_floor_scale(self) -> Self {
        let mut num = [0u64; 8];
        num[..4].copy_from_slice(&self.mag.0);
        div_floor_by_scale((self.neg, num))
    }

    /// Exact multiplication by `S = 10^55` returning `I256` (asserts fits in 256 bits).
    #[inline]
    pub fn mul_scale_exact(self) -> Self {
        let prod = self.mag.mul_scale();
        Self::from_parts(self.neg, u512_fits_u256(prod))
    }

    pub fn from_bigint(val: &BigInt) -> Result<Self, String> {
        match val.sign() {
            Sign::NoSign => Ok(Self::ZERO),
            Sign::Plus => Ok(Self::from_parts(false, U256::from_bigint(val)?)),
            Sign::Minus => Ok(Self::from_parts(true, U256::from_bigint(&(-val))?)),
        }
    }

    pub fn to_bigint(self) -> BigInt {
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

/// Signed-magnitude 384-bit stack accumulator (`|v| < 2^384`).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct I384 {
    pub neg: bool,
    pub mag: [u64; 6],
}

impl I384 {
    pub const ZERO: Self = Self {
        neg: false,
        mag: [0; 6],
    };

    #[inline]
    pub fn from_i256(v: I256) -> Self {
        Self {
            neg: v.neg,
            mag: [v.mag.0[0], v.mag.0[1], v.mag.0[2], v.mag.0[3], 0, 0],
        }
    }

    #[inline]
    pub fn from_signed_u512(neg: bool, limbs: [u64; 8]) -> Self {
        assert!(limbs[6] == 0 && limbs[7] == 0, "I384 product overflow");
        let mag = [limbs[0], limbs[1], limbs[2], limbs[3], limbs[4], limbs[5]];
        let is_z = (mag[0] | mag[1] | mag[2] | mag[3] | mag[4] | mag[5]) == 0;
        Self {
            neg: !is_z && neg,
            mag,
        }
    }

    #[inline]
    pub fn mul_i256(a: I256, b: I256) -> Self {
        if a.is_zero() || b.is_zero() {
            return Self::ZERO;
        }
        Self::from_signed_u512(a.neg ^ b.neg, a.mag.mul_full(b.mag))
    }

    #[inline]
    pub fn neg_val(self) -> Self {
        let is_z = (self.mag[0]
            | self.mag[1]
            | self.mag[2]
            | self.mag[3]
            | self.mag[4]
            | self.mag[5])
            == 0;
        Self {
            neg: !is_z && !self.neg,
            mag: self.mag,
        }
    }

    #[inline]
    pub fn add_val(self, rhs: Self) -> Self {
        if self.neg == rhs.neg {
            let mut out = [0u64; 6];
            let mut carry = 0u128;
            for (slot, (a_l, b_l)) in out.iter_mut().zip(self.mag.iter().zip(rhs.mag.iter())) {
                let s = *a_l as u128 + *b_l as u128 + carry;
                *slot = s as u64;
                carry = s >> 64;
            }
            assert!(carry == 0, "I384 add overflow");
            let is_z = (out[0] | out[1] | out[2] | out[3] | out[4] | out[5]) == 0;
            Self {
                neg: !is_z && self.neg,
                mag: out,
            }
        } else {
            let mut ord = Ordering::Equal;
            for i in (0..6).rev() {
                if self.mag[i] != rhs.mag[i] {
                    ord = self.mag[i].cmp(&rhs.mag[i]);
                    break;
                }
            }
            let (neg, hi, lo) = match ord {
                Ordering::Equal => return Self::ZERO,
                Ordering::Greater => (self.neg, self.mag, rhs.mag),
                Ordering::Less => (rhs.neg, rhs.mag, self.mag),
            };
            let mut out = [0u64; 6];
            let mut borrow = 0u128;
            for i in 0..6 {
                let a = hi[i] as u128;
                let b = lo[i] as u128 + borrow;
                if a >= b {
                    out[i] = (a - b) as u64;
                    borrow = 0;
                } else {
                    out[i] = ((1u128 << 64) + a - b) as u64;
                    borrow = 1;
                }
            }
            Self { neg, mag: out }
        }
    }

    #[inline]
    pub fn sub_val(self, rhs: Self) -> Self {
        self.add_val(rhs.neg_val())
    }

    pub fn to_bigint(self) -> BigInt {
        let mut bytes = [0u8; 48];
        for i in 0..6 {
            bytes[i * 8..(i + 1) * 8].copy_from_slice(&self.mag[i].to_le_bytes());
        }
        let mag = BigInt::from_bytes_le(Sign::Plus, &bytes);
        if self.neg { -mag } else { mag }
    }
}

pub fn format_scale_decimal(val: I256) -> String {
    let sign = if val.is_negative() { "-" } else { "" };
    let abs_big = val.mag.to_bigint();
    let s = scale_bigint();
    let int_part = &abs_big / &s;
    let frac_part = &abs_big % &s;
    format!("{sign}{int_part}.{:0>55}", frac_part)
}

// ---------------------------------------------------------------------------
// Outward Fixed-Point Real Interval `ScaleR` (`[lo / 10^55, hi / 10^55]`)
// ---------------------------------------------------------------------------

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct ScaleR {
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

#[inline]
fn div_floor_scaled_by_u256(num: I256, den: U256) -> Result<I256, String> {
    if num.is_zero() {
        return Ok(I256::ZERO);
    }
    let scaled = num.mag.mul_scale();
    let d_len = den.active_limbs();
    let (q_arr, rem_nz) = div_rem_limbs(&scaled, &den.0[..d_len]);
    if (q_arr[4] | q_arr[5] | q_arr[6] | q_arr[7]) != 0 {
        return Err("ScaleR division quotient overflow: exceeds 256-bit ScaleR range".to_string());
    }
    let mut q = U256([q_arr[0], q_arr[1], q_arr[2], q_arr[3]]);
    if num.neg && rem_nz {
        q = q.checked_add(U256::ONE).ok_or_else(|| {
            "ScaleR division quotient overflow: exceeds 256-bit ScaleR range".to_string()
        })?;
    }
    Ok(I256::from_parts(num.neg, q))
}

#[inline]
fn div_ceil_scaled_by_u256(num: I256, den: U256) -> Result<I256, String> {
    if num.is_zero() {
        return Ok(I256::ZERO);
    }
    let scaled = num.mag.mul_scale();
    let d_len = den.active_limbs();
    let (q_arr, rem_nz) = div_rem_limbs(&scaled, &den.0[..d_len]);
    if (q_arr[4] | q_arr[5] | q_arr[6] | q_arr[7]) != 0 {
        return Err("ScaleR division quotient overflow: exceeds 256-bit ScaleR range".to_string());
    }
    let mut q = U256([q_arr[0], q_arr[1], q_arr[2], q_arr[3]]);
    if !num.neg && rem_nz {
        q = q.checked_add(U256::ONE).ok_or_else(|| {
            "ScaleR division quotient overflow: exceeds 256-bit ScaleR range".to_string()
        })?;
    }
    Ok(I256::from_parts(num.neg, q))
}

impl ScaleR {
    pub const ZERO: Self = Self {
        lo: I256::ZERO,
        hi: I256::ZERO,
    };

    pub const ONE: Self = Self {
        lo: I256 {
            neg: false,
            mag: SCALE_U256,
        },
        hi: I256 {
            neg: false,
            mag: SCALE_U256,
        },
    };

    pub const NEG_ONE: Self = Self {
        lo: I256 {
            neg: true,
            mag: SCALE_U256,
        },
        hi: I256 {
            neg: true,
            mag: SCALE_U256,
        },
    };

    pub const UNIT_CIRCLE_BOUND: Self = Self {
        lo: I256 {
            neg: true,
            mag: SCALE_U256,
        },
        hi: I256 {
            neg: false,
            mag: SCALE_U256,
        },
    };

    #[inline]
    pub fn from_raw(lo: I256, hi: I256) -> Self {
        assert!(lo <= hi, "ScaleR inverted endpoints");
        Self { lo, hi }
    }

    #[inline]
    pub fn from_int(v: i128) -> Self {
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
    pub fn from_rational(q: &BigRational) -> Result<Self, String> {
        let num = q.numer() * scale_bigint();
        let den = q.denom();
        let lo = I256::from_bigint(&div_floor_bigint(&num, den))?;
        let hi = I256::from_bigint(&div_ceil_bigint(&num, den))?;
        Ok(Self { lo, hi })
    }

    /// Outward enclosure of `num / den` (`den > 0`).
    pub fn from_ratio_bigint(num: &BigInt, den: &BigInt) -> Result<Self, String> {
        if !den.is_positive() {
            return Err("ScaleR::from_ratio_bigint requires positive denominator".to_string());
        }
        let scaled = num * scale_bigint();
        let lo = I256::from_bigint(&div_floor_bigint(&scaled, den))?;
        let hi = I256::from_bigint(&div_ceil_bigint(&scaled, den))?;
        Ok(Self { lo, hi })
    }

    /// Outward enclosure of `num / den` for `i128` (`den > 0`).
    pub fn from_ratio_i128(num: i128, den: i128) -> Result<Self, String> {
        if den <= 0 {
            return Err("ScaleR::from_ratio_i128 requires positive denominator".to_string());
        }
        let neg = num < 0;
        let mag_u = U256::from_u128(num.unsigned_abs());
        let scaled = mag_u.mul_scale();
        let den_limbs = [den as u64, ((den as u128) >> 64) as u64];
        let (q_arr, rem_nz) = div_rem_limbs(&scaled, &den_limbs);
        if (q_arr[4] | q_arr[5] | q_arr[6] | q_arr[7]) != 0 {
            return Err("ScaleR::from_ratio_i128 overflow: exceeds 256-bit ScaleR range".to_string());
        }
        let q = U256([q_arr[0], q_arr[1], q_arr[2], q_arr[3]]);
        let lo = if neg && rem_nz {
            let q1 = q.checked_add(U256::ONE).ok_or_else(|| {
                "ScaleR::from_ratio_i128 overflow: exceeds 256-bit ScaleR range".to_string()
            })?;
            I256::from_parts(true, q1)
        } else {
            I256::from_parts(neg, q)
        };
        let hi = if !neg && rem_nz {
            let q1 = q.checked_add(U256::ONE).ok_or_else(|| {
                "ScaleR::from_ratio_i128 overflow: exceeds 256-bit ScaleR range".to_string()
            })?;
            I256::from_parts(false, q1)
        } else {
            I256::from_parts(neg, q)
        };
        Ok(Self { lo, hi })
    }

    /// Outward enclosure of `[a, b]` from exact rationals (`a <= b`).
    pub fn from_rational_pair(a: &BigRational, b: &BigRational) -> Result<Self, String> {
        if a > b {
            return Err("ScaleR::from_rational_pair requires a <= b".to_string());
        }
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

    pub fn from_decimal_str(raw: &str) -> Result<Self, String> {
        let q = parse_decimal_rational(raw)?;
        Self::from_rational(&q)
    }

    #[inline]
    pub fn abs(self) -> Self {
        if !self.lo.is_negative() {
            self
        } else if !self.hi.is_positive() {
            -self
        } else {
            Self {
                lo: I256::ZERO,
                hi: I256::from_u256(self.max_abs()),
            }
        }
    }

    /// Tight outward enclosure of `{ x^2 : x in self }`, always non-negative.
    #[inline]
    pub fn sq(self) -> Self {
        if !self.lo.is_negative() {
            let p_lo = signed_prod_512(self.lo, self.lo);
            let p_hi = signed_prod_512(self.hi, self.hi);
            Self {
                lo: div_floor_by_scale(p_lo),
                hi: div_ceil_by_scale(p_hi),
            }
        } else if !self.hi.is_positive() {
            let p_lo = signed_prod_512(self.hi, self.hi);
            let p_hi = signed_prod_512(self.lo, self.lo);
            Self {
                lo: div_floor_by_scale(p_lo),
                hi: div_ceil_by_scale(p_hi),
            }
        } else {
            let m = I256::from_u256(self.max_abs());
            let p_hi = signed_prod_512(m, m);
            Self {
                lo: I256::ZERO,
                hi: div_ceil_by_scale(p_hi),
            }
        }
    }

    #[inline]
    pub fn hull(self, other: Self) -> Self {
        Self {
            lo: self.lo.min(other.lo),
            hi: self.hi.max(other.hi),
        }
    }

    #[inline]
    pub fn intersect(self, other: Self) -> Option<Self> {
        let lo = self.lo.max(other.lo);
        let hi = self.hi.min(other.hi);
        if lo <= hi {
            Some(Self { lo, hi })
        } else {
            None
        }
    }

    #[inline]
    pub fn exact_mid(self) -> Self {
        // For like signs the width fits, even when the endpoint sum overflows.
        let k = if self.lo.neg == self.hi.neg {
            self.lo.add_val(self.hi.sub_val(self.lo).floor_div_2())
        } else {
            self.lo.add_val(self.hi).floor_div_2()
        };
        Self { lo: k, hi: k }
    }

    #[inline]
    pub fn max_abs(self) -> U256 {
        self.lo.abs_u256().max(self.hi.abs_u256())
    }

    #[inline]
    pub fn sqrt(self) -> Result<Self, String> {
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

    /// Outward division `self / rhs`, supporting both strictly positive and strictly negative `rhs`.
    #[inline]
    pub fn checked_div(self, rhs: Self) -> Result<Self, String> {
        if rhs.lo.is_positive() {
            let (lo, hi) = if !self.lo.is_negative() {
                (
                    div_floor_scaled_by_u256(self.lo, rhs.hi.mag)?,
                    div_ceil_scaled_by_u256(self.hi, rhs.lo.mag)?,
                )
            } else if !self.hi.is_positive() {
                (
                    div_floor_scaled_by_u256(self.lo, rhs.lo.mag)?,
                    div_ceil_scaled_by_u256(self.hi, rhs.hi.mag)?,
                )
            } else {
                (
                    div_floor_scaled_by_u256(self.lo, rhs.lo.mag)?,
                    div_ceil_scaled_by_u256(self.hi, rhs.lo.mag)?,
                )
            };
            Ok(Self { lo, hi })
        } else if rhs.hi.is_negative() {
            let pos_res = self.checked_div(-rhs)?;
            Ok(-pos_res)
        } else {
            Err(format!(
                "ScaleR division by interval containing zero [{}, {}]",
                format_scale_decimal(rhs.lo),
                format_scale_decimal(rhs.hi)
            ))
        }
    }

    pub fn bounds_decimal(self) -> (String, String) {
        (format_scale_decimal(self.lo), format_scale_decimal(self.hi))
    }

    pub fn lo_rational(self) -> BigRational {
        BigRational::new(self.lo.to_bigint(), scale_bigint())
    }

    pub fn hi_rational(self) -> BigRational {
        BigRational::new(self.hi.to_bigint(), scale_bigint())
    }

    pub fn to_rational_bounds(self) -> (BigRational, BigRational) {
        (self.lo_rational(), self.hi_rational())
    }

    pub fn midpoint_rational(self) -> BigRational {
        BigRational::new(self.lo.to_bigint() + self.hi.to_bigint(), BigInt::from(2u32) * scale_bigint())
    }

    pub fn width_rational(self) -> BigRational {
        BigRational::new(self.hi.to_bigint() - self.lo.to_bigint(), scale_bigint())
    }

    pub fn contains_rational(self, q: &BigRational) -> bool {
        let s = scale_bigint();
        let lo_num = self.lo.to_bigint() * q.denom();
        let hi_num = self.hi.to_bigint() * q.denom();
        let q_scaled = q.numer() * s;
        lo_num <= q_scaled && q_scaled <= hi_num
    }

    #[inline]
    pub fn contains_zero(self) -> bool {
        !self.lo.is_positive() && !self.hi.is_negative()
    }

    #[inline]
    pub fn strictly_positive(self) -> bool {
        self.lo.is_positive()
    }

    #[inline]
    pub fn strictly_negative(self) -> bool {
        self.hi.is_negative()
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
        self.checked_div(rhs).unwrap_or_else(|e| panic!("{e}"))
    }
}

// ---------------------------------------------------------------------------
// Complex Interval `ScaleZ`
// ---------------------------------------------------------------------------

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct ScaleZ {
    pub re: ScaleR,
    pub im: ScaleR,
}

impl ScaleZ {
    pub const ZERO: Self = Self {
        re: ScaleR::ZERO,
        im: ScaleR::ZERO,
    };

    pub const ONE: Self = Self {
        re: ScaleR::ONE,
        im: ScaleR::ZERO,
    };

    pub const IMAG: Self = Self {
        re: ScaleR::ZERO,
        im: ScaleR::ONE,
    };

    #[inline]
    pub const fn new(re: ScaleR, im: ScaleR) -> Self {
        Self { re, im }
    }

    #[inline]
    pub const fn from_re(re: ScaleR) -> Self {
        Self {
            re,
            im: ScaleR::ZERO,
        }
    }

    #[inline]
    pub fn from_int(re: i128, im: i128) -> Self {
        Self {
            re: ScaleR::from_int(re),
            im: ScaleR::from_int(im),
        }
    }

    pub fn from_rationals(re: &BigRational, im: &BigRational) -> Result<Self, String> {
        Ok(Self {
            re: ScaleR::from_rational(re)?,
            im: ScaleR::from_rational(im)?,
        })
    }

    #[inline]
    pub fn conj(self) -> Self {
        Self {
            re: self.re,
            im: -self.im,
        }
    }

    /// Squared modulus `|z|^2 = re^2 + im^2`, guaranteed non-negative.
    #[inline]
    pub fn norm_sq(self) -> ScaleR {
        self.re.sq() + self.im.sq()
    }

    #[inline]
    pub fn abs2(self) -> ScaleR {
        self.norm_sq()
    }

    #[inline]
    pub fn hull(self, other: Self) -> Self {
        Self {
            re: self.re.hull(other.re),
            im: self.im.hull(other.im),
        }
    }

    #[inline]
    pub fn div_real(self, d: ScaleR) -> Self {
        Self {
            re: self.re / d,
            im: self.im / d,
        }
    }

    #[inline]
    pub fn checked_div_real(self, d: ScaleR) -> Result<Self, String> {
        Ok(Self {
            re: self.re.checked_div(d)?,
            im: self.im.checked_div(d)?,
        })
    }

    #[inline]
    pub fn mul_real(self, s: ScaleR) -> Self {
        Self {
            re: self.re * s,
            im: self.im * s,
        }
    }

    #[inline]
    pub fn real_inner(self, other: Self) -> ScaleR {
        self.re * other.re + self.im * other.im
    }

    #[inline]
    pub fn contains_zero(self) -> bool {
        self.re.contains_zero() && self.im.contains_zero()
    }

    #[inline]
    pub fn l1_upper_u256(self) -> U256 {
        self.re.max_abs().add_unchecked(self.im.max_abs())
    }
}

impl Add for ScaleZ {
    type Output = Self;
    #[inline]
    fn add(self, rhs: Self) -> Self {
        Self {
            re: self.re + rhs.re,
            im: self.im + rhs.im,
        }
    }
}

impl Neg for ScaleZ {
    type Output = Self;
    #[inline]
    fn neg(self) -> Self {
        Self {
            re: -self.re,
            im: -self.im,
        }
    }
}

impl Sub for ScaleZ {
    type Output = Self;
    #[inline]
    fn sub(self, rhs: Self) -> Self {
        Self {
            re: self.re - rhs.re,
            im: self.im - rhs.im,
        }
    }
}

impl Mul for ScaleZ {
    type Output = Self;
    #[inline]
    fn mul(self, rhs: Self) -> Self {
        Self {
            re: self.re * rhs.re - self.im * rhs.im,
            im: self.re * rhs.im + self.im * rhs.re,
        }
    }
}

#[inline]
pub fn dot_z(a: &[ScaleZ], b: &[ScaleZ]) -> ScaleZ {
    assert_eq!(a.len(), b.len());
    let mut acc = ScaleZ::ZERO;
    for (x, y) in a.iter().zip(b.iter()) {
        acc = acc + x.conj() * *y;
    }
    acc
}

pub fn norm2_z(a: &[ScaleZ]) -> ScaleR {
    let mut acc = ScaleR::ZERO;
    for x in a {
        acc = acc + x.norm_sq();
    }
    acc
}

pub fn omega_roots() -> Result<[ScaleZ; 3], String> {
    let half = ScaleR::from_ratio_i128(1, 2)?;
    let rt3_half = ScaleR::from_int(3).sqrt()?.checked_div(ScaleR::from_int(2))?;
    let omega = ScaleZ::new(-half, rt3_half);
    Ok([ScaleZ::ONE, omega, omega.conj()])
}

// ---------------------------------------------------------------------------
// Certified Zero-Float Pi & Outward Trigonometric Enclosures
// ---------------------------------------------------------------------------

fn atan_box_rational(x: &BigRational, terms: usize) -> (BigRational, BigRational) {
    let x2 = x * x;
    let mut pow = x.clone();
    let mut sum = BigRational::zero();
    for k in 0..terms {
        let term = &pow / BigRational::from_integer(BigInt::from((2 * k + 1) as u64));
        if k % 2 == 0 {
            sum += term;
        } else {
            sum -= term;
        }
        pow *= &x2;
    }
    let rem = &pow / BigRational::from_integer(BigInt::from((2 * terms + 1) as u64));
    let next = if terms.is_multiple_of(2) {
        &sum + &rem
    } else {
        &sum - &rem
    };
    if sum <= next {
        (sum, next)
    } else {
        (next, sum)
    }
}

/// Certified exact `BigRational` bracket `(pi_lo, pi_hi)` for `pi` via Machin's formula:
/// `pi = 16 * atan(1/5) - 4 * atan(1/239)`, accurate to `< 10^-63`.
pub fn pi_rational_bounds() -> &'static (BigRational, BigRational) {
    static PI_RAT: OnceLock<(BigRational, BigRational)> = OnceLock::new();
    PI_RAT.get_or_init(|| {
        let (a_lo, a_hi) = atan_box_rational(&BigRational::new(BigInt::one(), BigInt::from(5u32)), 46);
        let (b_lo, b_hi) =
            atan_box_rational(&BigRational::new(BigInt::one(), BigInt::from(239u32)), 16);
        let r16 = BigRational::from_integer(BigInt::from(16u32));
        let r4 = BigRational::from_integer(BigInt::from(4u32));
        let pi_lo = &r16 * &a_lo - &r4 * &b_hi;
        let pi_hi = &r16 * &a_hi - &r4 * &b_lo;
        assert!(pi_lo < pi_hi);
        (pi_lo, pi_hi)
    })
}

/// Certified `ScaleR` enclosure of `pi`.
pub fn pi_bounds() -> ScaleR {
    static PI_SCALER: OnceLock<ScaleR> = OnceLock::new();
    *PI_SCALER.get_or_init(|| {
        let (lo, hi) = pi_rational_bounds();
        ScaleR::from_rational_pair(lo, hi).expect("pi fits in ScaleR")
    })
}

/// Certified `ScaleR` enclosure of `2 * pi`.
pub fn two_pi_bounds() -> ScaleR {
    static TWO_PI_SCALER: OnceLock<ScaleR> = OnceLock::new();
    *TWO_PI_SCALER.get_or_init(|| {
        let (lo, hi) = pi_rational_bounds();
        let two = BigRational::from_integer(BigInt::from(2u32));
        ScaleR::from_rational_pair(&(lo * &two), &(hi * &two)).expect("2*pi fits in ScaleR")
    })
}

/// Certified `ScaleR` enclosure of `pi / 2`.
pub fn half_pi_bounds() -> ScaleR {
    static HALF_PI_SCALER: OnceLock<ScaleR> = OnceLock::new();
    *HALF_PI_SCALER.get_or_init(|| {
        let (lo, hi) = pi_rational_bounds();
        let two = BigRational::from_integer(BigInt::from(2u32));
        ScaleR::from_rational_pair(&(lo / &two), &(hi / &two)).expect("pi/2 fits in ScaleR")
    })
}

const TRIG_HORNER_TERMS: usize = 24;

fn inv_factorials() -> &'static [ScaleR; 50] {
    static INV_FACTS: OnceLock<[ScaleR; 50]> = OnceLock::new();
    INV_FACTS.get_or_init(|| {
        let mut fact = BigInt::one();
        let mut out = [ScaleR::ZERO; 50];
        out[0] = ScaleR::ONE;
        for (k, slot) in out.iter_mut().enumerate().skip(1) {
            fact *= BigInt::from(k as u64);
            let r = BigRational::new(BigInt::one(), fact.clone());
            *slot = ScaleR::from_rational(&r).expect("1/k! fits in ScaleR");
        }
        out
    })
}

/// Point evaluation of `(cos(t), sin(t))` for small `t` (`|t| <= pi/4 + eps`) using
/// degree-46/47 Taylor polynomials and unconditional Lagrange remainder `|t|^48/48!`, `|t|^49/49!`.
fn trig_rad_small(t: ScaleR) -> (ScaleR, ScaleR) {
    let inv_f = inv_factorials();
    let t2 = t.sq();

    // cos(t) ≈ sum_{k=0}^{23} (-1)^k t^{2k} / (2k)!
    let mut cos_acc = inv_f[2 * (TRIG_HORNER_TERMS - 1)];
    for k in (0..(TRIG_HORNER_TERMS - 1)).rev() {
        cos_acc = inv_f[2 * k] - cos_acc * t2;
    }

    // sin(t) ≈ t * sum_{k=0}^{23} (-1)^k t^{2k} / (2k+1)!
    let mut sin_acc = inv_f[2 * (TRIG_HORNER_TERMS - 1) + 1];
    for k in (0..(TRIG_HORNER_TERMS - 1)).rev() {
        sin_acc = inv_f[2 * k + 1] - sin_acc * t2;
    }
    sin_acc = t * sin_acc;

    // t2^24 = ((t2^3)^2)^4
    let t2_3 = t2 * t2 * t2;
    let t2_6 = t2_3.sq();
    let t2_12 = t2_6.sq();
    let t2_24 = t2_12.sq();

    let cos_tail = (t2_24 * inv_f[48]).hi;
    let sin_tail = ((t.abs() * t2_24) * inv_f[49]).hi;

    let cos_out = clamp_unit_interval(ScaleR::from_raw(
        cos_acc.lo.sub_val(cos_tail),
        cos_acc.hi.add_val(cos_tail),
    ));
    let sin_out = clamp_unit_interval(ScaleR::from_raw(
        sin_acc.lo.sub_val(sin_tail),
        sin_acc.hi.add_val(sin_tail),
    ));
    (cos_out, sin_out)
}

#[inline]
fn clamp_unit_interval(x: ScaleR) -> ScaleR {
    let one = I256::from_u256(SCALE_U256);
    let neg_one = one.neg_val();
    assert!(x.lo <= one && x.hi >= neg_one, "trig enclosure missed [-1, 1]");
    ScaleR {
        lo: x.lo.max(neg_one),
        hi: x.hi.min(one),
    }
}

fn u256_div_u64_exact(val: U256, d: u64) -> U256 {
    let (q, rem_nz) = div_rem_limbs(&val.0, &[d]);
    assert!(!rem_nz, "SCALE_U256 must be exactly divisible by {d}");
    u512_fits_u256(q)
}

/// Exact point evaluation `(cos(2*pi*x), sin(2*pi*x))` for `x = x_scaled / S` with `0 <= x < 2`.
fn trig_cycles_point(x_scaled: U256) -> (ScaleR, ScaleR) {
    let s = SCALE_U256;
    let x = if x_scaled >= s {
        x_scaled.sub_assuming_ge(s)
    } else {
        x_scaled
    };
    let eighth = u256_div_u64_exact(s, 8);
    let quarter = u256_div_u64_exact(s, 4);
    let half = u256_div_u64_exact(s, 2);
    let three_eighth = eighth.add_unchecked(quarter);
    let five_eighth = eighth.add_unchecked(half);
    let three_quarter = quarter.add_unchecked(half);
    let seven_eighth = three_eighth.add_unchecked(half);

    let (quad, u_signed) = if x <= eighth {
        (0u8, I256::from_u256(x))
    } else if x <= three_eighth {
        (1u8, I256::from_u256(x).sub_val(I256::from_u256(quarter)))
    } else if x <= five_eighth {
        (2u8, I256::from_u256(x).sub_val(I256::from_u256(half)))
    } else if x <= seven_eighth {
        (3u8, I256::from_u256(x).sub_val(I256::from_u256(three_quarter)))
    } else {
        (0u8, I256::from_u256(x).sub_val(I256::from_u256(s)))
    };

    let t = two_pi_bounds() * ScaleR::from_raw(u_signed, u_signed);
    let (c_u, s_u) = trig_rad_small(t);
    match quad {
        0 => (c_u, s_u),
        1 => (-s_u, c_u),
        2 => (-c_u, -s_u),
        3 => (s_u, -c_u),
        _ => unreachable!(),
    }
}

/// Certified outward enclosure of `{ cos(2 * pi * theta) : theta in theta_interval }`.
pub fn cos_cycles(theta: ScaleR) -> ScaleR {
    trig_cycles_pair(theta).0
}

/// Certified outward enclosure of `{ sin(2 * pi * theta) : theta in theta_interval }`.
pub fn sin_cycles(theta: ScaleR) -> ScaleR {
    trig_cycles_pair(theta).1
}

/// Certified outward enclosure of `(cos(2*pi*theta), sin(2*pi*theta))` over `theta`.
pub fn trig_cycles_pair(theta: ScaleR) -> (ScaleR, ScaleR) {
    assert!(theta.lo <= theta.hi, "ScaleR inverted endpoints");
    let diff_384 = I384::from_i256(theta.hi).sub_val(I384::from_i256(theta.lo));
    if (diff_384.mag[4] | diff_384.mag[5]) != 0 {
        return (ScaleR::UNIT_CIRCLE_BOUND, ScaleR::UNIT_CIRCLE_BOUND);
    }
    let diff = U256([
        diff_384.mag[0],
        diff_384.mag[1],
        diff_384.mag[2],
        diff_384.mag[3],
    ]);
    if diff >= SCALE_U256 {
        return (ScaleR::UNIT_CIRCLE_BOUND, ScaleR::UNIT_CIRCLE_BOUND);
    }

    let k = theta.lo.div_floor_scale();
    let shift = I384::from_signed_u512(k.neg, k.mag.mul_scale());
    let a_384 = I384::from_i256(theta.lo).sub_val(shift);
    debug_assert!(!a_384.neg && (a_384.mag[4] | a_384.mag[5]) == 0);
    let a = U256([a_384.mag[0], a_384.mag[1], a_384.mag[2], a_384.mag[3]]);
    debug_assert!(a < SCALE_U256);
    let b = a.add_unchecked(diff);

    let (ca, sa) = trig_cycles_point(a);
    let (cb, sb) = trig_cycles_point(b);

    let s = SCALE_U256;
    let quarter = u256_div_u64_exact(s, 4);
    let half = u256_div_u64_exact(s, 2);
    let three_quarter = quarter.add_unchecked(half);
    let five_quarter = s.add_unchecked(quarter);
    let three_half = s.add_unchecked(half);
    let seven_quarter = s.add_unchecked(three_quarter);

    let one_i = I256::from_u256(s);
    let neg_one_i = one_i.neg_val();

    // Cos extrema in [0, 2): max (+1) at {0, 1}; min (-1) at {1/2, 3/2}.
    let mut cos_lo = ca.lo.min(cb.lo);
    let mut cos_hi = ca.hi.max(cb.hi);
    if a == U256::ZERO || (a <= s && s <= b) {
        cos_hi = one_i;
    }
    if (a <= half && half <= b) || (a <= three_half && three_half <= b) {
        cos_lo = neg_one_i;
    }

    // Sin extrema in [0, 2): max (+1) at {1/4, 5/4}; min (-1) at {3/4, 7/4}.
    let mut sin_lo = sa.lo.min(sb.lo);
    let mut sin_hi = sa.hi.max(sb.hi);
    if (a <= quarter && quarter <= b) || (a <= five_quarter && five_quarter <= b) {
        sin_hi = one_i;
    }
    if (a <= three_quarter && three_quarter <= b) || (a <= seven_quarter && seven_quarter <= b) {
        sin_lo = neg_one_i;
    }

    (
        clamp_unit_interval(ScaleR::from_raw(cos_lo, cos_hi)),
        clamp_unit_interval(ScaleR::from_raw(sin_lo, sin_hi)),
    )
}

/// Certified outward enclosure of `exp(2 * pi * i * theta)` over a cycle interval `theta`.
pub fn exp_2pi_i(theta: ScaleR) -> ScaleZ {
    let (re, im) = trig_cycles_pair(theta);
    ScaleZ::new(re, im)
}

/// Certified outward enclosure of `exp(2 * pi * i * theta)` over an exact rational box `[lo, hi]`.
pub fn exp_2pi_i_rational(lo: &BigRational, hi: &BigRational) -> Result<ScaleZ, String> {
    let sr = ScaleR::from_rational_pair(lo, hi)?;
    Ok(exp_2pi_i(sr))
}

/// Certified outward enclosure of `cos(x)` for `x` in radians.
pub fn cos_radians(x: ScaleR) -> ScaleR {
    let cycles = x.checked_div(two_pi_bounds()).expect("2*pi > 0");
    cos_cycles(cycles)
}

/// Certified outward enclosure of `sin(x)` for `x` in radians.
pub fn sin_radians(x: ScaleR) -> ScaleR {
    let cycles = x.checked_div(two_pi_bounds()).expect("2*pi > 0");
    sin_cycles(cycles)
}

/// Certified outward enclosure of `exp(i * x)` for `x` in radians.
pub fn exp_i_radians(x: ScaleR) -> ScaleZ {
    let cycles = x.checked_div(two_pi_bounds()).expect("2*pi > 0");
    exp_2pi_i(cycles)
}

// ---------------------------------------------------------------------------
// Unbounded BigInt-backed Interval `BigR` / `BigZ`
// ---------------------------------------------------------------------------

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BigR {
    pub lo: BigInt,
    pub hi: BigInt,
}

impl BigR {
    pub fn zero() -> Self {
        Self {
            lo: BigInt::zero(),
            hi: BigInt::zero(),
        }
    }

    pub fn from_scale_r(x: ScaleR) -> Self {
        Self {
            lo: x.lo.to_bigint(),
            hi: x.hi.to_bigint(),
        }
    }

    pub fn from_int(v: i128) -> Self {
        let s = BigInt::from(v) * scale_bigint();
        Self {
            lo: s.clone(),
            hi: s,
        }
    }

    pub fn from_rational(q: &BigRational) -> Self {
        let num = q.numer() * scale_bigint();
        let den = q.denom();
        Self {
            lo: div_floor_bigint(&num, den),
            hi: div_ceil_bigint(&num, den),
        }
    }

    pub fn add(&self, rhs: &Self) -> Self {
        Self {
            lo: &self.lo + &rhs.lo,
            hi: &self.hi + &rhs.hi,
        }
    }

    pub fn neg(&self) -> Self {
        Self {
            lo: -&self.hi,
            hi: -&self.lo,
        }
    }

    pub fn sub(&self, rhs: &Self) -> Self {
        Self {
            lo: &self.lo - &rhs.hi,
            hi: &self.hi - &rhs.lo,
        }
    }

    pub fn mul(&self, rhs: &Self) -> Self {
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

    pub fn sq(&self) -> Self {
        let s = scale_bigint();
        if !self.lo.is_negative() {
            Self {
                lo: div_floor_bigint(&(&self.lo * &self.lo), &s),
                hi: div_ceil_bigint(&(&self.hi * &self.hi), &s),
            }
        } else if !self.hi.is_positive() {
            Self {
                lo: div_floor_bigint(&(&self.hi * &self.hi), &s),
                hi: div_ceil_bigint(&(&self.lo * &self.lo), &s),
            }
        } else {
            let max_abs = (-&self.lo).max(self.hi.clone());
            Self {
                lo: BigInt::zero(),
                hi: div_ceil_bigint(&(&max_abs * &max_abs), &s),
            }
        }
    }

    pub fn lo_rational(&self) -> BigRational {
        BigRational::new(self.lo.clone(), scale_bigint())
    }

    pub fn hi_rational(&self) -> BigRational {
        BigRational::new(self.hi.clone(), scale_bigint())
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BigZ {
    pub re: BigR,
    pub im: BigR,
}

impl BigZ {
    pub fn zero() -> Self {
        Self {
            re: BigR::zero(),
            im: BigR::zero(),
        }
    }

    pub fn from_scale_z(z: ScaleZ) -> Self {
        Self {
            re: BigR::from_scale_r(z.re),
            im: BigR::from_scale_r(z.im),
        }
    }

    pub fn from_int(re: i128, im: i128) -> Self {
        Self {
            re: BigR::from_int(re),
            im: BigR::from_int(im),
        }
    }

    pub fn conj(&self) -> Self {
        Self {
            re: self.re.clone(),
            im: self.im.neg(),
        }
    }

    pub fn add(&self, rhs: &Self) -> Self {
        Self {
            re: self.re.add(&rhs.re),
            im: self.im.add(&rhs.im),
        }
    }

    pub fn sub(&self, rhs: &Self) -> Self {
        Self {
            re: self.re.sub(&rhs.re),
            im: self.im.sub(&rhs.im),
        }
    }

    pub fn mul(&self, rhs: &Self) -> Self {
        Self {
            re: self.re.mul(&rhs.re).sub(&self.im.mul(&rhs.im)),
            im: self.re.mul(&rhs.im).add(&self.im.mul(&rhs.re)),
        }
    }

    pub fn norm_sq(&self) -> BigR {
        self.re.sq().add(&self.im.sq())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn rat(n: i64, d: i64) -> BigRational {
        BigRational::new(BigInt::from(n), BigInt::from(d))
    }

    #[test]
    fn midpoint_handles_full_width_and_rounds_down_to_the_grid() {
        let max = I256::from_u256(U256::MAX);
        let one = I256::from_u256(U256::ONE);
        let near_max = max.sub_val(one);
        for (lo, hi, expected) in [
            (near_max, max, near_max),
            (max.neg_val(), near_max.neg_val(), max.neg_val()),
            (max.neg_val(), max, I256::ZERO),
            (max, max, max),
        ] {
            assert_eq!(ScaleR::from_raw(lo, hi).exact_mid(), ScaleR::from_raw(expected, expected));
        }
    }

    #[test]
    fn decimal_exponent_outside_budget_returns_an_error() {
        for input in ["1e-2147483648", "1e2147483647", "0.1e-10000"] {
            assert!(parse_decimal_rational(input).is_err(), "{input}");
        }
    }

    #[test]
    fn scale_r_exact_arithmetic_and_sqrt_div_bounds() {
        let third = ScaleR::from_ratio_i128(1, 3).unwrap();
        let three = ScaleR::from_int(3);
        let prod = third * three;
        assert!(prod.contains_rational(&BigRational::one()));
        assert!(prod.width_rational() < rat(1, 10_000_000_000));

        let two = ScaleR::from_int(2);
        let rt2 = two.sqrt().unwrap();
        let rt2_sq = rt2.sq();
        assert!(rt2_sq.contains_rational(&rat(2, 1)));
        assert!(rt2_sq.width_rational() < rat(1, 10_000_000_000));

        // Negative divisor check
        let neg_two = ScaleR::from_int(-2);
        let div_neg = ScaleR::from_int(1).checked_div(neg_two).unwrap();
        assert!(div_neg.contains_rational(&rat(-1, 2)));

        // Division by interval containing zero must fail
        let straddle = ScaleR::from_rational_pair(&rat(-1, 10), &rat(1, 10)).unwrap();
        assert!(ScaleR::ONE.checked_div(straddle).is_err());
    }

    #[test]
    fn isqrt_u512_handles_boundaries() {
        let u256_max = U256::MAX;
        assert_eq!(isqrt_u512([u64::MAX; 8]), (u256_max, false));
        let max_sq = u256_max.mul_full(u256_max);
        assert_eq!(isqrt_u512(max_sq), (u256_max, true));
        assert_eq!(isqrt_u512([0; 8]), (U256::ZERO, true));
        assert_eq!(isqrt_u512([1, 0, 0, 0, 0, 0, 0, 0]), (U256::ONE, true));
    }

    #[test]
    fn pi_bounds_bracket_known_50_digit_prefix() {
        let (pi_lo, pi_hi) = pi_rational_bounds();
        // 3.14159265358979323846264338327950288419716939937510
        let known_lo = parse_decimal_rational("3.14159265358979323846264338327950288419716939937510").unwrap();
        let known_hi = parse_decimal_rational("3.14159265358979323846264338327950288419716939937511").unwrap();
        assert!(*pi_lo > known_lo);
        assert!(*pi_hi < known_hi);
        let pi_sr = pi_bounds();
        assert!(!pi_sr.contains_rational(&known_lo));
        assert!(pi_sr.lo_rational() > known_lo && pi_sr.hi_rational() < known_hi);
    }

    #[test]
    fn trig_identities_and_exact_roots_of_unity() {
        // Exact axis points: 0, 1/4, 1/2, 3/4, -1/4
        assert_eq!(exp_2pi_i(ScaleR::ZERO), ScaleZ::ONE);
        assert_eq!(
            exp_2pi_i(ScaleR::from_ratio_i128(1, 4).unwrap()),
            ScaleZ::IMAG
        );
        assert_eq!(
            exp_2pi_i(ScaleR::from_ratio_i128(1, 2).unwrap()),
            ScaleZ::new(ScaleR::NEG_ONE, ScaleR::ZERO)
        );
        assert_eq!(
            exp_2pi_i(ScaleR::from_ratio_i128(3, 4).unwrap()),
            ScaleZ::new(ScaleR::ZERO, ScaleR::NEG_ONE)
        );
        assert_eq!(
            exp_2pi_i(ScaleR::from_ratio_i128(-1, 4).unwrap()),
            ScaleZ::new(ScaleR::ZERO, ScaleR::NEG_ONE)
        );

        // Cube root of unity: exp(2*pi*i * 1/3) = -1/2 + i*sqrt(3)/2
        let third = ScaleR::from_ratio_i128(1, 3).unwrap();
        let w = exp_2pi_i(third);
        assert!(w.re.contains_rational(&rat(-1, 2)));
        let im_sq = w.im.sq();
        assert!(im_sq.contains_rational(&rat(3, 4)));
        assert!(w.norm_sq().contains_rational(&BigRational::one()));

        // Arbitrary point pythagorean identity: sin^2 + cos^2 contains 1
        for (n, d) in [(1, 7), (5, 13), (-11, 17), (103, 97)] {
            let th = ScaleR::from_ratio_i128(n, d).unwrap();
            let z = exp_2pi_i(th);
            let n2 = z.norm_sq();
            assert!(n2.contains_rational(&BigRational::one()));
            assert!(n2.width_rational() < rat(1, 10_000_000_000));
        }

        // Cross-check exp(2*pi*i * (a + b)) vs exp(2*pi*i*a) * exp(2*pi*i*b)
        let a = ScaleR::from_ratio_i128(2, 11).unwrap();
        let b = ScaleR::from_ratio_i128(5, 19).unwrap();
        let sum_exp = exp_2pi_i(a + b);
        let prod_exp = exp_2pi_i(a) * exp_2pi_i(b);
        assert!(sum_exp.re.intersect(prod_exp.re).is_some());
        assert!(sum_exp.im.intersect(prod_exp.im).is_some());
    }

    #[test]
    fn trig_quadrant_crossing_intervals_are_sound() {
        // Interval [-1/16, 1/16] crosses 0 -> cos must contain +1, sin must contain [-sin(pi/8), +sin(pi/8)]
        let box0 = ScaleR::from_rational_pair(&rat(-1, 16), &rat(1, 16)).unwrap();
        let z0 = exp_2pi_i(box0);
        assert!(z0.re.contains_rational(&BigRational::one()));
        assert_eq!(z0.re.hi, ScaleR::ONE.hi);
        assert!(z0.im.contains_rational(&BigRational::zero()));

        // Interval [1/8, 3/8] crosses 1/4 -> sin must reach +1, cos must contain 0
        let box_q1 = ScaleR::from_rational_pair(&rat(1, 8), &rat(3, 8)).unwrap();
        let z1 = exp_2pi_i(box_q1);
        assert_eq!(z1.im.hi, ScaleR::ONE.hi);
        assert!(z1.re.contains_rational(&BigRational::zero()));

        // Interval [3/8, 5/8] crosses 1/2 -> cos must reach -1
        let box_q2 = ScaleR::from_rational_pair(&rat(3, 8), &rat(5, 8)).unwrap();
        let z2 = exp_2pi_i(box_q2);
        assert_eq!(z2.re.lo, ScaleR::NEG_ONE.lo);

        // Interval [5/8, 7/8] crosses 3/4 -> sin must reach -1
        let box_q3 = ScaleR::from_rational_pair(&rat(5, 8), &rat(7, 8)).unwrap();
        let z3 = exp_2pi_i(box_q3);
        assert_eq!(z3.im.lo, ScaleR::NEG_ONE.lo);

        // Full period [0, 1] -> [-1, 1] x [-1, 1]
        let full = ScaleR::from_rational_pair(&BigRational::zero(), &BigRational::one()).unwrap();
        let z_full = exp_2pi_i(full);
        assert_eq!(z_full.re, ScaleR::UNIT_CIRCLE_BOUND);
        assert_eq!(z_full.im, ScaleR::UNIT_CIRCLE_BOUND);

        // Almost full period [-1/3, 2/3] (width = 1) -> [-1, 1] x [-1, 1]
        let shifted_full = ScaleR::from_rational_pair(&rat(-1, 3), &rat(2, 3)).unwrap();
        let z_sf = exp_2pi_i(shifted_full);
        assert_eq!(z_sf.re, ScaleR::UNIT_CIRCLE_BOUND);
        assert_eq!(z_sf.im, ScaleR::UNIT_CIRCLE_BOUND);

        // Interval [1/12, 11/12] (width = 5/6 < 1) crosses 1/4, 1/2, 3/4 (not 0 or 1!)
        let wide = ScaleR::from_rational_pair(&rat(1, 12), &rat(11, 12)).unwrap();
        let z_wide = exp_2pi_i(wide);
        assert_eq!(z_wide.re.lo, ScaleR::NEG_ONE.lo);
        assert!(z_wide.re.hi_rational() < rat(9, 10)); // cos(pi/6) = sqrt(3)/2 < 0.9
        assert_eq!(z_wide.im, ScaleR::UNIT_CIRCLE_BOUND);
    }

    #[test]
    fn i384_and_big_r_fallbacks_work() {
        let a = I256::from_i128(1_000_000_000_000_000_000_000);
        let b = I256::from_i128(-2_000_000_000_000_000_000_000);
        let prod = I384::mul_i256(a, b);
        assert_eq!(prod.to_bigint(), a.to_bigint() * b.to_bigint());

        let bz = BigZ::from_int(3, 4);
        assert!(bz.norm_sq().lo_rational() <= rat(25, 1));
        assert!(bz.norm_sq().hi_rational() >= rat(25, 1));
    }

    #[test]
    fn trig_matches_independent_bigrational_taylor_crosscheck() {
        // Independent BigRational evaluation of cos(2*pi*(1/17)) and sin(2*pi*(1/17))
        let theta = rat(1, 17);
        let (pi_lo, pi_hi) = pi_rational_bounds();
        let two = BigRational::from_integer(BigInt::from(2));
        let x_lo = &two * pi_lo * &theta;
        let x_hi = &two * pi_hi * &theta;

        // Evaluate 10-term alternating Taylor series on BigRational endpoint bracket
        let eval_cos_rat = |x: &BigRational| -> (BigRational, BigRational) {
            let x2 = x * x;
            let mut sum = BigRational::zero();
            let mut term = BigRational::one();
            for k in 0..12usize {
                if k.is_multiple_of(2) {
                    sum += &term;
                } else {
                    sum -= &term;
                }
                let denom = BigRational::from_integer(BigInt::from(((2 * k + 1) * (2 * k + 2)) as u64));
                term = &term * &x2 / denom;
            }
            (&sum - &term, &sum + &term)
        };
        let (c_lo_a, c_hi_a) = eval_cos_rat(&x_lo);
        let (c_lo_b, c_hi_b) = eval_cos_rat(&x_hi);
        let ref_cos_lo = c_lo_a.min(c_lo_b);
        let ref_cos_hi = c_hi_a.max(c_hi_b);

        let sr_cos = cos_cycles(ScaleR::from_rational(&theta).unwrap());
        assert!(sr_cos.lo_rational() <= ref_cos_hi);
        assert!(sr_cos.hi_rational() >= ref_cos_lo);

        // Radians API check: exp_i_radians(pi / 2) encloses i
        let z_half_pi = exp_i_radians(half_pi_bounds());
        assert!(z_half_pi.re.contains_rational(&BigRational::zero()));
        assert!(z_half_pi.im.contains_rational(&BigRational::one()));
    }

    #[test]
    fn checked_div_tiny_divisors_and_overflow_return_sound_results() {
        let e23 = ScaleR::from_decimal_str("1e-23").unwrap();
        assert_eq!(e23.checked_div(e23).unwrap(), ScaleR::ONE);

        let e55 = ScaleR::from_decimal_str("1e-55").unwrap();
        assert_eq!(e55.checked_div(e55).unwrap(), ScaleR::ONE);

        let e30 = ScaleR::from_decimal_str("1e-30").unwrap();
        let neg_e30 = ScaleR::from_decimal_str("-1e-30").unwrap();
        assert_eq!(e30.checked_div(neg_e30).unwrap(), ScaleR::NEG_ONE);

        let three_e55 = ScaleR::from_decimal_str("3e-55").unwrap();
        let q_third = e55.checked_div(three_e55).unwrap();
        assert!(q_third.contains_rational(&rat(1, 3)));
        assert!(q_third.width_rational() <= BigRational::new(BigInt::one(), scale_bigint()));

        let neg_e55 = ScaleR::from_decimal_str("-1e-55").unwrap();
        let two_e55 = ScaleR::from_decimal_str("2e-55").unwrap();
        let four_e55 = ScaleR::from_decimal_str("4e-55").unwrap();
        let mixed_num = ScaleR::from_raw(neg_e55.lo, two_e55.hi);
        let pos_den = ScaleR::from_raw(two_e55.lo, four_e55.hi);
        let mixed_q = mixed_num.checked_div(pos_den).unwrap();
        assert!(mixed_q.contains_rational(&rat(-1, 2)));
        assert!(mixed_q.contains_rational(&rat(1, 1)));

        let pos_num = ScaleR::from_raw(e55.lo, two_e55.hi);
        let neg_den = ScaleR::from_raw(four_e55.lo.neg_val(), two_e55.hi.neg_val());
        let neg_q = pos_num.checked_div(neg_den).unwrap();
        assert!(neg_q.contains_rational(&rat(-1, 1)));
        assert!(neg_q.contains_rational(&rat(-1, 4)));

        // True quotient overflow must return Err rather than panicking
        let e20 = ScaleR::from_decimal_str("1e20").unwrap();
        let e_neg10 = ScaleR::from_decimal_str("1e-10").unwrap();
        assert!(e20.checked_div(e_neg10).is_err());

        let e22 = ScaleR::from_decimal_str("1e22").unwrap();
        assert!(e22.checked_div(e55).is_err());

        let umax = ScaleR::from_raw(I256::from_u256(U256::MAX), I256::from_u256(U256::MAX));
        let half = ScaleR::from_ratio_i128(1, 2).unwrap();
        assert!(umax.checked_div(half).is_err());

        // from_ratio_i128 overflow must also return Err cleanly
        assert!(ScaleR::from_ratio_i128(100_000_000_000_000_000_000_000i128, 1).is_err());
    }

    #[test]
    fn trig_cycles_pair_handles_extreme_wide_and_narrow_intervals() {
        let wide_22 = ScaleR::from_rational_pair(
            &parse_decimal_rational("-1e22").unwrap(),
            &parse_decimal_rational("1e22").unwrap(),
        )
        .unwrap();
        assert_eq!(
            trig_cycles_pair(wide_22),
            (ScaleR::UNIT_CIRCLE_BOUND, ScaleR::UNIT_CIRCLE_BOUND)
        );

        let full_i256 = ScaleR::from_raw(
            I256::from_parts(true, U256::MAX),
            I256::from_parts(false, U256::MAX),
        );
        assert_eq!(
            trig_cycles_pair(full_i256),
            (ScaleR::UNIT_CIRCLE_BOUND, ScaleR::UNIT_CIRCLE_BOUND)
        );

        // Narrow interval near +1e21 (exact integer => [0, 1/8] mod 1)
        let pos_21 = ScaleR::from_rational_pair(
            &parse_decimal_rational("1e21").unwrap(),
            &(parse_decimal_rational("1e21").unwrap() + rat(1, 8)),
        )
        .unwrap();
        let (c_pos, s_pos) = trig_cycles_pair(pos_21);
        assert!(c_pos.lo_rational() > rat(7, 10));
        assert_eq!(c_pos.hi, ScaleR::ONE.hi);
        assert!(s_pos.lo <= I256::ZERO);
        assert!(s_pos.hi_rational() < rat(72, 100));

        // Narrow interval near -1e21 (exact integer => [3/4, 1] mod 1)
        let neg_21 = ScaleR::from_rational_pair(
            &(parse_decimal_rational("-1e21").unwrap() - rat(1, 4)),
            &parse_decimal_rational("-1e21").unwrap(),
        )
        .unwrap();
        let (c_neg, s_neg) = trig_cycles_pair(neg_21);
        assert!(c_neg.lo >= I256::ZERO);
        assert_eq!(c_neg.hi, ScaleR::ONE.hi);
        assert_eq!(s_neg.lo, ScaleR::NEG_ONE.lo);
        assert!(s_neg.hi <= I256::ZERO);

        // Negative I256::MAX extreme point & narrow interval (exercises k * S < -2^256)
        let s_big = scale_bigint();
        let u256_max_big = U256::MAX.to_bigint();
        let rem = &u256_max_big % &s_big;
        let neg_max_lo = I256::from_parts(true, U256::MAX);
        let neg_max_pt = ScaleR::from_raw(neg_max_lo, neg_max_lo);
        let frac_pt_i256 = I256::from_bigint(&(&s_big - &rem)).unwrap();
        assert_eq!(
            trig_cycles_pair(neg_max_pt),
            trig_cycles_pair(ScaleR::from_raw(frac_pt_i256, frac_pt_i256))
        );

        let quarter = u256_div_u64_exact(SCALE_U256, 4);
        let neg_max_hi = I256::from_parts(true, U256::MAX.sub_assuming_ge(quarter));
        let frac_hi_i256 = I256::from_bigint(&(&s_big - &rem + (&s_big / BigInt::from(4u32)))).unwrap();
        assert_eq!(
            trig_cycles_pair(ScaleR::from_raw(neg_max_lo, neg_max_hi)),
            trig_cycles_pair(ScaleR::from_raw(frac_pt_i256, frac_hi_i256))
        );

        // Positive I256::MAX narrow interval
        let pos_max_hi = I256::from_parts(false, U256::MAX);
        let pos_max_lo = I256::from_parts(false, U256::MAX.sub_assuming_ge(quarter));
        let pos_lo_rem = (&u256_max_big - (&s_big / BigInt::from(4u32))) % &s_big;
        let pos_frac_lo = I256::from_bigint(&pos_lo_rem).unwrap();
        let pos_frac_hi = I256::from_bigint(&(&pos_lo_rem + (&s_big / BigInt::from(4u32)))).unwrap();
        assert_eq!(
            trig_cycles_pair(ScaleR::from_raw(pos_max_lo, pos_max_hi)),
            trig_cycles_pair(ScaleR::from_raw(pos_frac_lo, pos_frac_hi))
        );
    }
}
