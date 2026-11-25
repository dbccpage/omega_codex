//! Exact rational arithmetic (`Ratio { num: i64, den: u64 }`) with zero floating-point types.
//!
//! All values are kept in lowest terms with `den > 0`. Comparisons use `i128`
//! cross-multiplication and arithmetic uses checked operations to fail closed on overflow.
//!
//! AuthorityEffect: None.

use std::cmp::Ordering;
use std::fmt;

/// Error returned when constructing or operating on exact rationals.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum RatioError {
    ZeroDenominator,
    Overflow,
    DivisionByZero,
    ParseError(String),
}

impl fmt::Display for RatioError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::ZeroDenominator => write!(f, "denominator must be strictly positive"),
            Self::Overflow => write!(f, "exact rational arithmetic overflow"),
            Self::DivisionByZero => write!(f, "division by zero in exact rational"),
            Self::ParseError(s) => write!(f, "invalid rational representation: {s}"),
        }
    }
}

impl std::error::Error for RatioError {}

/// Normalized exact rational number `num / den` with `den >= 1` and `gcd(|num|, den) == 1`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct Ratio {
    pub num: i64,
    pub den: u64,
}

fn gcd_u128(mut a: u128, mut b: u128) -> u128 {
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    a
}

impl Ratio {
    pub const ZERO: Self = Self { num: 0, den: 1 };
    pub const ONE: Self = Self { num: 1, den: 1 };

    /// Constructs a normalized `Ratio` from `(num, den)`, failing closed if `den == 0`.
    pub fn new(num: i64, den: u64) -> Result<Self, RatioError> {
        if den == 0 {
            return Err(RatioError::ZeroDenominator);
        }
        Self::from_i128(i128::from(num), i128::from(den))
    }

    /// Constructs a normalized `Ratio` from signed numerator and denominator.
    pub fn from_signed(num: i64, den: i64) -> Result<Self, RatioError> {
        if den == 0 {
            return Err(RatioError::ZeroDenominator);
        }
        Self::from_i128(i128::from(num), i128::from(den))
    }

    /// Constructs an integer `Ratio`.
    pub const fn from_int(n: i64) -> Self {
        Self { num: n, den: 1 }
    }

    fn from_i128(mut num: i128, mut den: i128) -> Result<Self, RatioError> {
        if den == 0 {
            return Err(RatioError::ZeroDenominator);
        }
        if den < 0 {
            num = num.checked_neg().ok_or(RatioError::Overflow)?;
            den = den.checked_neg().ok_or(RatioError::Overflow)?;
        }
        if num == 0 {
            return Ok(Self::ZERO);
        }
        let abs_num = num.unsigned_abs();
        let abs_den = den.unsigned_abs();
        let g = gcd_u128(abs_num, abs_den);
        let reduced_num = num / (g as i128);
        let reduced_den = abs_den / g;
        let final_num = i64::try_from(reduced_num).map_err(|_| RatioError::Overflow)?;
        let final_den = u64::try_from(reduced_den).map_err(|_| RatioError::Overflow)?;
        Ok(Self {
            num: final_num,
            den: final_den,
        })
    }

    /// Parses `"a/b"` or `"a"` into an exact normalized `Ratio`.
    pub fn parse(s: &str) -> Result<Self, RatioError> {
        let trimmed = s.trim();
        if let Some((left, right)) = trimmed.split_once('/') {
            let n: i64 = left
                .trim()
                .parse()
                .map_err(|_| RatioError::ParseError(trimmed.to_string()))?;
            let d: i64 = right
                .trim()
                .parse()
                .map_err(|_| RatioError::ParseError(trimmed.to_string()))?;
            if d <= 0 {
                return Err(RatioError::ZeroDenominator);
            }
            Self::new(n, d as u64)
        } else {
            let n: i64 = trimmed
                .parse()
                .map_err(|_| RatioError::ParseError(trimmed.to_string()))?;
            Ok(Self::from_int(n))
        }
    }

    pub const fn is_zero(self) -> bool {
        self.num == 0
    }

    pub const fn is_negative(self) -> bool {
        self.num < 0
    }

    pub const fn is_positive(self) -> bool {
        self.num > 0
    }

    pub fn checked_add(self, rhs: Self) -> Result<Self, RatioError> {
        let a = i128::from(self.num)
            .checked_mul(i128::from(rhs.den))
            .ok_or(RatioError::Overflow)?;
        let b = i128::from(rhs.num)
            .checked_mul(i128::from(self.den))
            .ok_or(RatioError::Overflow)?;
        let num = a.checked_add(b).ok_or(RatioError::Overflow)?;
        let den = i128::from(self.den)
            .checked_mul(i128::from(rhs.den))
            .ok_or(RatioError::Overflow)?;
        Self::from_i128(num, den)
    }

    pub fn checked_sub(self, rhs: Self) -> Result<Self, RatioError> {
        let a = i128::from(self.num)
            .checked_mul(i128::from(rhs.den))
            .ok_or(RatioError::Overflow)?;
        let b = i128::from(rhs.num)
            .checked_mul(i128::from(self.den))
            .ok_or(RatioError::Overflow)?;
        let num = a.checked_sub(b).ok_or(RatioError::Overflow)?;
        let den = i128::from(self.den)
            .checked_mul(i128::from(rhs.den))
            .ok_or(RatioError::Overflow)?;
        Self::from_i128(num, den)
    }

    pub fn checked_mul(self, rhs: Self) -> Result<Self, RatioError> {
        let num = i128::from(self.num)
            .checked_mul(i128::from(rhs.num))
            .ok_or(RatioError::Overflow)?;
        let den = i128::from(self.den)
            .checked_mul(i128::from(rhs.den))
            .ok_or(RatioError::Overflow)?;
        Self::from_i128(num, den)
    }

    pub fn checked_div(self, rhs: Self) -> Result<Self, RatioError> {
        if rhs.num == 0 {
            return Err(RatioError::DivisionByZero);
        }
        let num = i128::from(self.num)
            .checked_mul(i128::from(rhs.den))
            .ok_or(RatioError::Overflow)?;
        let den = i128::from(self.den)
            .checked_mul(i128::from(rhs.num))
            .ok_or(RatioError::Overflow)?;
        Self::from_i128(num, den)
    }

    /// Computes `self^exp` using binary exponentiation with checked arithmetic.
    pub fn checked_pow(self, mut exp: u32) -> Result<Self, RatioError> {
        let mut base = self;
        let mut acc = Self::ONE;
        while exp > 0 {
            if exp & 1 == 1 {
                acc = acc.checked_mul(base)?;
            }
            exp >>= 1;
            if exp > 0 {
                base = base.checked_mul(base)?;
            }
        }
        Ok(acc)
    }

    /// Formats as `"num/den"` (always showing denominator, or canonical `"num/den"`).
    pub fn to_fraction_string(self) -> String {
        format!("{}/{}", self.num, self.den)
    }

    /// Formats matching Python `str(Fraction(n, d))` (`"num"` when `den == 1`, else `"num/den"`).
    pub fn to_python_str(self) -> String {
        if self.den == 1 {
            format!("{}", self.num)
        } else {
            format!("{}/{}", self.num, self.den)
        }
    }
}

impl Ord for Ratio {
    fn cmp(&self, other: &Self) -> Ordering {
        let lhs = i128::from(self.num) * i128::from(other.den);
        let rhs = i128::from(other.num) * i128::from(self.den);
        lhs.cmp(&rhs)
    }
}

impl PartialOrd for Ratio {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl fmt::Display for Ratio {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.den == 1 {
            write!(f, "{}", self.num)
        } else {
            write!(f, "{}/{}", self.num, self.den)
        }
    }
}
