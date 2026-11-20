//! Numeric inputs for the zero-float checkers.
//!
//! `tower_forms.py` and `quantum_forms.py` accept `int`, `Fraction` and (to
//! refuse it) `float`. [`Scalar`] keeps that distinction so the float refusal
//! paths port faithfully; everything else is exact.
//!
//! Copied from omega_codex code/rust/checks/normal_forms/src/domain/scalar.rs
//! (port of simplex-normal-forms 17a9adf the int/Fraction/float inputs of normal_forms/domain/quantum_forms.py; no single Python file).
//! AuthorityEffect: None.

use num_bigint::BigInt;
use num_rational::BigRational;

use super::error::{DomainError, DomainResult};
use super::pyfmt;

/// A Python number as passed to the zero-float checkers.
#[derive(Debug, Clone, PartialEq)]
pub enum Scalar {
    /// A Python `int`.
    Int(BigInt),
    /// A `fractions.Fraction`.
    Rational(BigRational),
    /// A Python `float`; refused wherever the source refuses floats.
    Float(f64),
}

impl Scalar {
    /// True for a `float` value (`isinstance(x, float)`).
    pub fn is_float(&self) -> bool {
        matches!(self, Scalar::Float(_))
    }

    /// `Fraction(x)`: exact for every finite input, `ValueError` for NaN and infinities.
    pub fn to_rational(&self) -> DomainResult<BigRational> {
        match self {
            Scalar::Int(i) => Ok(BigRational::from_integer(i.clone())),
            Scalar::Rational(r) => Ok(r.clone()),
            Scalar::Float(f) => pyfmt::rational_from_f64(*f).ok_or_else(|| {
                if f.is_nan() {
                    DomainError::value("cannot convert NaN to integer ratio")
                } else {
                    DomainError::value("cannot convert Infinity to integer ratio")
                }
            }),
        }
    }
}

impl From<i64> for Scalar {
    fn from(v: i64) -> Self {
        Scalar::Int(BigInt::from(v))
    }
}

impl From<i32> for Scalar {
    fn from(v: i32) -> Self {
        Scalar::Int(BigInt::from(v))
    }
}

impl From<BigInt> for Scalar {
    fn from(v: BigInt) -> Self {
        Scalar::Int(v)
    }
}

impl From<BigRational> for Scalar {
    fn from(v: BigRational) -> Self {
        Scalar::Rational(v)
    }
}

impl From<f64> for Scalar {
    fn from(v: f64) -> Self {
        Scalar::Float(v)
    }
}
