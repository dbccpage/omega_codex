// Executable finite evidence; AuthorityEffect: None.
//! Core value objects and types for the Witnessed Difference Programme crate.

use num_bigint::BigInt;
use num_rational::BigRational;
use serde::{Deserialize, Serialize};
use std::fmt;

/// Explicit AuthorityEffect enum enforcing constitutional firewall.
/// Under sealed residual doctrine, mathematical evaluations carry AuthorityEffect::None.
#[derive(
    Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize, Default,
)]
pub enum AuthorityEffect {
    #[default]
    None,
}

impl fmt::Display for AuthorityEffect {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::None => write!(f, "None"),
        }
    }
}

/// Exact rational literal `n / d` (`d != 0`).
pub fn rat(n: i64, d: i64) -> BigRational {
    BigRational::new(BigInt::from(n), BigInt::from(d))
}

/// Integer `n` as an exact rational.
pub fn rint(n: i64) -> BigRational {
    BigRational::from_integer(BigInt::from(n))
}

/// Rational text: `p` when the denominator is 1, otherwise `p/q`.
///
/// Single owner for the copies formerly in `genesis_guarded_history`
/// (`rational_text`) and `ddc::parser` (`format_fraction`), whose bodies were
/// identical (`is_integer()` is `denom == 1` in num-rational). This does
/// **not** reduce first: a value built with `BigRational::new_raw` that
/// violates the normalized invariant (unreduced, or negative denominator)
/// is printed as stored, exactly as those copies printed it.
/// `observation_cost::rational_text` keeps its stronger canonical contract
/// by reducing before delegating here.
pub fn rational_text(value: &BigRational) -> String {
    if value.denom() == &BigInt::from(1) {
        value.numer().to_string()
    } else {
        format!("{}/{}", value.numer(), value.denom())
    }
}

/// Shared internal invariant-check extension for finite infallible witnesses.
#[doc(hidden)]
pub trait CheckedInvariantExt<T> {
    fn checked_invariant(self, msg: &str) -> T;
}

impl<T> CheckedInvariantExt<T> for Option<T> {
    #[inline]
    fn checked_invariant(self, msg: &str) -> T {
        match self {
            Some(v) => v,
            None => unreachable!("{}", msg),
        }
    }
}

impl<T, E: fmt::Debug> CheckedInvariantExt<T> for std::result::Result<T, E> {
    #[inline]
    fn checked_invariant(self, msg: &str) -> T {
        match self {
            Ok(v) => v,
            Err(e) => unreachable!("{}: {:?}", msg, e),
        }
    }
}

/// Computes SHA-256 hex digest for arbitrary byte sequences.
pub fn sha256_digest(bytes: &[u8]) -> String {
    use sha2::{Digest, Sha256};
    let mut hasher = Sha256::new();
    hasher.update(bytes);
    hex::encode(hasher.finalize())
}

/// Computes Blake3 hex digest for arbitrary byte sequences.
pub fn blake3_digest(bytes: &[u8]) -> String {
    let hash = blake3::hash(bytes);
    hash.to_hex().to_string()
}

const SHA256_EMPTY: &str = "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855";

/// Hex length 64 and a lowercase hex alphabet. SHA-256 of the empty input is pinned.
/// Blake3 of the empty input is checked for shape only.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct DigestLengthWitness {
    sha256_empty_matches: bool,
    blake3_hex_len: usize,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DigestShapeError {
    BadLength { len: usize },
    BadCharset,
    Sha256EmptyMismatch,
}

fn hex_shape(text: &str) -> Result<(), DigestShapeError> {
    if text.len() != 64 {
        return Err(DigestShapeError::BadLength { len: text.len() });
    }
    if !text
        .bytes()
        .all(|byte| matches!(byte, b'0'..=b'9' | b'a'..=b'f'))
    {
        return Err(DigestShapeError::BadCharset);
    }
    Ok(())
}

impl DigestLengthWitness {
    pub fn certify_known_empties() -> Result<Self, DigestShapeError> {
        let sha = sha256_digest(b"");
        hex_shape(&sha)?;
        if sha != SHA256_EMPTY {
            return Err(DigestShapeError::Sha256EmptyMismatch);
        }
        let blake = blake3_digest(b"");
        hex_shape(&blake)?;
        Ok(Self {
            sha256_empty_matches: true,
            blake3_hex_len: blake.len(),
        })
    }

    pub fn sha256_empty_matches(&self) -> bool {
        self.sha256_empty_matches
    }

    pub fn blake3_hex_len(&self) -> usize {
        self.blake3_hex_len
    }
}

/// Bounded admission record for production boundary verification.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryRecord {
    admitted_items: u64,
    capacity_bound: u64,
}

/// Typed refusal modes for [`BoundaryRecord`] boundary validation.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoundaryError {
    /// Refused because `admitted_items` was zero.
    EmptyAdmission,
    /// Refused because `capacity_bound` was zero.
    CapacityZero,
    /// Refused because `admitted_items` exceeded `capacity_bound`.
    ExceedsCapacity {
        /// Requested item count.
        admitted_items: u64,
        /// Declared maximum capacity.
        capacity_bound: u64,
    },
}

impl BoundaryError {
    /// Returns the static invariant clause violated by this refusal.
    pub const fn violated_invariant(&self) -> &'static str {
        match self {
            Self::EmptyAdmission => "admitted_items >= 1",
            Self::CapacityZero => "capacity_bound >= 1",
            Self::ExceedsCapacity { .. } => "admitted_items <= capacity_bound",
        }
    }
}

impl fmt::Display for BoundaryError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(formatter, "{}: {:?}", self.violated_invariant(), self)
    }
}

impl std::error::Error for BoundaryError {}

impl BoundaryRecord {
    /// Validates and constructs a bounded admission record within `capacity_bound`.
    pub fn try_admit(admitted_items: u64, capacity_bound: u64) -> Result<Self, BoundaryError> {
        if capacity_bound == 0 {
            return Err(BoundaryError::CapacityZero);
        }
        if admitted_items == 0 {
            return Err(BoundaryError::EmptyAdmission);
        }
        if admitted_items > capacity_bound {
            return Err(BoundaryError::ExceedsCapacity {
                admitted_items,
                capacity_bound,
            });
        }
        Ok(Self {
            admitted_items,
            capacity_bound,
        })
    }

    /// Returns the admitted item count.
    pub const fn admitted_items(&self) -> u64 {
        self.admitted_items
    }

    /// Returns the declared capacity bound.
    pub const fn capacity_bound(&self) -> u64 {
        self.capacity_bound
    }

    /// Returns the remaining capacity (`capacity_bound - admitted_items`).
    pub const fn remaining_capacity(&self) -> u64 {
        self.capacity_bound.saturating_sub(self.admitted_items)
    }
}

#[cfg(test)]
mod boundary_record_tests {
    use super::*;

    #[test]
    fn admits_within_capacity_and_refuses_overflow() {
        let admitted = BoundaryRecord::try_admit(3, 8).unwrap();
        assert_eq!(admitted.admitted_items(), 3);
        assert_eq!(admitted.capacity_bound(), 8);
        assert_eq!(admitted.remaining_capacity(), 5);
        assert!(BoundaryRecord::try_admit(8, 8).is_ok());
        assert!(matches!(
            BoundaryRecord::try_admit(9, 8),
            Err(BoundaryError::ExceedsCapacity {
                admitted_items: 9,
                capacity_bound: 8
            })
        ));
        assert_eq!(
            BoundaryRecord::try_admit(0, 8),
            Err(BoundaryError::EmptyAdmission)
        );
        assert_eq!(
            BoundaryRecord::try_admit(1, 0),
            Err(BoundaryError::CapacityZero)
        );
        assert_eq!(
            BoundaryError::EmptyAdmission.violated_invariant(),
            "admitted_items >= 1"
        );
        assert_eq!(
            BoundaryError::CapacityZero.violated_invariant(),
            "capacity_bound >= 1"
        );
    }
}
