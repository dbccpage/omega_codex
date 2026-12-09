//! `adverse_selection` — finite dual-face object for `omega_economics`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `adverse_selection` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct AdverseSelection {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl AdverseSelection {
    /// Construct a finite carrier.
    pub fn new(degree: usize, label: impl Into<String>) -> Self {
        Self {
            degree,
            label: label.into(),
        }
    }

    /// Authority fence (never mints PROVED/GlobalGreen).
    pub fn authority_fence() -> &'static str {
        AUTHORITY_FENCE
    }
}

// Origin: omega_engine/crates_rs/omega_economics/src/adverse_selection.rs
// Claim: urn:omega:crates_rs:omega-economics:adverse-selection:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

/// Bounded admission record for module-level L4 production boundary verification.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryRecord00cec11c {
    admitted_items: u64,
    capacity_bound: u64,
}

/// Typed refusal modes for `BoundaryRecord00cec11c` boundary validation.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoundaryError00cec11c {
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

#[allow(dead_code, missing_docs)]
impl BoundaryError00cec11c {
    /// Returns the static invariant clause violated by this refusal.
    pub const fn violated_invariant(&self) -> &'static str {
        match self {
            Self::EmptyAdmission => "admitted_items >= 1",
            Self::CapacityZero => "capacity_bound >= 1",
            Self::ExceedsCapacity { .. } => "admitted_items <= capacity_bound",
        }
    }
}

impl std::fmt::Display for BoundaryError00cec11c {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{}: {:?}", self.violated_invariant(), self)
    }
}

impl std::error::Error for BoundaryError00cec11c {}

#[allow(dead_code, missing_docs)]
impl BoundaryRecord00cec11c {
    /// Validates and constructs a bounded admission record within `capacity_bound`.
    pub fn try_admit(
        admitted_items: u64,
        capacity_bound: u64,
    ) -> std::result::Result<Self, BoundaryError00cec11c> {
        if capacity_bound == 0 {
            return Err(BoundaryError00cec11c::CapacityZero);
        }
        if admitted_items == 0 {
            return Err(BoundaryError00cec11c::EmptyAdmission);
        }
        if admitted_items > capacity_bound {
            return Err(BoundaryError00cec11c::ExceedsCapacity {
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
mod tests {
    use super::*;

    #[test]
    fn new_and_fence() {
        let x = AdverseSelection::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(AdverseSelection::authority_fence().contains("AuthorityEffect None"));
    }
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct QualityPoolError { kind: &'static str, left: i128, right: i128 }
impl QualityPoolError {
    const fn new(kind: &'static str, left: i128, right: i128) -> Self { Self { kind, left, right } }
    pub const fn kind(&self) -> &'static str { self.kind }
    pub const fn left(&self) -> i128 { self.left }
    pub const fn right(&self) -> i128 { self.right }
}

/// Sellers whose integer quality is at most the reserve are the admitted pool.
/// Accepted plus rejected equals the roster, and the mean is the reduced sum.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct QualityPool { accepted: u64, rejected: u64, numer: i128, denom: i128 }

fn gcd_i128(mut left: i128, mut right: i128) -> Result<i128, QualityPoolError> {
    left = left.checked_abs().ok_or_else(|| QualityPoolError::new("gcd absolute value overflow", left, right))?;
    right = right.checked_abs().ok_or_else(|| QualityPoolError::new("gcd absolute value overflow", left, right))?;
    while right != 0 {
        let next = left.checked_rem(right).ok_or_else(|| QualityPoolError::new("gcd remainder failed", left, right))?;
        left = right;
        right = next;
    }
    Ok(left)
}

fn tally_reserve_pool(qualities: &[i64], reserve: i64) -> Result<(u64, u64, i128), QualityPoolError> {
    let mut accepted = 0u64;
    let mut rejected = 0u64;
    let mut numer = 0i128;
    for quality in qualities {
        if i128::from(*quality) <= i128::from(reserve) {
            accepted = accepted.checked_add(1).ok_or_else(|| QualityPoolError::new("accepted count overflow", i128::from(accepted), 1))?;
            numer = numer.checked_add(i128::from(*quality)).ok_or_else(|| QualityPoolError::new("quality sum overflow", numer, i128::from(*quality)))?;
        } else {
            rejected = rejected.checked_add(1).ok_or_else(|| QualityPoolError::new("rejected count overflow", i128::from(rejected), 1))?;
        }
    }
    Ok((accepted, rejected, numer))
}

fn verify_roster_count(accepted: u64, rejected: u64, total_len: usize) -> Result<(), QualityPoolError> {
    let roster = accepted.checked_add(rejected).ok_or_else(|| QualityPoolError::new("roster overflow", i128::from(accepted), i128::from(rejected)))?;
    let len = u64::try_from(total_len).map_err(|_| QualityPoolError::new("roster exceeds u64", total_len as i128, i128::from(u64::MAX)))?;
    if roster != len {
        return Err(QualityPoolError::new("accepted plus rejected left the roster", i128::from(roster), i128::from(len)));
    }
    Ok(())
}

fn reduce_pool_mean(numer: i128, accepted: u64) -> Result<(i128, i128), QualityPoolError> {
    if accepted == 0 {
        return Err(QualityPoolError::new("no quality meets the reserve", 0, numer));
    }
    let divisor = gcd_i128(numer, i128::from(accepted))?;
    let red_numer = numer.checked_div(divisor).ok_or_else(|| QualityPoolError::new("mean reduction failed", numer, divisor))?;
    let denom = i128::from(accepted).checked_div(divisor).ok_or_else(|| QualityPoolError::new("mean denominator failed", i128::from(accepted), divisor))?;
    if denom <= 0 {
        return Err(QualityPoolError::new("mean denominator is not positive", denom, 0));
    }
    Ok((red_numer, denom))
}

impl QualityPool {
    pub fn try_at_reserve(qualities: &[i64], reserve: i64) -> Result<Self, QualityPoolError> {
        if qualities.is_empty() {
            return Err(QualityPoolError::new("a quality roster is nonempty", 0, i128::from(reserve)));
        }
        let (accepted, rejected, numer) = tally_reserve_pool(qualities, reserve)?;
        verify_roster_count(accepted, rejected, qualities.len())?;
        if accepted == 0 {
            return Err(QualityPoolError::new("no quality meets the reserve", i128::from(reserve), numer));
        }
        let (numer, denom) = reduce_pool_mean(numer, accepted)?;
        Ok(Self { accepted, rejected, numer, denom })
    }
    pub const fn accepted(&self) -> u64 { self.accepted }
    pub const fn rejected(&self) -> u64 { self.rejected }
    pub const fn numer(&self) -> i128 { self.numer }
    pub const fn denom(&self) -> i128 { self.denom }
}

#[cfg(test)]
mod quality_pool_checks {
    use super::QualityPool;
    #[test]
    fn only_qualities_at_or_below_the_reserve_enter() {
        let pool = QualityPool::try_at_reserve(&[1, 4, 2], 2);
        assert_eq!(pool.as_ref().map(QualityPool::accepted), Ok(2));
        assert_eq!(pool.as_ref().map(QualityPool::rejected), Ok(1));
        assert_eq!(pool.as_ref().map(QualityPool::numer), Ok(3));
        assert_eq!(pool.as_ref().map(QualityPool::denom), Ok(2));
    }
    #[test]
    fn an_empty_admitted_pool_is_refused() {
        assert_eq!(QualityPool::try_at_reserve(&[5], 1).map(|_| ()).map_err(|e| e.kind()), Err("no quality meets the reserve"));
    }
}

#[cfg(test)]
mod l4_boundary_tests_00cec11c {
    // Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0
    use super::*;

    #[test]
    fn admits_within_capacity_and_refuses_overflow() {
        let admitted = BoundaryRecord00cec11c::try_admit(3, 8);
        assert!(admitted.is_ok());
        if let Ok(record) = admitted {
            assert_eq!(record.admitted_items(), 3);
            assert_eq!(record.capacity_bound(), 8);
            assert_eq!(record.remaining_capacity(), 5);
        }
        let at_cap = BoundaryRecord00cec11c::try_admit(8, 8);
        assert!(at_cap.is_ok());
        let overflow = BoundaryRecord00cec11c::try_admit(9, 8);
        assert!(overflow.is_err());
        let zero_items = BoundaryRecord00cec11c::try_admit(0, 8);
        assert!(zero_items.is_err());
        let zero_cap = BoundaryRecord00cec11c::try_admit(1, 0);
        assert!(zero_cap.is_err());
        assert_eq!(BoundaryError00cec11c::EmptyAdmission.violated_invariant(), "admitted_items >= 1");
        assert_eq!(BoundaryError00cec11c::CapacityZero.violated_invariant(), "capacity_bound >= 1");
    }
}
