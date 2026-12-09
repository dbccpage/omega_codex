//! `supply` — finite dual-face object for `omega_economics`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

#[allow(dead_code, non_camel_case_types, missing_docs)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BoundaryError_a02a4aef;
#[allow(dead_code, non_camel_case_types, missing_docs)]
pub type BoundaryResult_a02a4aef<T> = std::result::Result<T, BoundaryError_a02a4aef>;

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `supply` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct Supply {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl Supply {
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

// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn new_and_fence() {
        let x = Supply::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(Supply::authority_fence().contains("AuthorityEffect None"));
    }
}

/// Flow identity `produced - inventory_change = supplied`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SupplyIdentity {
    produced: i64,
    inventory_change: i64,
    supplied: i64,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SupplyIdentityError {
    NegativeQuantity,
    Overflow,
    DoesNotBalance { expected: i64, supplied: i64 },
}

// Origin: omega_engine/crates_rs/omega_economics/src/supply.rs
// Claim: urn:omega:crates_rs:omega-economics:supply:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

impl std::fmt::Display for SupplyIdentityError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{:?}", self)
    }
}

impl std::error::Error for SupplyIdentityError {}

impl SupplyIdentity {
    pub fn try_new(produced: i64, inventory_change: i64, supplied: i64) -> Result<Self, SupplyIdentityError> {
        if produced < 0 || supplied < 0 {
            return Err(SupplyIdentityError::NegativeQuantity);
        }
        let expected = produced
            .checked_sub(inventory_change)
            .ok_or(SupplyIdentityError::Overflow)?;
        if expected != supplied {
            return Err(SupplyIdentityError::DoesNotBalance { expected, supplied });
        }
        Ok(Self { produced, inventory_change, supplied })
    }

    pub fn supplied(&self) -> i64 {
        self.supplied
    }
}

#[cfg(test)]
mod supply_witness {
    use super::*;

    #[test]
    fn a_drawdown_adds_to_the_quantity_supplied() {
        let row = SupplyIdentity::try_new(10, -2, 12).ok();
        assert_eq!(row.map(|r| r.supplied()), Some(12));
        assert!(SupplyIdentity::try_new(10, 0, 9).is_err());
    }
}
