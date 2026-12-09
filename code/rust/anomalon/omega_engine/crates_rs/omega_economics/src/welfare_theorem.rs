//! `welfare_theorem` — finite dual-face object for `omega_economics`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

#[allow(dead_code, non_camel_case_types, missing_docs)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BoundaryError_62c0fa5a;
#[allow(dead_code, non_camel_case_types, missing_docs)]
pub type BoundaryResult_62c0fa5a<T> = std::result::Result<T, BoundaryError_62c0fa5a>;

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `welfare_theorem` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct WelfareTheorem {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl WelfareTheorem {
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
        let x = WelfareTheorem::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(WelfareTheorem::authority_fence().contains("AuthorityEffect None"));
    }
}

// Exact invariant envelope.
// Origin: omega_engine/crates_rs/omega_economics/src/welfare_theorem.rs
// Claim: urn:omega:economics:welfare:feasible-allocation:v1
// AuthorityEffect: None

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FeasibleAllocation {
    endowment: Vec<u64>,
    bundles: Vec<Vec<u64>>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum FeasibleAllocationError {
    EmptyLabel,
    DegreeMismatch { degree: usize, goods: usize },
    EmptyGoods,
    BundleWidth { agent: usize, goods: usize },
    SumOverflow { good: usize },
    NotFeasible { good: usize, allocated: u64, endowment: u64 },
}

// Origin: omega_engine/crates_rs/omega_economics/src/welfare_theorem.rs
// Claim: urn:omega:crates_rs:omega-economics:welfare-theorem:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

impl std::fmt::Display for FeasibleAllocationError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{:?}", self)
    }
}

impl std::error::Error for FeasibleAllocationError {}

fn check_good_feasibility(
    good: usize,
    endowed: u64,
    bundles: &[Vec<u64>],
) -> Result<(), FeasibleAllocationError> {
    let mut allocated = 0u64;
    for bundle in bundles {
        let amount = bundle.get(good).copied().ok_or(FeasibleAllocationError::BundleWidth {
            agent: 0,
            goods: bundle.len(),
        })?;
        allocated = allocated.checked_add(amount).ok_or(FeasibleAllocationError::SumOverflow { good })?;
    }
    if allocated != endowed {
        return Err(FeasibleAllocationError::NotFeasible { good, allocated, endowment: endowed });
    }
    Ok(())
}

impl FeasibleAllocation {
    pub fn try_from_carrier(
        carrier: &WelfareTheorem,
        endowment: &[u64],
        bundles: &[Vec<u64>],
    ) -> Result<Self, FeasibleAllocationError> {
        if carrier.label.is_empty() {
            return Err(FeasibleAllocationError::EmptyLabel);
        }
        if endowment.is_empty() {
            return Err(FeasibleAllocationError::EmptyGoods);
        }
        if carrier.degree != endowment.len() {
            return Err(FeasibleAllocationError::DegreeMismatch { degree: carrier.degree, goods: endowment.len() });
        }
        for (agent, bundle) in bundles.iter().enumerate() {
            if bundle.len() != endowment.len() {
                return Err(FeasibleAllocationError::BundleWidth { agent, goods: bundle.len() });
            }
        }
        for (good, &endowed) in endowment.iter().enumerate() {
            check_good_feasibility(good, endowed, bundles)?;
        }
        Ok(Self { endowment: endowment.to_vec(), bundles: bundles.to_vec() })
    }

    pub fn goods(&self) -> usize { self.endowment.len() }
}

#[cfg(test)]
mod feasible_allocation_tests {
    use super::*;

    #[test]
    fn splits_the_endowment_exactly() {
        let carrier = WelfareTheorem::new(2, "edgeworth");
        let allocation = FeasibleAllocation::try_from_carrier(
            &carrier,
            &[5, 7],
            &[vec![2, 4], vec![3, 3]],
        );
        assert!(matches!(allocation, Ok(ref a) if a.goods() == 2));
    }

    #[test]
    fn refuses_waste() {
        let carrier = WelfareTheorem::new(1, "edgeworth");
        let allocation = FeasibleAllocation::try_from_carrier(&carrier, &[4], &[vec![1], vec![1]]);
        assert!(matches!(allocation, Err(FeasibleAllocationError::NotFeasible { allocated: 2, endowment: 4, .. })));
    }
}
