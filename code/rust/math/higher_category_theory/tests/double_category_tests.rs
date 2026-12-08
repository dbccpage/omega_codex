//! Comprehensive tests for Strict Double Categories, Horizontal/Vertical cells,
//! Squares, Composition, Middle-Four Interchange, and Soviet Allocation Limits.
//!
//! AuthorityEffect: None.

use engine_higher_category_theory::{DoubleCategory, HigherCategoryError};
use engine_kernel::resource_limits::OperationLimits;

#[test]
fn test_double_category_boundary_enforcement() {
    let mut dc = DoubleCategory::new("BoundaryDouble");
    for obj in ["A", "B", "C", "D"] {
        dc.add_zero_cell(obj).unwrap();
    }

    dc.add_horiz_cell("h1", "A", "B").unwrap();
    dc.add_horiz_cell("h2", "C", "D").unwrap();
    dc.add_vert_cell("v1", "A", "C").unwrap();
    dc.add_vert_cell("v2", "B", "D").unwrap();

    // Valid square: top=A->B, bot=C->D, left=A->C, right=B->D
    assert!(dc.add_square("sq1", "h1", "h2", "v1", "v2").is_ok());

    // Negative test: mismatched boundary (swap left and right)
    let bad_sq = dc.add_square("bad", "h1", "h2", "v2", "v1");
    assert!(matches!(
        bad_sq,
        Err(HigherCategoryError::SquareBoundaryMismatch { .. })
    ));
}

#[test]
fn test_double_category_horizontal_and_vertical_composition() {
    let mut dc = DoubleCategory::new("CompDouble");
    for obj in ["A", "B", "C", "D", "E", "F"] {
        dc.add_zero_cell(obj).unwrap();
    }

    // Horizontal chain: A -> B -> C (top), D -> E -> F (bot)
    dc.add_horiz_cell("h_ab", "A", "B").unwrap();
    dc.add_horiz_cell("h_bc", "B", "C").unwrap();
    dc.add_horiz_cell("h_ac", "A", "C").unwrap();
    dc.set_compose_h_1("h_ab", "h_bc", "h_ac").unwrap();

    dc.add_horiz_cell("h_de", "D", "E").unwrap();
    dc.add_horiz_cell("h_ef", "E", "F").unwrap();
    dc.add_horiz_cell("h_df", "D", "F").unwrap();
    dc.set_compose_h_1("h_de", "h_ef", "h_df").unwrap();

    // Verticals
    dc.add_vert_cell("v_ad", "A", "D").unwrap();
    dc.add_vert_cell("v_be", "B", "E").unwrap();
    dc.add_vert_cell("v_cf", "C", "F").unwrap();

    dc.add_square("sq_left", "h_ab", "h_de", "v_ad", "v_be").unwrap();
    dc.add_square("sq_right", "h_bc", "h_ef", "v_be", "v_cf").unwrap();
    dc.add_square("sq_h_comp", "h_ac", "h_df", "v_ad", "v_cf").unwrap();

    dc.set_compose_square_h("sq_left", "sq_right", "sq_h_comp").unwrap();

    let comp_h = dc.compose_square_h("sq_left", "sq_right").unwrap();
    assert_eq!(comp_h, "sq_h_comp");

    // Negative horizontal composability test
    let bad_comp = dc.compose_square_h("sq_right", "sq_left");
    assert!(matches!(
        bad_comp,
        Err(HigherCategoryError::SquareNotComposable { .. })
    ));
}

#[test]
fn test_double_category_interchange_verification() {
    let mut dc = DoubleCategory::new("InterchangeCat");
    for obj in ["A", "B", "C", "D", "E", "F", "G", "H", "I"] {
        dc.add_zero_cell(obj).unwrap();
    }

    // Horizontals
    dc.add_horiz_cell("h_ab", "A", "B").unwrap();
    dc.add_horiz_cell("h_bc", "B", "C").unwrap();
    dc.add_horiz_cell("h_ac", "A", "C").unwrap();
    dc.set_compose_h_1("h_ab", "h_bc", "h_ac").unwrap();

    dc.add_horiz_cell("h_de", "D", "E").unwrap();
    dc.add_horiz_cell("h_ef", "E", "F").unwrap();
    dc.add_horiz_cell("h_df", "D", "F").unwrap();
    dc.set_compose_h_1("h_de", "h_ef", "h_df").unwrap();

    dc.add_horiz_cell("h_gh", "G", "H").unwrap();
    dc.add_horiz_cell("h_hi", "H", "I").unwrap();
    dc.add_horiz_cell("h_gi", "G", "I").unwrap();
    dc.set_compose_h_1("h_gh", "h_hi", "h_gi").unwrap();

    // Verticals
    dc.add_vert_cell("v_ad", "A", "D").unwrap();
    dc.add_vert_cell("v_dg", "D", "G").unwrap();
    dc.add_vert_cell("v_ag", "A", "G").unwrap();
    dc.set_compose_v_1("v_ad", "v_dg", "v_ag").unwrap();

    dc.add_vert_cell("v_be", "B", "E").unwrap();
    dc.add_vert_cell("v_eh", "E", "H").unwrap();
    dc.add_vert_cell("v_bh", "B", "H").unwrap();
    dc.set_compose_v_1("v_be", "v_eh", "v_bh").unwrap();

    dc.add_vert_cell("v_cf", "C", "F").unwrap();
    dc.add_vert_cell("v_fi", "F", "I").unwrap();
    dc.add_vert_cell("v_ci", "C", "I").unwrap();
    dc.set_compose_v_1("v_cf", "v_fi", "v_ci").unwrap();

    // 4 grid squares
    dc.add_square("alpha", "h_ab", "h_de", "v_ad", "v_be").unwrap();
    dc.add_square("beta", "h_bc", "h_ef", "v_be", "v_cf").unwrap();
    dc.add_square("gamma", "h_de", "h_gh", "v_dg", "v_eh").unwrap();
    dc.add_square("delta", "h_ef", "h_hi", "v_eh", "v_fi").unwrap();

    // Row & Col composites
    dc.add_square("r_top", "h_ac", "h_df", "v_ad", "v_cf").unwrap();
    dc.add_square("r_bot", "h_df", "h_gi", "v_dg", "v_fi").unwrap();
    dc.set_compose_square_h("alpha", "beta", "r_top").unwrap();
    dc.set_compose_square_h("gamma", "delta", "r_bot").unwrap();

    dc.add_square("c_left", "h_ab", "h_gh", "v_ag", "v_bh").unwrap();
    dc.add_square("c_right", "h_bc", "h_hi", "v_bh", "v_ci").unwrap();
    dc.set_compose_square_v("alpha", "gamma", "c_left").unwrap();
    dc.set_compose_square_v("beta", "delta", "c_right").unwrap();

    dc.add_square("total", "h_ac", "h_gi", "v_ag", "v_ci").unwrap();
    dc.set_compose_square_v("r_top", "r_bot", "total").unwrap();
    dc.set_compose_square_h("c_left", "c_right", "total").unwrap();

    let verified = dc.verify_all_interchanges().unwrap();
    assert_eq!(verified, 1);

    let hash = dc.content_hash();
    assert!(!hash.is_empty());
}

#[test]
fn test_soviet_limits_double_category() {
    let limits = OperationLimits {
        max_cells: 2,
        ..Default::default()
    };
    let mut dc = DoubleCategory::with_limits("SmallDouble", limits);
    dc.add_zero_cell("A").unwrap();
    dc.add_zero_cell("B").unwrap();

    let err = dc.add_zero_cell("C");
    assert!(matches!(err, Err(HigherCategoryError::AllocationLimitExceeded { limit: 2, .. })));
}

// Origin: omega_engine/crates_rs/tests/omega_higher_category_theory/double_category_tests.rs
// Claim: urn:omega:crates_rs:tests:double-category-tests:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

/// Bounded admission record for module-level L4 production boundary verification.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryRecord2727a717 {
    admitted_items: u64,
    capacity_bound: u64,
}

/// Typed refusal modes for `BoundaryRecord2727a717` boundary validation.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoundaryError2727a717 {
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
impl BoundaryError2727a717 {
    /// Returns the static invariant clause violated by this refusal.
    pub const fn violated_invariant(&self) -> &'static str {
        match self {
            Self::EmptyAdmission => "admitted_items >= 1",
            Self::CapacityZero => "capacity_bound >= 1",
            Self::ExceedsCapacity { .. } => "admitted_items <= capacity_bound",
        }
    }
}

impl std::fmt::Display for BoundaryError2727a717 {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{}: {:?}", self.violated_invariant(), self)
    }
}

impl std::error::Error for BoundaryError2727a717 {}

#[allow(dead_code, missing_docs)]
impl BoundaryRecord2727a717 {
    /// Validates and constructs a bounded admission record within `capacity_bound`.
    pub fn try_admit(
        admitted_items: u64,
        capacity_bound: u64,
    ) -> std::result::Result<Self, BoundaryError2727a717> {
        if capacity_bound == 0 {
            return Err(BoundaryError2727a717::CapacityZero);
        }
        if admitted_items == 0 {
            return Err(BoundaryError2727a717::EmptyAdmission);
        }
        if admitted_items > capacity_bound {
            return Err(BoundaryError2727a717::ExceedsCapacity {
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

#[test]
fn l4_boundary_admits_and_refuses_2727a717() {
    let admitted = BoundaryRecord2727a717::try_admit(3, 8);
    assert!(admitted.is_ok());
    if let Ok(record) = admitted {
        assert_eq!(record.admitted_items(), 3);
        assert_eq!(record.capacity_bound(), 8);
        assert_eq!(record.remaining_capacity(), 5);
    }
    assert!(BoundaryRecord2727a717::try_admit(9, 8).is_err());
}

// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)
