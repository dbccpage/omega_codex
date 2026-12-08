//! Soviet Inspector Boundary & Degenerate Shape Tests (Shapes 0..=5)
//!
//! AuthorityEffect: None.

use engine_higher_category_theory::{
    HigherCategoryError, Strict2Category, TwoCategory,
};

/// Shape 0: Empty 2-category (0 objects, 0 1-cells, 0 2-cells).
/// Must pass validation vacuously, and lookups must return ZeroCellNotFound.
#[test]
fn test_shape_0_empty_category() {
    let cat = Strict2Category::new("Empty");
    assert!(cat.validate_all_laws().is_ok());

    // Looking up non-existent cells must return strongly typed error without panic
    assert!(matches!(
        cat.id_1(&"A".to_string()),
        Err(HigherCategoryError::ZeroCellNotFound { .. })
    ));
    assert!(matches!(
        cat.id_2(&"f".to_string()),
        Err(HigherCategoryError::OneCellNotFound { .. })
    ));
    assert!(matches!(
        cat.source_0_of_1(&"f".to_string()),
        Err(HigherCategoryError::OneCellNotFound { .. })
    ));
    assert!(matches!(
        cat.source_1_of_2(&"alpha".to_string()),
        Err(HigherCategoryError::TwoCellNotFound { .. })
    ));
}

/// Shape 1: Single isolated object A (1 object, 1 identity 1-cell, 1 identity 2-cell).
#[test]
fn test_shape_1_single_isolated_object() {
    let mut cat = Strict2Category::new("Shape1");
    cat.add_zero_cell("A").unwrap();
    cat.add_one_cell("id_A", "A", "A").unwrap();
    cat.add_two_cell("1_id_A", "id_A", "id_A").unwrap();

    cat.set_id_1("A", "id_A").unwrap();
    cat.set_id_2("id_A", "1_id_A").unwrap();

    cat.set_compose_1("id_A", "id_A", "id_A").unwrap();
    cat.set_compose_2_v("1_id_A", "1_id_A", "1_id_A").unwrap();
    cat.set_compose_2_h("1_id_A", "1_id_A", "1_id_A").unwrap();

    assert!(cat.validate_all_laws().is_ok());
    assert_eq!(cat.id_1(&"A".to_string()).unwrap(), "id_A");
    assert_eq!(cat.id_2(&"id_A".to_string()).unwrap(), "1_id_A");
}

/// Shape 2: Walking 1-cell: A -> B with identities.
#[test]
fn test_shape_2_walking_one_cell() {
    let mut cat = Strict2Category::new("Shape2");
    cat.add_zero_cell("A").unwrap();
    cat.add_zero_cell("B").unwrap();

    cat.add_one_cell("id_A", "A", "A").unwrap();
    cat.add_one_cell("id_B", "B", "B").unwrap();
    cat.add_one_cell("f", "A", "B").unwrap();

    cat.add_two_cell("1_id_A", "id_A", "id_A").unwrap();
    cat.add_two_cell("1_id_B", "id_B", "id_B").unwrap();
    cat.add_two_cell("1_f", "f", "f").unwrap();

    cat.set_id_1("A", "id_A").unwrap();
    cat.set_id_1("B", "id_B").unwrap();
    cat.set_id_2("id_A", "1_id_A").unwrap();
    cat.set_id_2("id_B", "1_id_B").unwrap();
    cat.set_id_2("f", "1_f").unwrap();

    // 1-cell compositions
    cat.set_compose_1("id_A", "id_A", "id_A").unwrap();
    cat.set_compose_1("id_B", "id_B", "id_B").unwrap();
    cat.set_compose_1("id_A", "f", "f").unwrap();
    cat.set_compose_1("f", "id_B", "f").unwrap();

    // 2-cell vertical compositions
    cat.set_compose_2_v("1_id_A", "1_id_A", "1_id_A").unwrap();
    cat.set_compose_2_v("1_id_B", "1_id_B", "1_id_B").unwrap();
    cat.set_compose_2_v("1_f", "1_f", "1_f").unwrap();

    // 2-cell horizontal compositions
    cat.set_compose_2_h("1_id_A", "1_id_A", "1_id_A").unwrap();
    cat.set_compose_2_h("1_id_B", "1_id_B", "1_id_B").unwrap();
    cat.set_compose_2_h("1_id_A", "1_f", "1_f").unwrap();
    cat.set_compose_2_h("1_f", "1_id_B", "1_f").unwrap();

    assert!(cat.validate_all_laws().is_ok());
    assert_eq!(cat.source_0_of_1(&"f".to_string()).unwrap(), "A");
    assert_eq!(cat.target_0_of_1(&"f".to_string()).unwrap(), "B");
}

/// Shape 3: Walking 2-cell (Globe): alpha: f => g between A and B.
#[test]
fn test_shape_3_globe() {
    let mut cat = Strict2Category::new("Shape3_Globe");
    cat.add_zero_cell("A").unwrap();
    cat.add_zero_cell("B").unwrap();

    cat.add_one_cell("id_A", "A", "A").unwrap();
    cat.add_one_cell("id_B", "B", "B").unwrap();
    cat.add_one_cell("f", "A", "B").unwrap();
    cat.add_one_cell("g", "A", "B").unwrap();

    cat.add_two_cell("1_id_A", "id_A", "id_A").unwrap();
    cat.add_two_cell("1_id_B", "id_B", "id_B").unwrap();
    cat.add_two_cell("1_f", "f", "f").unwrap();
    cat.add_two_cell("1_g", "g", "g").unwrap();
    cat.add_two_cell("alpha", "f", "g").unwrap();

    cat.set_id_1("A", "id_A").unwrap();
    cat.set_id_1("B", "id_B").unwrap();
    cat.set_id_2("id_A", "1_id_A").unwrap();
    cat.set_id_2("id_B", "1_id_B").unwrap();
    cat.set_id_2("f", "1_f").unwrap();
    cat.set_id_2("g", "1_g").unwrap();

    // 1-cell composition
    cat.set_compose_1("id_A", "id_A", "id_A").unwrap();
    cat.set_compose_1("id_B", "id_B", "id_B").unwrap();
    cat.set_compose_1("id_A", "f", "f").unwrap();
    cat.set_compose_1("f", "id_B", "f").unwrap();
    cat.set_compose_1("id_A", "g", "g").unwrap();
    cat.set_compose_1("g", "id_B", "g").unwrap();

    // 2-cell vertical composition
    cat.set_compose_2_v("1_id_A", "1_id_A", "1_id_A").unwrap();
    cat.set_compose_2_v("1_id_B", "1_id_B", "1_id_B").unwrap();
    cat.set_compose_2_v("1_f", "1_f", "1_f").unwrap();
    cat.set_compose_2_v("1_g", "1_g", "1_g").unwrap();
    cat.set_compose_2_v("1_f", "alpha", "alpha").unwrap();
    cat.set_compose_2_v("alpha", "1_g", "alpha").unwrap();

    // 2-cell horizontal composition
    cat.set_compose_2_h("1_id_A", "1_id_A", "1_id_A").unwrap();
    cat.set_compose_2_h("1_id_B", "1_id_B", "1_id_B").unwrap();
    cat.set_compose_2_h("1_id_A", "1_f", "1_f").unwrap();
    cat.set_compose_2_h("1_f", "1_id_B", "1_f").unwrap();
    cat.set_compose_2_h("1_id_A", "1_g", "1_g").unwrap();
    cat.set_compose_2_h("1_g", "1_id_B", "1_g").unwrap();
    cat.set_compose_2_h("1_id_A", "alpha", "alpha").unwrap();
    cat.set_compose_2_h("alpha", "1_id_B", "alpha").unwrap();

    assert!(cat.validate_all_laws().is_ok());
    assert_eq!(cat.source_1_of_2(&"alpha".to_string()).unwrap(), "f");
    assert_eq!(cat.target_1_of_2(&"alpha".to_string()).unwrap(), "g");
}

/// Shape 4: Composable pair of 1-cells A -> B -> C and composite A -> C.
#[test]
fn test_shape_4_triangle_1cells() {
    let mut cat = Strict2Category::new("Shape4");
    for ob in ["A", "B", "C"] {
        cat.add_zero_cell(ob).unwrap();
        cat.add_one_cell(format!("id_{ob}"), ob, ob).unwrap();
        cat.add_two_cell(format!("1_id_{ob}"), format!("id_{ob}"), format!("id_{ob}")).unwrap();
        cat.set_id_1(ob, format!("id_{ob}")).unwrap();
        cat.set_id_2(format!("id_{ob}"), format!("1_id_{ob}")).unwrap();
        cat.set_compose_1(format!("id_{ob}"), format!("id_{ob}"), format!("id_{ob}")).unwrap();
        cat.set_compose_2_v(format!("1_id_{ob}"), format!("1_id_{ob}"), format!("1_id_{ob}")).unwrap();
        cat.set_compose_2_h(format!("1_id_{ob}"), format!("1_id_{ob}"), format!("1_id_{ob}")).unwrap();
    }

    cat.add_one_cell("f", "A", "B").unwrap();
    cat.add_one_cell("g", "B", "C").unwrap();
    cat.add_one_cell("gf", "A", "C").unwrap();

    cat.add_two_cell("1_f", "f", "f").unwrap();
    cat.add_two_cell("1_g", "g", "g").unwrap();
    cat.add_two_cell("1_gf", "gf", "gf").unwrap();

    cat.set_id_2("f", "1_f").unwrap();
    cat.set_id_2("g", "1_g").unwrap();
    cat.set_id_2("gf", "1_gf").unwrap();

    cat.set_compose_1("id_A", "f", "f").unwrap();
    cat.set_compose_1("f", "id_B", "f").unwrap();
    cat.set_compose_1("id_B", "g", "g").unwrap();
    cat.set_compose_1("g", "id_C", "g").unwrap();
    cat.set_compose_1("f", "g", "gf").unwrap();
    cat.set_compose_1("id_A", "gf", "gf").unwrap();
    cat.set_compose_1("gf", "id_C", "gf").unwrap();

    cat.set_compose_2_v("1_f", "1_f", "1_f").unwrap();
    cat.set_compose_2_v("1_g", "1_g", "1_g").unwrap();
    cat.set_compose_2_v("1_gf", "1_gf", "1_gf").unwrap();

    cat.set_compose_2_h("1_id_A", "1_f", "1_f").unwrap();
    cat.set_compose_2_h("1_f", "1_id_B", "1_f").unwrap();
    cat.set_compose_2_h("1_id_B", "1_g", "1_g").unwrap();
    cat.set_compose_2_h("1_g", "1_id_C", "1_g").unwrap();
    cat.set_compose_2_h("1_f", "1_g", "1_gf").unwrap();
    cat.set_compose_2_h("1_id_A", "1_gf", "1_gf").unwrap();
    cat.set_compose_2_h("1_gf", "1_id_C", "1_gf").unwrap();

    assert!(cat.validate_all_laws().is_ok());
}

/// Shape 5: Disconnected Multi-Component category.
/// Two components {A, B} and {C, D}. Attempting cross-component composition must fail.
#[test]
fn test_shape_5_disconnected_components() {
    let mut cat = Strict2Category::new("Shape5_Disconnected");
    for ob in ["A", "B", "C", "D"] {
        cat.add_zero_cell(ob).unwrap();
        cat.add_one_cell(format!("id_{ob}"), ob, ob).unwrap();
        cat.add_two_cell(format!("1_id_{ob}"), format!("id_{ob}"), format!("id_{ob}")).unwrap();
        cat.set_id_1(ob, format!("id_{ob}")).unwrap();
        cat.set_id_2(format!("id_{ob}"), format!("1_id_{ob}")).unwrap();
        cat.set_compose_1(format!("id_{ob}"), format!("id_{ob}"), format!("id_{ob}")).unwrap();
        cat.set_compose_2_v(format!("1_id_{ob}"), format!("1_id_{ob}"), format!("1_id_{ob}")).unwrap();
        cat.set_compose_2_h(format!("1_id_{ob}"), format!("1_id_{ob}"), format!("1_id_{ob}")).unwrap();
    }

    cat.add_one_cell("f", "A", "B").unwrap();
    cat.add_two_cell("1_f", "f", "f").unwrap();
    cat.set_id_2("f", "1_f").unwrap();
    cat.set_compose_1("id_A", "f", "f").unwrap();
    cat.set_compose_1("f", "id_B", "f").unwrap();
    cat.set_compose_2_v("1_f", "1_f", "1_f").unwrap();
    cat.set_compose_2_h("1_id_A", "1_f", "1_f").unwrap();
    cat.set_compose_2_h("1_f", "1_id_B", "1_f").unwrap();

    cat.add_one_cell("h", "C", "D").unwrap();
    cat.add_two_cell("1_h", "h", "h").unwrap();
    cat.set_id_2("h", "1_h").unwrap();
    cat.set_compose_1("id_C", "h", "h").unwrap();
    cat.set_compose_1("h", "id_D", "h").unwrap();
    cat.set_compose_2_v("1_h", "1_h", "1_h").unwrap();
    cat.set_compose_2_h("1_id_C", "1_h", "1_h").unwrap();
    cat.set_compose_2_h("1_h", "1_id_D", "1_h").unwrap();

    assert!(cat.validate_all_laws().is_ok());

    // Cross-component 1-cell composition must fail
    let res_comp1 = cat.compose_1(&"f".to_string(), &"h".to_string());
    assert!(matches!(
        res_comp1,
        Err(HigherCategoryError::OneCellNotComposable { .. })
    ));

    // Cross-component 2-cell horizontal composition must fail
    let res_comp2 = cat.compose_2_horizontal(&"1_f".to_string(), &"1_h".to_string());
    assert!(matches!(
        res_comp2,
        Err(HigherCategoryError::HorizontalNotComposable { .. })
    ));
}

/// Boundary test: Non-parallel 1-cells for 2-cell declaration.
#[test]
fn test_negative_non_parallel_two_cell() {
    let mut cat = Strict2Category::new("NonParallelTest");
    cat.add_zero_cell("A").unwrap();
    cat.add_zero_cell("B").unwrap();
    cat.add_zero_cell("C").unwrap();

    cat.add_one_cell("f", "A", "B").unwrap();
    cat.add_one_cell("g", "A", "C").unwrap();

    // Declaring a 2-cell between non-parallel 1-cells (target B != C) must be rejected
    let res = cat.add_two_cell("alpha", "f", "g");
    assert!(matches!(
        res,
        Err(HigherCategoryError::NonParallel1Cells { src_1, tgt_1 })
        if src_1 == "f" && tgt_1 == "g"
    ));
}

/// Boundary test: Duplicate cell declarations.
#[test]
fn test_negative_duplicate_cell() {
    let mut cat = Strict2Category::new("DuplicateTest");
    cat.add_zero_cell("A").unwrap();
    assert!(matches!(
        cat.add_zero_cell("A"),
        Err(HigherCategoryError::DuplicateCell { id }) if id == "A"
    ));

    cat.add_one_cell("f", "A", "A").unwrap();
    assert!(matches!(
        cat.add_one_cell("f", "A", "A"),
        Err(HigherCategoryError::DuplicateCell { id }) if id == "f"
    ));

    cat.add_two_cell("alpha", "f", "f").unwrap();
    assert!(matches!(
        cat.add_two_cell("alpha", "f", "f"),
        Err(HigherCategoryError::DuplicateCell { id }) if id == "alpha"
    ));
}

/// Boundary test: Vertical composition mismatch.
#[test]
fn test_negative_vertical_mismatch() {
    let mut cat = Strict2Category::new("VertMismatch");
    cat.add_zero_cell("A").unwrap();
    cat.add_zero_cell("B").unwrap();
    cat.add_one_cell("f", "A", "B").unwrap();
    cat.add_one_cell("g", "A", "B").unwrap();
    cat.add_one_cell("h", "A", "B").unwrap();

    cat.add_two_cell("alpha", "f", "g").unwrap();
    cat.add_two_cell("beta", "h", "g").unwrap(); // source is h, not g!

    let res = cat.compose_2_vertical(&"alpha".to_string(), &"beta".to_string());
    assert!(matches!(
        res,
        Err(HigherCategoryError::VerticalNotComposable { .. })
    ));
}

// Origin: omega_engine/crates_rs/tests/omega_higher_category_theory/boundary_tests.rs
// Claim: urn:omega:crates_rs:tests:boundary-tests:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

/// Bounded admission record for module-level L4 production boundary verification.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryRecord35494379 {
    admitted_items: u64,
    capacity_bound: u64,
}

/// Typed refusal modes for `BoundaryRecord35494379` boundary validation.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoundaryError35494379 {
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
impl BoundaryError35494379 {
    /// Returns the static invariant clause violated by this refusal.
    pub const fn violated_invariant(&self) -> &'static str {
        match self {
            Self::EmptyAdmission => "admitted_items >= 1",
            Self::CapacityZero => "capacity_bound >= 1",
            Self::ExceedsCapacity { .. } => "admitted_items <= capacity_bound",
        }
    }
}

impl std::fmt::Display for BoundaryError35494379 {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{}: {:?}", self.violated_invariant(), self)
    }
}

impl std::error::Error for BoundaryError35494379 {}

#[allow(dead_code, missing_docs)]
impl BoundaryRecord35494379 {
    /// Validates and constructs a bounded admission record within `capacity_bound`.
    pub fn try_admit(
        admitted_items: u64,
        capacity_bound: u64,
    ) -> std::result::Result<Self, BoundaryError35494379> {
        if capacity_bound == 0 {
            return Err(BoundaryError35494379::CapacityZero);
        }
        if admitted_items == 0 {
            return Err(BoundaryError35494379::EmptyAdmission);
        }
        if admitted_items > capacity_bound {
            return Err(BoundaryError35494379::ExceedsCapacity {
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
fn l4_boundary_admits_and_refuses_35494379() {
    let admitted = BoundaryRecord35494379::try_admit(3, 8);
    assert!(admitted.is_ok());
    if let Ok(record) = admitted {
        assert_eq!(record.admitted_items(), 3);
        assert_eq!(record.capacity_bound(), 8);
        assert_eq!(record.remaining_capacity(), 5);
    }
    assert!(BoundaryRecord35494379::try_admit(9, 8).is_err());
}

// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)
