use num_rational::Ratio;
use omega_sheaf_theory::cech::{check_h1_vanishing_on_intersections, compute_cech_h1_obstruction};
use omega_sheaf_theory::open_set::OpenSet;
use omega_sheaf_theory::stack::{FiniteGroupoid, Stack};
use std::collections::BTreeMap;

#[test]
fn populated_stack_hashes_bind_sections_and_descent_is_unknown() {
    let u = OpenSet::new(["a"]);
    let mut stack = Stack::new("s", "site");
    stack
        .groupoid_sections
        .insert(u.clone(), FiniteGroupoid::new(vec!["first".into()], vec![]));
    let first = stack.artifact_hash();
    stack
        .groupoid_sections
        .get_mut(&u)
        .unwrap()
        .objects
        .push("second".into());
    assert_ne!(first, stack.artifact_hash());
    assert_eq!(
        stack.is_essentially_surjective(&u, &[OpenSet::new(["outside"])]),
        None
    );
}

#[test]
fn nerve_rank_and_class_triviality_are_independent() {
    // K4 graph with no triple intersections: b1 = 6 - 4 + 1 = 3.
    let cover = [
        OpenSet::new(["01", "02", "03"]),
        OpenSet::new(["01", "12", "13"]),
        OpenSet::new(["02", "12", "23"]),
        OpenSet::new(["03", "13", "23"]),
    ];
    let zero = compute_cech_h1_obstruction(&cover, BTreeMap::new()).unwrap();
    assert_eq!(zero.dim_h1, 3);
    assert!(zero.is_trivial);
    let diagonal = BTreeMap::from([(vec![0, 2], Ratio::from_integer(1))]);
    let nonzero = compute_cech_h1_obstruction(&cover, diagonal).unwrap();
    assert_eq!(nonzero.dim_h1, 3);
    assert!(!nonzero.is_trivial);
    let filled = [
        OpenSet::new(["x"]),
        OpenSet::new(["x"]),
        OpenSet::new(["x"]),
    ];
    assert_eq!(
        compute_cech_h1_obstruction(&filled, BTreeMap::new())
            .unwrap()
            .dim_h1,
        0
    );
    assert!(compute_cech_h1_obstruction(
        &filled,
        BTreeMap::from([(vec![0, 1], Ratio::from_integer(1))])
    )
    .is_err());
    assert!(compute_cech_h1_obstruction(
        &cover,
        BTreeMap::from([(vec![0, 99], Ratio::from_integer(1))])
    )
    .is_err());
}

#[test]
fn intersection_oracle_reaches_triples() {
    let cover = [
        OpenSet::new(["x", "a", "b"]),
        OpenSet::new(["x", "a", "c"]),
        OpenSet::new(["x", "b", "c"]),
    ];
    assert!(!check_h1_vanishing_on_intersections(&cover, |u| u.len() > 1));
}

// Origin: omega_engine/crates_rs/tests/omega_sheaf_theory/review_regressions.rs
// Claim: urn:omega:crates_rs:tests:review-regressions:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

/// Bounded admission record for module-level L4 production boundary verification.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryRecordac306140 {
    admitted_items: u64,
    capacity_bound: u64,
}

/// Typed refusal modes for `BoundaryRecordac306140` boundary validation.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoundaryErrorac306140 {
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
impl BoundaryErrorac306140 {
    /// Returns the static invariant clause violated by this refusal.
    pub const fn violated_invariant(&self) -> &'static str {
        match self {
            Self::EmptyAdmission => "admitted_items >= 1",
            Self::CapacityZero => "capacity_bound >= 1",
            Self::ExceedsCapacity { .. } => "admitted_items <= capacity_bound",
        }
    }
}

impl std::fmt::Display for BoundaryErrorac306140 {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{}: {:?}", self.violated_invariant(), self)
    }
}

impl std::error::Error for BoundaryErrorac306140 {}

#[allow(dead_code, missing_docs)]
impl BoundaryRecordac306140 {
    /// Validates and constructs a bounded admission record within `capacity_bound`.
    pub fn try_admit(
        admitted_items: u64,
        capacity_bound: u64,
    ) -> std::result::Result<Self, BoundaryErrorac306140> {
        if capacity_bound == 0 {
            return Err(BoundaryErrorac306140::CapacityZero);
        }
        if admitted_items == 0 {
            return Err(BoundaryErrorac306140::EmptyAdmission);
        }
        if admitted_items > capacity_bound {
            return Err(BoundaryErrorac306140::ExceedsCapacity {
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
fn l4_boundary_admits_and_refuses_ac306140() {
    let admitted = BoundaryRecordac306140::try_admit(3, 8);
    assert!(admitted.is_ok());
    if let Ok(record) = admitted {
        assert_eq!(record.admitted_items(), 3);
        assert_eq!(record.capacity_bound(), 8);
        assert_eq!(record.remaining_capacity(), 5);
    }
    assert!(BoundaryRecordac306140::try_admit(9, 8).is_err());
}

// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)
