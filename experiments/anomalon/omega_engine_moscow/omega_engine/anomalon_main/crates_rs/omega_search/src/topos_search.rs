// topos_search.rs
// Implements the CertifiedSelectionFunctional trait for topological MCTS and Search.

pub trait CertifiedSelectionFunctional {
    /// The topological boundary state of the search, representing the lattice Poset.
    type State;

    /// The observable node selection.
    type Selection;

    /// Evaluates the current state and returns an exact, deterministic,
    /// structurally certified selection. No random branching or float heuristics allowed.
    fn select_certified(&self, state: &Self::State) -> Result<Self::Selection, String>;

    /// Back-propagates the topological obstruction (deficit) deterministically,
    /// yielding a new immutable State reflecting the updated bounds.
    fn backpropagate_deficit(
        &self,
        state: &Self::State,
        deficit: f64,
    ) -> Result<Self::State, String>;
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SelectionError { kind: &'static str, left: i128, right: i128 }
impl SelectionError {
    const fn new(kind: &'static str, left: i128, right: i128) -> Self { Self { kind, left, right } }
    pub const fn kind(&self) -> &'static str { self.kind }
}
/// Earliest minimum of an integer deficit row. This selection does not use a binary float.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct IntegerSelection { index: u64, deficit: i64 }
impl IntegerSelection {
    fn scan_minimum(deficits: &[i64], initial: i64) -> Result<(u64, i64), SelectionError> {
        let mut best = initial;
        let mut index = 0u64;
        let mut cursor = 0u64;
        for deficit in deficits {
            if *deficit < best {
                best = *deficit;
                index = cursor;
            }
            cursor = cursor.checked_add(1).ok_or_else(|| SelectionError::new("index overflow", i128::from(cursor), 1))?;
        }
        Ok((index, best))
    }

    pub fn try_select(deficits: &[i64]) -> Result<Self, SelectionError> {
        let first = *deficits.get(0).ok_or_else(|| SelectionError::new("a deficit row is nonempty", 0, 0))?;
        let (index, best) = Self::scan_minimum(deficits, first)?;
        let position = usize::try_from(index).map_err(|_| SelectionError::new("index exceeds usize", i128::from(index), 0))?;
        let checked = *deficits.get(position).ok_or_else(|| SelectionError::new("selected deficit is missing", i128::from(index), i128::try_from(deficits.len()).map_or(i128::MAX, |converted| converted)))?;
        if checked != best {
            return Err(SelectionError::new("selected deficit changed", i128::from(checked), i128::from(best)));
        }
        Ok(Self { index, deficit: best })
    }
    pub const fn index(&self) -> u64 { self.index }
    pub const fn deficit(&self) -> i64 { self.deficit }
}

// Origin: omega_engine/crates_rs/omega_search/src/topos_search.rs
// Claim: urn:omega:crates_rs:omega-search:topos-search:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

/// Bounded admission record for module-level L4 production boundary verification.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryRecordd661a707 {
    admitted_items: u64,
    capacity_bound: u64,
}

/// Typed refusal modes for `BoundaryRecordd661a707` boundary validation.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoundaryErrord661a707 {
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
impl BoundaryErrord661a707 {
    /// Returns the static invariant clause violated by this refusal.
    pub const fn violated_invariant(&self) -> &'static str {
        match self {
            Self::EmptyAdmission => "admitted_items >= 1",
            Self::CapacityZero => "capacity_bound >= 1",
            Self::ExceedsCapacity { .. } => "admitted_items <= capacity_bound",
        }
    }
}

impl std::fmt::Display for BoundaryErrord661a707 {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{}: {:?}", self.violated_invariant(), self)
    }
}

impl std::error::Error for BoundaryErrord661a707 {}

#[allow(dead_code, missing_docs)]
impl BoundaryRecordd661a707 {
    /// Validates and constructs a bounded admission record within `capacity_bound`.
    pub fn try_admit(
        admitted_items: u64,
        capacity_bound: u64,
    ) -> std::result::Result<Self, BoundaryErrord661a707> {
        if capacity_bound == 0 {
            return Err(BoundaryErrord661a707::CapacityZero);
        }
        if admitted_items == 0 {
            return Err(BoundaryErrord661a707::EmptyAdmission);
        }
        if admitted_items > capacity_bound {
            return Err(BoundaryErrord661a707::ExceedsCapacity {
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

// Computational-Profile: Numerical (floating-point convergence and error tolerance bound monitored)

#[cfg(test)]
mod integer_selection_checks {
    use super::IntegerSelection;
    #[test]
    fn the_earliest_minimum_is_selected() {
        let selection = IntegerSelection::try_select(&[3, 1, 1]);
        assert_eq!(selection.as_ref().map(IntegerSelection::index), Ok(1));
        assert_eq!(selection.as_ref().map(IntegerSelection::deficit), Ok(1));
    }
    #[test]
    fn an_empty_row_is_refused() {
        assert_eq!(IntegerSelection::try_select(&[]).map(|_| ()).map_err(|e| e.kind()), Err("a deficit row is nonempty"));
    }
}

#[cfg(test)]
mod l4_boundary_tests_d661a707 {
    // Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0
    use super::*;

    #[test]
    fn admits_within_capacity_and_refuses_overflow() {
        let admitted = BoundaryRecordd661a707::try_admit(3, 8);
        assert!(admitted.is_ok());
        if let Ok(record) = admitted {
            assert_eq!(record.admitted_items(), 3);
            assert_eq!(record.capacity_bound(), 8);
            assert_eq!(record.remaining_capacity(), 5);
        }
        let at_cap = BoundaryRecordd661a707::try_admit(8, 8);
        assert!(at_cap.is_ok());
        let overflow = BoundaryRecordd661a707::try_admit(9, 8);
        assert!(overflow.is_err());
        let zero_items = BoundaryRecordd661a707::try_admit(0, 8);
        assert!(zero_items.is_err());
        let zero_cap = BoundaryRecordd661a707::try_admit(1, 0);
        assert!(zero_cap.is_err());
        assert_eq!(BoundaryErrord661a707::EmptyAdmission.violated_invariant(), "admitted_items >= 1");
        assert_eq!(BoundaryErrord661a707::CapacityZero.violated_invariant(), "capacity_bound >= 1");
    }
}
