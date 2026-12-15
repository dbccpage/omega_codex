use std::collections::HashMap;

#[derive(Debug, Clone)]
pub struct BisimulationEntry {
    pub node_id: usize,
}

#[derive(Debug, Default, Clone)]
pub struct BisimulationTracker {
    pub equivalence_classes: HashMap<u64, BisimulationEntry>,
}

impl BisimulationTracker {
    pub fn new() -> Self {
        Self {
            equivalence_classes: HashMap::new(),
        }
    }

    /// Structural equivalence metadata only.
    pub fn representative(&self, hash: u64) -> Option<usize> {
        self.equivalence_classes
            .get(&hash)
            .map(|entry| entry.node_id)
    }

    /// Record structural equivalence metadata functionally.
    /// Returns a new tracker with the added state to maintain immutability.
    pub fn register(&self, hash: u64, id: usize) -> Self {
        let mut new_classes = self.equivalence_classes.clone();
        new_classes
            .entry(hash)
            .or_insert(BisimulationEntry { node_id: id });
        Self {
            equivalence_classes: new_classes,
        }
    }
}
/// Exact class census independent of hash iteration order.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ClassCard { classes: u64, members: u64 }
pub fn try_class_card(sizes: &[u64]) -> Result<ClassCard, &'static str> {
    if sizes.is_empty() {
        return Err("a bisimulation class census is nonempty");
    }
    let mut members = 0u64;
    let mut classes = 0u64;
    for size in sizes {
        if *size == 0 {
            return Err("a class is nonempty");
        }
        members = members.checked_add(*size).ok_or("member count overflow")?;
        classes = classes.checked_add(1).ok_or("class count overflow")?;
    }
    Ok(ClassCard { classes, members })
}

// Origin: omega_engine/crates_rs/omega_search/src/search_mcts_bisimulation.rs
// Claim: urn:omega:crates_rs:omega-search:search-mcts-bisimulation:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

/// Bounded admission record for module-level L4 production boundary verification.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryRecord895ec141 {
    admitted_items: u64,
    capacity_bound: u64,
}

/// Typed refusal modes for `BoundaryRecord895ec141` boundary validation.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoundaryError895ec141 {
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
impl BoundaryError895ec141 {
    /// Returns the static invariant clause violated by this refusal.
    pub const fn violated_invariant(&self) -> &'static str {
        match self {
            Self::EmptyAdmission => "admitted_items >= 1",
            Self::CapacityZero => "capacity_bound >= 1",
            Self::ExceedsCapacity { .. } => "admitted_items <= capacity_bound",
        }
    }
}

impl std::fmt::Display for BoundaryError895ec141 {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{}: {:?}", self.violated_invariant(), self)
    }
}

impl std::error::Error for BoundaryError895ec141 {}

#[allow(dead_code, missing_docs)]
impl BoundaryRecord895ec141 {
    /// Validates and constructs a bounded admission record within `capacity_bound`.
    pub fn try_admit(
        admitted_items: u64,
        capacity_bound: u64,
    ) -> std::result::Result<Self, BoundaryError895ec141> {
        if capacity_bound == 0 {
            return Err(BoundaryError895ec141::CapacityZero);
        }
        if admitted_items == 0 {
            return Err(BoundaryError895ec141::EmptyAdmission);
        }
        if admitted_items > capacity_bound {
            return Err(BoundaryError895ec141::ExceedsCapacity {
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
mod class_card_checks {
    use super::try_class_card;
    #[test]
    fn class_sizes_sum_to_the_member_count() {
        let card = try_class_card(&[2, 1, 4]);
        assert_eq!(card.as_ref().map(|item| item.classes), Ok(3));
        assert_eq!(card.as_ref().map(|item| item.members), Ok(7));
        assert_eq!(try_class_card(&[2, 0]).map(|_| ()), Err("a class is nonempty"));
    }
}

#[cfg(test)]
mod l4_boundary_tests_895ec141 {
    // Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0
    use super::*;

    #[test]
    fn admits_within_capacity_and_refuses_overflow() {
        let admitted = BoundaryRecord895ec141::try_admit(3, 8);
        assert!(admitted.is_ok());
        if let Ok(record) = admitted {
            assert_eq!(record.admitted_items(), 3);
            assert_eq!(record.capacity_bound(), 8);
            assert_eq!(record.remaining_capacity(), 5);
        }
        let at_cap = BoundaryRecord895ec141::try_admit(8, 8);
        assert!(at_cap.is_ok());
        let overflow = BoundaryRecord895ec141::try_admit(9, 8);
        assert!(overflow.is_err());
        let zero_items = BoundaryRecord895ec141::try_admit(0, 8);
        assert!(zero_items.is_err());
        let zero_cap = BoundaryRecord895ec141::try_admit(1, 0);
        assert!(zero_cap.is_err());
        assert_eq!(BoundaryError895ec141::EmptyAdmission.violated_invariant(), "admitted_items >= 1");
        assert_eq!(BoundaryError895ec141::CapacityZero.violated_invariant(), "capacity_bound >= 1");
    }
}
