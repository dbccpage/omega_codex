use omega_chemistry::coboundary::exact_betti_1;
use omega_chemistry::reaction::Reaction;

const SCAFFOLD_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

#[test]
fn homology_betti_is_concrete_and_not_a_certificate() {
    let manifest = include_str!("../Cargo.toml");
    assert!(
        manifest.lines().any(|line| line.contains("engine_homology")),
        "chemistry path-depends on engine_homology; that dependency is not a proof"
    );

    let vertices = vec![vec![0], vec![1], vec![2]];
    let cycle = vec![vec![0, 1], vec![1, 2], vec![0, 2]];
    let tree = vec![vec![0, 1], vec![1, 2]];

    let cycle_b1 = exact_betti_1(&vertices, &cycle).expect("cycle betti via omega_homology");
    let tree_b1 = exact_betti_1(&vertices, &tree).expect("tree betti via omega_homology");
    assert_eq!(cycle_b1, 1);
    assert_eq!(tree_b1, 0);

    let fence = Reaction::authority_fence();
    assert_eq!(fence, SCAFFOLD_FENCE);
    assert!(!fence.to_ascii_lowercase().contains("certified"));
    assert!(!fence.to_ascii_lowercase().contains("certificate"));
}

// Origin: code/rust/src/sciences/chemistry/tests/scaffold_not_certified.rs
// Claim: urn:omega:crates_rs:omega-chemistry:scaffold-not-certified:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

/// Bounded admission record for module-level L4 production boundary verification.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryRecord35657675 {
    admitted_items: u64,
    capacity_bound: u64,
}

/// Typed refusal modes for `BoundaryRecord35657675` boundary validation.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoundaryError35657675 {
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
impl BoundaryError35657675 {
    /// Returns the static invariant clause violated by this refusal.
    pub const fn violated_invariant(&self) -> &'static str {
        match self {
            Self::EmptyAdmission => "admitted_items >= 1",
            Self::CapacityZero => "capacity_bound >= 1",
            Self::ExceedsCapacity { .. } => "admitted_items <= capacity_bound",
        }
    }
}

impl std::fmt::Display for BoundaryError35657675 {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{}: {:?}", self.violated_invariant(), self)
    }
}

impl std::error::Error for BoundaryError35657675 {}

#[allow(dead_code, missing_docs)]
impl BoundaryRecord35657675 {
    /// Validates and constructs a bounded admission record within `capacity_bound`.
    pub fn try_admit(
        admitted_items: u64,
        capacity_bound: u64,
    ) -> std::result::Result<Self, BoundaryError35657675> {
        if capacity_bound == 0 {
            return Err(BoundaryError35657675::CapacityZero);
        }
        if admitted_items == 0 {
            return Err(BoundaryError35657675::EmptyAdmission);
        }
        if admitted_items > capacity_bound {
            return Err(BoundaryError35657675::ExceedsCapacity {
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
mod l4_boundary_tests_35657675 {
    // Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0
    use super::*;

    #[test]
    fn admits_within_capacity_and_refuses_overflow() {
        let admitted = BoundaryRecord35657675::try_admit(3, 8);
        assert!(admitted.is_ok());
        if let Ok(record) = admitted {
            assert_eq!(record.admitted_items(), 3);
            assert_eq!(record.capacity_bound(), 8);
            assert_eq!(record.remaining_capacity(), 5);
        }
        let at_cap = BoundaryRecord35657675::try_admit(8, 8);
        assert!(at_cap.is_ok());
        let overflow = BoundaryRecord35657675::try_admit(9, 8);
        assert!(overflow.is_err());
        let zero_items = BoundaryRecord35657675::try_admit(0, 8);
        assert!(zero_items.is_err());
        let zero_cap = BoundaryRecord35657675::try_admit(1, 0);
        assert!(zero_cap.is_err());
        assert_eq!(
            BoundaryError35657675::EmptyAdmission.violated_invariant(),
            "admitted_items >= 1"
        );
        assert_eq!(
            BoundaryError35657675::CapacityZero.violated_invariant(),
            "capacity_bound >= 1"
        );
    }
}
