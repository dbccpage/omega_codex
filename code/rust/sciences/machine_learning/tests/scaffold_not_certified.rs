use omega_machine_learning::activation_function::ActivationFunction;

const SCAFFOLD_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

#[test]
fn activation_new_returns_inputs_and_denies_a_certificate() {
    let activation = ActivationFunction::new(4, "scaffold-fence");
    assert_eq!(activation.degree, 4);
    assert_eq!(activation.label, "scaffold-fence");
    let fence = ActivationFunction::authority_fence();
    assert_eq!(fence, SCAFFOLD_FENCE);
    assert!(!fence.to_ascii_lowercase().contains("certified"));
    assert!(!fence.to_ascii_lowercase().contains("certificate"));
}
struct ScaffoldCensus {
    degree: u64,
    label_bytes: u64,
    total: u64,
}
fn try_scaffold_census(degree: usize, label: &str) -> Result<ScaffoldCensus, &'static str> {
    if label.is_empty() {
        return Err("the scaffold label is nonempty");
    }
    let degree_u = u64::try_from(degree).map_err(|_| "degree exceeds u64")?;
    let label_bytes = u64::try_from(label.len()).map_err(|_| "label length exceeds u64")?;
    let total = degree_u
        .checked_add(label_bytes)
        .ok_or("scaffold total overflow")?;
    let restored = total
        .checked_sub(label_bytes)
        .ok_or("scaffold total did not restore the degree")?;
    if restored != degree_u {
        return Err("scaffold total did not restore the degree");
    }
    Ok(ScaffoldCensus {
        degree: degree_u,
        label_bytes,
        total,
    })
}
#[test]
fn scaffold_degree_and_label_bytes_are_conserved() {
    let activation = ActivationFunction::new(4, "scaffold-fence");
    let census = try_scaffold_census(activation.degree, &activation.label);
    assert_eq!(census.as_ref().map(|item| item.degree), Ok(4));
    assert_eq!(census.as_ref().map(|item| item.label_bytes), Ok(14));
    assert_eq!(census.as_ref().map(|item| item.total), Ok(18));
    let fence = ActivationFunction::authority_fence();
    assert!(!fence.to_ascii_lowercase().contains("certified"));
    assert!(!fence.to_ascii_lowercase().contains("certificate"));
    assert!(try_scaffold_census(1, "").is_err());
}

// Origin: code/rust/src/sciences/machine_learning/tests/scaffold_not_certified.rs
// Claim: urn:omega:crates_rs:omega-machine-learning:scaffold-not-certified:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

/// Bounded admission record for module-level L4 production boundary verification.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryRecord5304b739 {
    admitted_items: u64,
    capacity_bound: u64,
}

/// Typed refusal modes for `BoundaryRecord5304b739` boundary validation.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoundaryError5304b739 {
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
impl BoundaryError5304b739 {
    /// Returns the static invariant clause violated by this refusal.
    pub const fn violated_invariant(&self) -> &'static str {
        match self {
            Self::EmptyAdmission => "admitted_items >= 1",
            Self::CapacityZero => "capacity_bound >= 1",
            Self::ExceedsCapacity { .. } => "admitted_items <= capacity_bound",
        }
    }
}

impl std::fmt::Display for BoundaryError5304b739 {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{}: {:?}", self.violated_invariant(), self)
    }
}

impl std::error::Error for BoundaryError5304b739 {}

#[allow(dead_code, missing_docs)]
impl BoundaryRecord5304b739 {
    /// Validates and constructs a bounded admission record within `capacity_bound`.
    pub fn try_admit(
        admitted_items: u64,
        capacity_bound: u64,
    ) -> std::result::Result<Self, BoundaryError5304b739> {
        if capacity_bound == 0 {
            return Err(BoundaryError5304b739::CapacityZero);
        }
        if admitted_items == 0 {
            return Err(BoundaryError5304b739::EmptyAdmission);
        }
        if admitted_items > capacity_bound {
            return Err(BoundaryError5304b739::ExceedsCapacity {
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
mod l4_boundary_tests_5304b739 {
    // Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0
    use super::*;

    #[test]
    fn admits_within_capacity_and_refuses_overflow() {
        let admitted = BoundaryRecord5304b739::try_admit(3, 8);
        assert!(admitted.is_ok());
        if let Ok(record) = admitted {
            assert_eq!(record.admitted_items(), 3);
            assert_eq!(record.capacity_bound(), 8);
            assert_eq!(record.remaining_capacity(), 5);
        }
        let at_cap = BoundaryRecord5304b739::try_admit(8, 8);
        assert!(at_cap.is_ok());
        let overflow = BoundaryRecord5304b739::try_admit(9, 8);
        assert!(overflow.is_err());
        let zero_items = BoundaryRecord5304b739::try_admit(0, 8);
        assert!(zero_items.is_err());
        let zero_cap = BoundaryRecord5304b739::try_admit(1, 0);
        assert!(zero_cap.is_err());
        assert_eq!(
            BoundaryError5304b739::EmptyAdmission.violated_invariant(),
            "admitted_items >= 1"
        );
        assert_eq!(
            BoundaryError5304b739::CapacityZero.violated_invariant(),
            "capacity_bound >= 1"
        );
    }
}
