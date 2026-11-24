//! `omega_machine_learning` — best-effort dual-face domain crate.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None. Not a certified model.

pub mod activation_function;
pub mod actor_critic;
pub mod attention_head;
pub mod backpropagation;
pub mod batch;
pub mod bellman_equation;
pub mod convolutional_layer;
pub mod data_set;
pub mod diffusion_model;
pub mod equivariant_network;
pub mod feature_map;
pub mod functorial_learning;
pub mod gan;
pub mod generative_model;
pub mod gradient_descent;
pub mod graph_neural_network;
pub mod information_geometry;
pub mod kernel_method;
pub mod layer;
pub mod learning_rate;
pub mod loss_function;
pub mod manifold_learning;
pub mod mapper_algorithm;
pub mod mdp_category;
pub mod neural_network;
pub mod optimizer;
pub mod pca;
pub mod persistent_diagram;
pub mod policy;
pub mod q_learning;
pub mod reinforcement_learning;
pub mod reproducing_kernel_hilbert;
pub mod residual_block;
pub mod sheaf_laplacian_learning;
pub mod sheaf_neural_network;
pub mod topological_data_analysis;
pub mod transformer_architecture;
pub mod value_function;
pub mod variational_autoencoder;
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CapacityError { kind: &'static str, left: u128, right: u128 }
impl CapacityError {
    const fn new(kind: &'static str, left: u128, right: u128) -> Self { Self { kind, left, right } }
    pub const fn kind(&self) -> &'static str { self.kind }
    pub const fn left(&self) -> u128 { self.left }
    pub const fn right(&self) -> u128 { self.right }
}

fn dense_layer_params(previous: u64, width: u64) -> Result<u64, CapacityError> {
    if width == 0 {
        return Err(CapacityError::new("a layer width is positive", 0, u128::from(width)));
    }
    let weights = previous
        .checked_mul(width)
        .ok_or_else(|| CapacityError::new("weight count overflow", u128::from(previous), u128::from(width)))?;
    weights
        .checked_add(width)
        .ok_or_else(|| CapacityError::new("bias count overflow", u128::from(weights), u128::from(width)))
}

/// Parameter count of a dense tower: each consecutive pair contributes in*out + out.
pub fn try_dense_parameter_count(widths: &[u64]) -> Result<u64, CapacityError> {
    let mut previous = *widths.first().ok_or_else(|| CapacityError::new("a tower has at least two widths", 0, 0))?;
    if widths.len() < 2 {
        return Err(CapacityError::new("a tower has at least two widths", widths.len() as u128, 2));
    }
    if previous == 0 {
        return Err(CapacityError::new("a layer width is positive", 0, 0));
    }
    let mut total = 0u64;
    for &width in widths.iter().skip(1) {
        let layer = dense_layer_params(previous, width)?;
        total = total.checked_add(layer).ok_or_else(|| CapacityError::new("parameter count overflow", u128::from(total), u128::from(layer)))?;
        previous = width;
    }
    Ok(total)
}

// Origin: code/rust/src/sciences/machine_learning/src/lib.rs
// Claim: urn:omega:crates_rs:omega-machine-learning:lib:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

/// Bounded admission record for module-level L4 production boundary verification.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryRecordaafd67d6 {
    admitted_items: u64,
    capacity_bound: u64,
}

/// Typed refusal modes for `BoundaryRecordaafd67d6` boundary validation.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoundaryErroraafd67d6 {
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
impl BoundaryErroraafd67d6 {
    /// Returns the static invariant clause violated by this refusal.
    pub const fn violated_invariant(&self) -> &'static str {
        match self {
            Self::EmptyAdmission => "admitted_items >= 1",
            Self::CapacityZero => "capacity_bound >= 1",
            Self::ExceedsCapacity { .. } => "admitted_items <= capacity_bound",
        }
    }
}

impl std::fmt::Display for BoundaryErroraafd67d6 {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{}: {:?}", self.violated_invariant(), self)
    }
}

impl std::error::Error for BoundaryErroraafd67d6 {}

#[allow(dead_code, missing_docs)]
impl BoundaryRecordaafd67d6 {
    /// Validates and constructs a bounded admission record within `capacity_bound`.
    pub fn try_admit(
        admitted_items: u64,
        capacity_bound: u64,
    ) -> std::result::Result<Self, BoundaryErroraafd67d6> {
        if capacity_bound == 0 {
            return Err(BoundaryErroraafd67d6::CapacityZero);
        }
        if admitted_items == 0 {
            return Err(BoundaryErroraafd67d6::EmptyAdmission);
        }
        if admitted_items > capacity_bound {
            return Err(BoundaryErroraafd67d6::ExceedsCapacity {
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
mod capacity_checks {
    use super::try_dense_parameter_count;
    #[test]
    fn a_two_by_three_layer_has_nine_parameters() {
        assert_eq!(try_dense_parameter_count(&[2, 3]), Ok(9));
    }
    #[test]
    fn a_single_width_is_refused() {
        assert_eq!(try_dense_parameter_count(&[4]).map_err(|e| e.kind()), Err("a tower has at least two widths"));
    }
}

#[cfg(test)]
mod l4_boundary_tests_aafd67d6 {
    // Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0
    use super::*;

    #[test]
    fn admits_within_capacity_and_refuses_overflow() {
        let admitted = BoundaryRecordaafd67d6::try_admit(3, 8);
        assert!(admitted.is_ok());
        if let Ok(record) = admitted {
            assert_eq!(record.admitted_items(), 3);
            assert_eq!(record.capacity_bound(), 8);
            assert_eq!(record.remaining_capacity(), 5);
        }
        let at_cap = BoundaryRecordaafd67d6::try_admit(8, 8);
        assert!(at_cap.is_ok());
        let overflow = BoundaryRecordaafd67d6::try_admit(9, 8);
        assert!(overflow.is_err());
        let zero_items = BoundaryRecordaafd67d6::try_admit(0, 8);
        assert!(zero_items.is_err());
        let zero_cap = BoundaryRecordaafd67d6::try_admit(1, 0);
        assert!(zero_cap.is_err());
        assert_eq!(BoundaryErroraafd67d6::EmptyAdmission.violated_invariant(), "admitted_items >= 1");
        assert_eq!(BoundaryErroraafd67d6::CapacityZero.violated_invariant(), "capacity_bound >= 1");
    }
}
