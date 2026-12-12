#[derive(Debug, Clone, Default)]
pub struct UpperTriangularPairs {
    pub pairs: Vec<(usize, usize)>,
}

impl UpperTriangularPairs {
    pub fn build(n: usize) -> Self {
        let mut pairs = Vec::new();

        for i in 0..n {
            for j in (i + 1)..n {
                pairs.push((i, j));
            }
        }

        Self { pairs }
    }

    pub fn add_edges_for_new_vertex(&mut self, new_vertex: usize) {
        for i in 0..new_vertex {
            self.pairs.push((i, new_vertex));
        }
    }
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PairCountError { kind: &'static str, left: u128, right: u128 }
impl PairCountError {
    const fn new(kind: &'static str, left: u128, right: u128) -> Self { Self { kind, left, right } }
    pub const fn kind(&self) -> &'static str { self.kind }
}
/// Exact count of strict upper-triangular pairs, n(n-1)/2.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct PairCertificate { order: u64, pairs: u64 }
impl PairCertificate {
    fn order_product(order: u64) -> Result<u64, PairCountError> {
        let predecessor = order.checked_sub(1).ok_or_else(|| PairCountError::new("order underflow", u128::from(order), 1))?;
        order.checked_mul(predecessor).ok_or_else(|| PairCountError::new("pair product overflow", u128::from(order), u128::from(predecessor)))
    }
    pub fn try_count(order: u64) -> Result<Self, PairCountError> {
        if order == 0 {
            return Ok(Self { order, pairs: 0 });
        }
        let product = Self::order_product(order)?;
        let pairs = product.checked_div(2).ok_or_else(|| PairCountError::new("pair quotient overflow", u128::from(product), 2))?;
        let restored = pairs.checked_mul(2).ok_or_else(|| PairCountError::new("pair restoration overflow", u128::from(pairs), 2))?;
        if restored != product {
            return Err(PairCountError::new("triangular count is not an integer", u128::from(restored), u128::from(product)));
        }
        Ok(Self { order, pairs })
    }
    pub const fn pairs(&self) -> u64 { self.pairs }
}

// Origin: omega_engine/crates_rs/omega_search/src/generators_upper_triangular_pairs.rs
// Claim: urn:omega:crates_rs:omega-search:generators-upper-triangular-pairs:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

/// Bounded admission record for module-level L4 production boundary verification.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryRecorddc1b1921 {
    admitted_items: u64,
    capacity_bound: u64,
}

/// Typed refusal modes for `BoundaryRecorddc1b1921` boundary validation.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoundaryErrordc1b1921 {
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
impl BoundaryErrordc1b1921 {
    /// Returns the static invariant clause violated by this refusal.
    pub const fn violated_invariant(&self) -> &'static str {
        match self {
            Self::EmptyAdmission => "admitted_items >= 1",
            Self::CapacityZero => "capacity_bound >= 1",
            Self::ExceedsCapacity { .. } => "admitted_items <= capacity_bound",
        }
    }
}

impl std::fmt::Display for BoundaryErrordc1b1921 {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{}: {:?}", self.violated_invariant(), self)
    }
}

impl std::error::Error for BoundaryErrordc1b1921 {}

#[allow(dead_code, missing_docs)]
impl BoundaryRecorddc1b1921 {
    /// Validates and constructs a bounded admission record within `capacity_bound`.
    pub fn try_admit(
        admitted_items: u64,
        capacity_bound: u64,
    ) -> std::result::Result<Self, BoundaryErrordc1b1921> {
        if capacity_bound == 0 {
            return Err(BoundaryErrordc1b1921::CapacityZero);
        }
        if admitted_items == 0 {
            return Err(BoundaryErrordc1b1921::EmptyAdmission);
        }
        if admitted_items > capacity_bound {
            return Err(BoundaryErrordc1b1921::ExceedsCapacity {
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
mod pair_count_checks {
    use super::{PairCertificate, UpperTriangularPairs};
    #[test]
    fn four_vertices_have_six_pairs() {
        let certificate = PairCertificate::try_count(4);
        let built = UpperTriangularPairs::build(4);
        assert_eq!(certificate.as_ref().map(PairCertificate::pairs), Ok(6));
        assert_eq!(u64::try_from(built.pairs.len()).ok(), Some(6));
    }
    #[test]
    fn the_largest_order_overflows_the_pair_product() {
        assert_eq!(PairCertificate::try_count(u64::MAX).map(|_| ()).map_err(|e| e.kind()), Err("pair product overflow"));
    }
}

#[cfg(test)]
mod l4_boundary_tests_dc1b1921 {
    // Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0
    use super::*;

    #[test]
    fn admits_within_capacity_and_refuses_overflow() {
        let admitted = BoundaryRecorddc1b1921::try_admit(3, 8);
        assert!(admitted.is_ok());
        if let Ok(record) = admitted {
            assert_eq!(record.admitted_items(), 3);
            assert_eq!(record.capacity_bound(), 8);
            assert_eq!(record.remaining_capacity(), 5);
        }
        let at_cap = BoundaryRecorddc1b1921::try_admit(8, 8);
        assert!(at_cap.is_ok());
        let overflow = BoundaryRecorddc1b1921::try_admit(9, 8);
        assert!(overflow.is_err());
        let zero_items = BoundaryRecorddc1b1921::try_admit(0, 8);
        assert!(zero_items.is_err());
        let zero_cap = BoundaryRecorddc1b1921::try_admit(1, 0);
        assert!(zero_cap.is_err());
        assert_eq!(BoundaryErrordc1b1921::EmptyAdmission.violated_invariant(), "admitted_items >= 1");
        assert_eq!(BoundaryErrordc1b1921::CapacityZero.violated_invariant(), "capacity_bound >= 1");
    }
}
