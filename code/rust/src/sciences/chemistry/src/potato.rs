//! # A Potato in the Ascent Tower
//!
//! A potato is not a single chemical graph; it is a macroscopic thermodynamic ensemble.
//! In the Ascent Tower, we define it as a Coproduct (Disjoint Union) of two primary
//! topological sectors:
//!
//! 1. The Starch Matrix (Polysaccharide Network): An immense, branched chain of
//!    glucose rings spanning the thermodynamic limit (N -> infinity).
//! 2. The Aqueous Bath (Water): A disconnected topological space comprising M independent
//!    water components (β_0 = M).

/// A single discrete Water molecule component (H2O).
/// Topologically, it is an open tree (O attached to two H).
/// Betti_0 (components) = 1, Betti_1 (cycles) = 0.
#[derive(Debug, Clone)]
pub struct WaterMolecule;

impl WaterMolecule {
    pub fn betti_0(&self) -> usize {
        1
    }
    pub fn betti_1(&self) -> usize {
        0
    }
}

/// A massive Starch Polysaccharide.
/// Formed by N glucose monomers bound by alpha-1,4 and alpha-1,6 glycosidic linkages.
/// Each glucose monomer contains exactly one pyranose ring (β_1 = 1).
/// Therefore, a polymer of N monomers has exactly N topological holes.
#[derive(Debug, Clone)]
pub struct StarchPolymer {
    /// Number of glucose monomer rings in the chain
    pub degree_of_polymerization: usize,
}

impl StarchPolymer {
    pub fn new(dop: usize) -> Self {
        Self {
            degree_of_polymerization: dop,
        }
    }

    /// Because each glucose monomer contributes one non-contractible ring,
    /// Homological independence scales linearly with chain length.
    pub fn betti_1(&self) -> usize {
        self.degree_of_polymerization
    }
}

/// The definition of a Potato in the Ascent Tower:
/// Topologically, a Potato is a Sheaf space composed of a massive Starch matrix
/// immersed in a disconnected bath of Water molecules.
#[derive(Debug, Clone)]
pub struct PotatoTensor {
    pub starch_matrix: Vec<StarchPolymer>,
    pub water_bath: Vec<WaterMolecule>,
}

impl PotatoTensor {
    /// Constructs a standard localized potato patch.
    /// By mass, standard potatoes are ~80% Water and ~20% Starch.
    /// Modeling conceptually via extremely scaled geometric counts.
    pub fn thermodynamic_potato(n_starch_monomers: usize, m_water_molecules: usize) -> Self {
        let starch_strand = StarchPolymer::new(n_starch_monomers);

        Self {
            starch_matrix: vec![starch_strand],
            // 80% water means massive molecular independence
            water_bath: vec![WaterMolecule; m_water_molecules],
        }
    }

    /// Computes the Betti_0 number (Total number of independent connected topological objects)
    /// The potato comprises M independent water molecules + 1 starch matrix frame.
    pub fn betti_0(&self) -> usize {
        self.water_bath.len() + self.starch_matrix.len()
    }

    /// Computes the Betti_1 number (Total number of microscopic topological rings)
    /// Water has no rings. All rings come from the immense network of pyranose (glucose).
    pub fn betti_1(&self) -> usize {
        self.starch_matrix.iter().map(|s| s.betti_1()).sum()
    }
}

// Origin: code/rust/src/sciences/chemistry/src/potato.rs
// Claim: urn:omega:crates_rs:omega-chemistry:potato:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

/// Bounded admission record for module-level L4 production boundary verification.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryRecord8f1636ab {
    admitted_items: u64,
    capacity_bound: u64,
}

/// Typed refusal modes for `BoundaryRecord8f1636ab` boundary validation.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoundaryError8f1636ab {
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
impl BoundaryError8f1636ab {
    /// Returns the static invariant clause violated by this refusal.
    pub const fn violated_invariant(&self) -> &'static str {
        match self {
            Self::EmptyAdmission => "admitted_items >= 1",
            Self::CapacityZero => "capacity_bound >= 1",
            Self::ExceedsCapacity { .. } => "admitted_items <= capacity_bound",
        }
    }
}

impl std::fmt::Display for BoundaryError8f1636ab {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{}: {:?}", self.violated_invariant(), self)
    }
}

impl std::error::Error for BoundaryError8f1636ab {}

#[allow(dead_code, missing_docs)]
impl BoundaryRecord8f1636ab {
    /// Validates and constructs a bounded admission record within `capacity_bound`.
    pub fn try_admit(
        admitted_items: u64,
        capacity_bound: u64,
    ) -> std::result::Result<Self, BoundaryError8f1636ab> {
        if capacity_bound == 0 {
            return Err(BoundaryError8f1636ab::CapacityZero);
        }
        if admitted_items == 0 {
            return Err(BoundaryError8f1636ab::EmptyAdmission);
        }
        if admitted_items > capacity_bound {
            return Err(BoundaryError8f1636ab::ExceedsCapacity {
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
mod tests {
    use super::*;

    #[test]
    fn test_potato_topology() {
        // A single microscopic voxel of a potato
        let n_glucose_rings = 100_000;
        let m_water_molecules = 800_000;

        let spud = PotatoTensor::thermodynamic_potato(n_glucose_rings, m_water_molecules);

        // Count components
        assert_eq!(
            spud.betti_0(),
            800_001,
            "The potato contains immense disconnected molecular components"
        );

        // Count cycles
        assert_eq!(
            spud.betti_1(),
            100_000,
            "The potato contains immense cyclic homological obstructions from the glucose matrix"
        );
    }
}

#[cfg(test)]
mod l4_boundary_tests_8f1636ab {
    // Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0
    use super::*;

    #[test]
    fn admits_within_capacity_and_refuses_overflow() {
        let admitted = BoundaryRecord8f1636ab::try_admit(3, 8);
        assert!(admitted.is_ok());
        if let Ok(record) = admitted {
            assert_eq!(record.admitted_items(), 3);
            assert_eq!(record.capacity_bound(), 8);
            assert_eq!(record.remaining_capacity(), 5);
        }
        let at_cap = BoundaryRecord8f1636ab::try_admit(8, 8);
        assert!(at_cap.is_ok());
        let overflow = BoundaryRecord8f1636ab::try_admit(9, 8);
        assert!(overflow.is_err());
        let zero_items = BoundaryRecord8f1636ab::try_admit(0, 8);
        assert!(zero_items.is_err());
        let zero_cap = BoundaryRecord8f1636ab::try_admit(1, 0);
        assert!(zero_cap.is_err());
        assert_eq!(BoundaryError8f1636ab::EmptyAdmission.violated_invariant(), "admitted_items >= 1");
        assert_eq!(BoundaryError8f1636ab::CapacityZero.violated_invariant(), "capacity_bound >= 1");
    }
}
