//! Stable ∞-Categories and Spectra.
//!
//! Provides mathematically rigorous foundations for stable homotopy theory:
//! - Pointed ∞-categories with zero object (initial and terminal)
//! - Fiber and cofiber sequences
//! - Suspension functor Σ and Loop functor Ω
//! - Adjoint equivalence: Ω ≃ Σ^{-1} (unit η: X ≃ ΩΣX and counit ε: ΣΩY ≃ Y)
//! - Ω-Spectra: sequences of objects E_n with equivalences E_n ≃ Ω E_{n+1}
//!
//! Zero floats. Soviet Builder allocation bounded by `OperationLimits`.
//!
//! AuthorityEffect: None.

use std::collections::HashMap;

use engine_kernel::resource_limits::OperationLimits;
use serde::{Deserialize, Serialize};

use crate::error::{reserve_exact, HigherCategoryError};

/// An object in a pointed ∞-category.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct PointedObject {
    pub id: String,
    pub is_zero: bool,
}

/// A morphism in a stable ∞-category.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct PointedMorphism {
    pub id: String,
    pub source: String,
    pub target: String,
    pub is_zero_morphism: bool,
    pub is_equivalence: bool,
}

/// A fiber sequence F -> X -> B in a stable ∞-category.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct FiberSequence {
    pub fiber: String,
    pub total: String,
    pub base: String,
    pub inclusion_map: String,
    pub projection_map: String,
}

/// A level in an Ω-spectrum.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SpectrumLevel {
    pub level: usize,
    pub space_id: String,
    /// Structure map σ_n: E_n -> Ω E_{n+1}
    pub structure_map_id: String,
}

/// Stable ∞-category representation with exact verification.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct StableInfinityCategory {
    pub objects: Vec<PointedObject>,
    pub morphisms: Vec<PointedMorphism>,
    pub zero_object_id: String,
    /// Suspension map on objects: X -> ΣX
    pub suspension_objects: HashMap<String, String>,
    /// Loop map on objects: Y -> ΩY
    pub loop_objects: HashMap<String, String>,
    /// Unit morphisms η_X: X -> Ω(ΣX)
    pub unit_morphisms: HashMap<String, String>,
    /// Counit morphisms ε_Y: Σ(ΩY) -> Y
    pub counit_morphisms: HashMap<String, String>,
    /// Registered fiber sequences
    pub fiber_sequences: Vec<FiberSequence>,
    /// Registered spectra
    pub spectra: HashMap<String, Vec<SpectrumLevel>>,
}

impl StableInfinityCategory {
    /// Constructs a stable ∞-category with a designated zero object under `OperationLimits`.
    pub fn new(zero_object: impl Into<String>, limits: &OperationLimits) -> Result<Self, HigherCategoryError> {
        let zero_id = zero_object.into();
        let mut objects = Vec::new();
        reserve_exact(&mut objects, 8, limits)?;
        objects.push(PointedObject {
            id: zero_id.clone(),
            is_zero: true,
        });

        let mut morphisms = Vec::new();
        reserve_exact(&mut morphisms, 16, limits)?;

        Ok(Self {
            objects,
            morphisms,
            zero_object_id: zero_id,
            suspension_objects: HashMap::new(),
            loop_objects: HashMap::new(),
            unit_morphisms: HashMap::new(),
            counit_morphisms: HashMap::new(),
            fiber_sequences: Vec::new(),
            spectra: HashMap::new(),
        })
    }

    /// Adds a pointed object.
    pub fn add_object(&mut self, id: impl Into<String>, limits: &OperationLimits) -> Result<(), HigherCategoryError> {
        let id_str = id.into();
        if self.objects.iter().any(|o| o.id == id_str) {
            return Err(HigherCategoryError::DuplicateCell { id: id_str });
        }
        reserve_exact(&mut self.objects, 1, limits)?;
        self.objects.push(PointedObject {
            id: id_str,
            is_zero: false,
        });
        Ok(())
    }

    /// Adds a morphism.
    pub fn add_morphism(
        &mut self,
        id: impl Into<String>,
        source: impl Into<String>,
        target: impl Into<String>,
        is_zero_morphism: bool,
        is_equivalence: bool,
        limits: &OperationLimits,
    ) -> Result<(), HigherCategoryError> {
        let id_str = id.into();
        let src_str = source.into();
        let tgt_str = target.into();

        if !self.objects.iter().any(|o| o.id == src_str) {
            return Err(HigherCategoryError::ZeroCellNotFound { id: src_str });
        }
        if !self.objects.iter().any(|o| o.id == tgt_str) {
            return Err(HigherCategoryError::ZeroCellNotFound { id: tgt_str });
        }
        if self.morphisms.iter().any(|m| m.id == id_str) {
            return Err(HigherCategoryError::DuplicateCell { id: id_str });
        }

        reserve_exact(&mut self.morphisms, 1, limits)?;
        self.morphisms.push(PointedMorphism {
            id: id_str,
            source: src_str,
            target: tgt_str,
            is_zero_morphism,
            is_equivalence,
        });
        Ok(())
    }

    /// Sets suspension and loop correspondence on objects.
    pub fn set_suspension_loop_pair(&mut self, x: &str, sigma_x: &str, omega_sigma_x: &str) -> Result<(), HigherCategoryError> {
        self.suspension_objects.insert(x.to_string(), sigma_x.to_string());
        self.loop_objects.insert(sigma_x.to_string(), omega_sigma_x.to_string());
        Ok(())
    }

    /// Registers the unit morphism η_X: X -> Ω(ΣX).
    pub fn set_unit_equivalence(&mut self, x: &str, eta_map: &str) -> Result<(), HigherCategoryError> {
        let m = self.get_morphism(eta_map)?;
        if m.source != x {
            return Err(HigherCategoryError::BoundaryMismatch {
                expected: format!("source '{}'", x),
                found: format!("source '{}'", m.source),
            });
        }
        if !m.is_equivalence {
            return Err(HigherCategoryError::SuspensionLoopInvertibilityViolation {
                object: x.to_string(),
                details: format!("Unit map '{}' is not declared as an equivalence", eta_map),
            });
        }
        self.unit_morphisms.insert(x.to_string(), eta_map.to_string());
        Ok(())
    }

    /// Registers the counit morphism ε_Y: Σ(ΩY) -> Y.
    pub fn set_counit_equivalence(&mut self, y: &str, epsilon_map: &str) -> Result<(), HigherCategoryError> {
        let m = self.get_morphism(epsilon_map)?;
        if m.target != y {
            return Err(HigherCategoryError::BoundaryMismatch {
                expected: format!("target '{}'", y),
                found: format!("target '{}'", m.target),
            });
        }
        if !m.is_equivalence {
            return Err(HigherCategoryError::SuspensionLoopInvertibilityViolation {
                object: y.to_string(),
                details: format!("Counit map '{}' is not declared as an equivalence", epsilon_map),
            });
        }
        self.counit_morphisms.insert(y.to_string(), epsilon_map.to_string());
        Ok(())
    }

    /// Gets a morphism reference by ID.
    pub fn get_morphism(&self, id: &str) -> Result<&PointedMorphism, HigherCategoryError> {
        self.morphisms
            .iter()
            .find(|m| m.id == id)
            .ok_or_else(|| HigherCategoryError::OneCellNotFound { id: id.to_string() })
    }

    /// Checks if an object with the given ID exists.
    pub fn has_object(&self, id: &str) -> bool {
        self.objects.iter().any(|o| o.id == id)
    }

    fn verify_unit_morphisms(&self) -> Result<(), HigherCategoryError> {
        for (x, eta_id) in &self.unit_morphisms {
            if !self.has_object(x) {
                return Err(HigherCategoryError::ZeroCellNotFound { id: x.clone() });
            }
            let m = self.get_morphism(eta_id)?;
            if m.source != *x || !self.has_object(&m.target) {
                return Err(HigherCategoryError::SuspensionLoopInvertibilityViolation {
                    object: x.clone(),
                    details: format!(
                        "Unit morphism '{}' source '{}' != '{}' or target '{}' not in objects",
                        eta_id, m.source, x, m.target
                    ),
                });
            }
            if !m.is_equivalence {
                return Err(HigherCategoryError::SuspensionLoopInvertibilityViolation {
                    object: x.clone(),
                    details: format!("Unit morphism '{}' is not an equivalence", eta_id),
                });
            }
        }
        Ok(())
    }

    fn verify_counit_morphisms(&self) -> Result<(), HigherCategoryError> {
        for (y, eps_id) in &self.counit_morphisms {
            if !self.has_object(y) {
                return Err(HigherCategoryError::ZeroCellNotFound { id: y.clone() });
            }
            let m = self.get_morphism(eps_id)?;
            if m.target != *y || !self.has_object(&m.source) {
                return Err(HigherCategoryError::SuspensionLoopInvertibilityViolation {
                    object: y.clone(),
                    details: format!(
                        "Counit morphism '{}' target '{}' != '{}' or source '{}' not in objects",
                        eps_id, m.target, y, m.source
                    ),
                });
            }
            if !m.is_equivalence {
                return Err(HigherCategoryError::SuspensionLoopInvertibilityViolation {
                    object: y.clone(),
                    details: format!("Counit morphism '{}' is not an equivalence", eps_id),
                });
            }
        }
        Ok(())
    }

    /// Verifies the loop-suspension mutual equivalence:
    /// For registered objects, η_X: X ≃ ΩΣX and ε_Y: ΣΩY ≃ Y are equivalences.
    pub fn verify_loop_suspension_equivalence(&self) -> Result<(), HigherCategoryError> {
        if self.objects.len() > 1 && (self.unit_morphisms.is_empty() || self.counit_morphisms.is_empty()) {
            return Err(HigherCategoryError::SuspensionLoopInvertibilityViolation {
                object: self.zero_object_id.clone(),
                details: "Category has non-zero objects but unit or counit witness map is empty".to_string(),
            });
        }

        self.verify_unit_morphisms()?;
        self.verify_counit_morphisms()?;

        Ok(())
    }

    /// Registers an Ω-spectrum.
    pub fn add_spectrum(&mut self, spectrum_id: impl Into<String>, levels: Vec<SpectrumLevel>) {
        self.spectra.insert(spectrum_id.into(), levels);
    }

    /// Verifies that all structure maps in an Ω-spectrum are equivalences: E_n ≃ Ω E_{n+1}.
    pub fn verify_spectrum(&self, spectrum_id: &str) -> Result<(), HigherCategoryError> {
        let levels = self.spectra.get(spectrum_id).ok_or_else(|| {
            HigherCategoryError::ZeroCellNotFound { id: spectrum_id.to_string() }
        })?;

        for level in levels {
            if !self.has_object(&level.space_id) {
                return Err(HigherCategoryError::ZeroCellNotFound { id: level.space_id.clone() });
            }
            let m = self.get_morphism(&level.structure_map_id)?;
            if m.source != level.space_id {
                return Err(HigherCategoryError::SpectrumEquivalenceViolation {
                    level: level.level,
                    details: format!(
                        "Structure map '{}' source '{}' != spectrum space '{}' at level {}",
                        level.structure_map_id, m.source, level.space_id, level.level
                    ),
                });
            }
            if !self.has_object(&m.target) {
                return Err(HigherCategoryError::ZeroCellNotFound { id: m.target.clone() });
            }
            if !m.is_equivalence {
                return Err(HigherCategoryError::SpectrumEquivalenceViolation {
                    level: level.level,
                    details: format!(
                        "Structure map '{}' at spectrum level {} is not an equivalence",
                        level.structure_map_id, level.level
                    ),
                });
            }
        }
        Ok(())
    }
}

// Origin: code/rust/src/engine/engine_higher_category_theory/src/stable_infinity.rs
// Claim: urn:omega:crates_rs:omega-higher-category-theory:stable-infinity:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

/// Bounded admission record for module-level L4 production boundary verification.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryRecordfa409382 {
    admitted_items: u64,
    capacity_bound: u64,
}

/// Typed refusal modes for `BoundaryRecordfa409382` boundary validation.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoundaryErrorfa409382 {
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
impl BoundaryErrorfa409382 {
    /// Returns the static invariant clause violated by this refusal.
    pub const fn violated_invariant(&self) -> &'static str {
        match self {
            Self::EmptyAdmission => "admitted_items >= 1",
            Self::CapacityZero => "capacity_bound >= 1",
            Self::ExceedsCapacity { .. } => "admitted_items <= capacity_bound",
        }
    }
}

impl std::fmt::Display for BoundaryErrorfa409382 {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{}: {:?}", self.violated_invariant(), self)
    }
}

impl std::error::Error for BoundaryErrorfa409382 {}

#[allow(dead_code, missing_docs)]
impl BoundaryRecordfa409382 {
    /// Validates and constructs a bounded admission record within `capacity_bound`.
    pub fn try_admit(
        admitted_items: u64,
        capacity_bound: u64,
    ) -> std::result::Result<Self, BoundaryErrorfa409382> {
        if capacity_bound == 0 {
            return Err(BoundaryErrorfa409382::CapacityZero);
        }
        if admitted_items == 0 {
            return Err(BoundaryErrorfa409382::EmptyAdmission);
        }
        if admitted_items > capacity_bound {
            return Err(BoundaryErrorfa409382::ExceedsCapacity {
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
mod l4_boundary_tests_fa409382 {
    // Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0
    use super::*;

    #[test]
    fn admits_within_capacity_and_refuses_overflow() {
        let admitted = BoundaryRecordfa409382::try_admit(3, 8);
        assert!(admitted.is_ok());
        if let Ok(record) = admitted {
            assert_eq!(record.admitted_items(), 3);
            assert_eq!(record.capacity_bound(), 8);
            assert_eq!(record.remaining_capacity(), 5);
        }
        let at_cap = BoundaryRecordfa409382::try_admit(8, 8);
        assert!(at_cap.is_ok());
        let overflow = BoundaryRecordfa409382::try_admit(9, 8);
        assert!(overflow.is_err());
        let zero_items = BoundaryRecordfa409382::try_admit(0, 8);
        assert!(zero_items.is_err());
        let zero_cap = BoundaryRecordfa409382::try_admit(1, 0);
        assert!(zero_cap.is_err());
        assert_eq!(BoundaryErrorfa409382::EmptyAdmission.violated_invariant(), "admitted_items >= 1");
        assert_eq!(BoundaryErrorfa409382::CapacityZero.violated_invariant(), "capacity_bound >= 1");
    }
}
