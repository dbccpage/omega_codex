//! --- yaml
//! title: neuroscience_triage
//! status: Coal
//! invariance_level: Tier 6
//! logic_system: Neuroscience Domain Triage Engine
//! substrate: Rust
//! ---
//!
//! # Neuroscience Triage Engine
//!
//! Routes incoming neuroscience-related lambda requests to their appropriate
//! equivalence class within the psychiatric/neurological domain hierarchy.
//!
//! ## Domain Coverage
//!
//! This engine serves as the categorical dispatcher for bounties L311-L400,
//! organized into 9 primary equivalence classes:
//!
//! | Class | Domain | Lambda Range | Key Morphism |
//! |-------|--------|--------------|--------------|
//! | MDD | Major Depressive Disorder | L311-L322 | Global section collapse |
//! | ANX | Anxiety Disorders | L323-L333 | Over-prediction singularity |
//! | ADHD | Executive Dysfunction | L334-L346 | Functorial friction |
//! | PTSD | Trauma Memory | L347-L358 | Un-contractible knot |
//! | SUICIDE | Crisis Prevention | L359-L368 | Autopoietic boundary failure |
//! | PHARM | Psychopharmacology | L369-L375 | Topological scaffolding |
//! | NUTR | Nutritional Psychiatry | L376-L382 | Base space sustenance |
//! | ADDICT | Addiction | L383-L389 | Parasitic topos hijack |
//! | RESCUE | Immediate Triage | L390-L400 | Emergency re-weaving |
//!
//! ## Categorical Architecture
//!
//! The triage engine operates as a functor:
//!
//! ```text
//! F: NeuroscienceRequest -> EquivalenceClass
//! ```
//!
//! where `EquivalenceClass` is a coproduct of the 9 domain categories.
//! Each domain then dispatches to specific lambdas via natural transformations.
//!
//! ## Status
//!
//! **STUB**: This is a placeholder for future neuroscience tier implementation.
//! The engine infrastructure exists but domain lambdas are not yet wired.
//!
//! ## Safety Invariant
//!
//! Any lambda touching suicide prevention (L359-L368) MUST pass through
//! the `SUICIDE` equivalence class with elevated audit constraints.
//! The H2 categorical intervention (L368) requires Pontius Pilate clearance.

#![cfg(feature = "neuroscience")]

use serde::{Deserialize, Serialize};

// ============================================================================
// EQUIVALENCE CLASS TAXONOMY
// ============================================================================

/// The 9 equivalence classes spanning the neuroscience domain (L311-L400).
///
/// Each variant represents a functorially coherent sub-domain where
/// lambdas share structural morphisms and can compose without H1 tears.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum NeuroscienceEquivalenceClass {
    /// Major Depressive Disorder (L311-L322)
    /// Morphism signature: Global section collapse, reward manifold flattening
    MajorDepressiveDisorder,

    /// Anxiety Disorders (L323-L333)
    /// Morphism signature: Unbounded prediction error, amygdala hijack
    AnxietyDisorders,

    /// ADHD / Executive Dysfunction (L334-L346)
    /// Morphism signature: Dopaminergic friction, task-initiation barriers
    ExecutiveDysfunction,

    /// PTSD & Complex PTSD (L347-L358)
    /// Morphism signature: Un-contractible memory knots, trauma loops
    TraumaMemory,

    /// Suicide Prevention (L359-L368)
    /// Morphism signature: Autopoietic boundary failure, despair singularity
    /// SAFETY CRITICAL: Elevated audit requirements
    SuicidePrevention,

    /// Psychopharmacology (L369-L375)
    /// Morphism signature: Chemical scaffolding, tolerance geometry
    Psychopharmacology,

    /// Nutritional Psychiatry (L376-L382)
    /// Morphism signature: Gut-brain axis, base space sustenance
    NutritionalPsychiatry,

    /// Addiction (L383-L389)
    /// Morphism signature: Parasitic topos, reward hijacking
    Addiction,

    /// Immediate Rescue & Triage (L390-L400)
    /// Morphism signature: Emergency re-weaving, 15-minute rescue
    ImmediateRescue,
}

impl NeuroscienceEquivalenceClass {
    /// Returns the lambda ID range covered by this equivalence class.
    pub const fn lambda_range(&self) -> (u32, u32) {
        match self {
            Self::MajorDepressiveDisorder => (311, 322),
            Self::AnxietyDisorders => (323, 333),
            Self::ExecutiveDysfunction => (334, 346),
            Self::TraumaMemory => (347, 358),
            Self::SuicidePrevention => (359, 368),
            Self::Psychopharmacology => (369, 375),
            Self::NutritionalPsychiatry => (376, 382),
            Self::Addiction => (383, 389),
            Self::ImmediateRescue => (390, 400),
        }
    }

    /// Returns true if this class requires elevated safety audits.
    pub const fn is_safety_critical(&self) -> bool {
        matches!(self, Self::SuicidePrevention | Self::ImmediateRescue)
    }

    /// Returns the primary topological morphism signature for this domain.
    pub const fn morphism_signature(&self) -> &'static str {
        match self {
            Self::MajorDepressiveDisorder => "global_section_collapse",
            Self::AnxietyDisorders => "over_prediction_singularity",
            Self::ExecutiveDysfunction => "dopaminergic_friction",
            Self::TraumaMemory => "un_contractible_knot",
            Self::SuicidePrevention => "autopoietic_boundary_failure",
            Self::Psychopharmacology => "topological_scaffolding",
            Self::NutritionalPsychiatry => "base_space_sustenance",
            Self::Addiction => "parasitic_topos_hijack",
            Self::ImmediateRescue => "emergency_reweaving",
        }
    }
}

/// All equivalence classes in canonical order.
pub const ALL_EQUIVALENCE_CLASSES: [NeuroscienceEquivalenceClass; 9] = [
    NeuroscienceEquivalenceClass::MajorDepressiveDisorder,
    NeuroscienceEquivalenceClass::AnxietyDisorders,
    NeuroscienceEquivalenceClass::ExecutiveDysfunction,
    NeuroscienceEquivalenceClass::TraumaMemory,
    NeuroscienceEquivalenceClass::SuicidePrevention,
    NeuroscienceEquivalenceClass::Psychopharmacology,
    NeuroscienceEquivalenceClass::NutritionalPsychiatry,
    NeuroscienceEquivalenceClass::Addiction,
    NeuroscienceEquivalenceClass::ImmediateRescue,
];

// ============================================================================
// TRIAGE REQUEST AND VERDICT
// ============================================================================

/// A request to route a neuroscience-related computation.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct NeuroscienceRequest {
    /// The lambda ID being requested (e.g., 347 for traumatic memory mapping)
    pub lambda_id: u32,
    /// Optional context from the caller
    pub context: Option<String>,
}

/// The triage verdict: where to route and any safety flags.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct TriageVerdict {
    /// The equivalence class this lambda belongs to
    pub equivalence_class: NeuroscienceEquivalenceClass,
    /// Whether elevated safety audits are required
    pub requires_safety_audit: bool,
    /// Optional routing notes
    pub notes: Option<String>,
}

// ============================================================================
// THE ENGINE
// ============================================================================

/// Neuroscience Triage Engine: Routes requests to equivalence classes.
///
/// Operates as a functor from `NeuroscienceRequest` to `TriageVerdict`,
/// dispatching based on lambda ID ranges and applying safety constraints.
pub struct NeuroscienceTriageEngine;

impl NeuroscienceTriageEngine {
    /// Create a new triage engine instance.
    pub fn new() -> Self {
        Self
    }

    /// Route a lambda ID to its equivalence class.
    ///
    /// Returns `None` if the lambda ID is outside the neuroscience domain (L311-L400).
    ///
    /// # Example
    ///
    /// ```ignore
    /// let engine = NeuroscienceTriageEngine::new();
    /// let class = engine.classify_lambda(347);
    /// assert_eq!(class, Some(NeuroscienceEquivalenceClass::TraumaMemory));
    /// ```
    pub fn classify_lambda(&self, lambda_id: u32) -> Option<NeuroscienceEquivalenceClass> {
        ALL_EQUIVALENCE_CLASSES
            .iter()
            .find(|class| {
                let (lo, hi) = class.lambda_range();
                lambda_id >= lo && lambda_id <= hi
            })
            .copied()
    }

    /// Full triage: classify and apply safety constraints.
    ///
    /// This is the primary dispatch method for the engine.
    pub fn triage(&self, request: &NeuroscienceRequest) -> Option<TriageVerdict> {
        let equivalence_class = self.classify_lambda(request.lambda_id)?;
        let requires_safety_audit = equivalence_class.is_safety_critical();

        let notes = requires_safety_audit.then(|| {
            format!(
                "Lambda L{} in {} requires Pontius Pilate clearance",
                request.lambda_id,
                equivalence_class.morphism_signature()
            )
        });

        Some(TriageVerdict {
            equivalence_class,
            requires_safety_audit,
            notes,
        })
    }

    /// Returns all lambdas that would require safety audits.
    pub fn safety_critical_lambdas(&self) -> Vec<u32> {
        ALL_EQUIVALENCE_CLASSES
            .iter()
            .filter(|c| c.is_safety_critical())
            .flat_map(|c| {
                let (lo, hi) = c.lambda_range();
                lo..=hi
            })
            .collect()
    }
}

impl Default for NeuroscienceTriageEngine {
    fn default() -> Self {
        Self::new()
    }
}

// ============================================================================
// TESTS
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_lambda_classification() {
        let engine = NeuroscienceTriageEngine::new();

        // MDD range
        assert_eq!(
            engine.classify_lambda(311),
            Some(NeuroscienceEquivalenceClass::MajorDepressiveDisorder)
        );
        assert_eq!(
            engine.classify_lambda(322),
            Some(NeuroscienceEquivalenceClass::MajorDepressiveDisorder)
        );

        // PTSD range
        assert_eq!(
            engine.classify_lambda(347),
            Some(NeuroscienceEquivalenceClass::TraumaMemory)
        );

        // Suicide prevention (safety critical)
        assert_eq!(
            engine.classify_lambda(365),
            Some(NeuroscienceEquivalenceClass::SuicidePrevention)
        );

        // Outside range
        assert_eq!(engine.classify_lambda(100), None);
        assert_eq!(engine.classify_lambda(500), None);
    }

    #[test]
    fn test_safety_critical_detection() {
        let engine = NeuroscienceTriageEngine::new();

        // Suicide prevention is critical
        let request = NeuroscienceRequest {
            lambda_id: 365,
            context: None,
        };
        let verdict = engine.triage(&request).unwrap();
        assert!(verdict.requires_safety_audit);
        assert!(verdict.notes.is_some());

        // Depression is not critical (standard audit)
        let request = NeuroscienceRequest {
            lambda_id: 315,
            context: None,
        };
        let verdict = engine.triage(&request).unwrap();
        assert!(!verdict.requires_safety_audit);
    }

    #[test]
    fn test_equivalence_class_coverage() {
        // Verify no gaps in lambda ID coverage within the domain
        let engine = NeuroscienceTriageEngine::new();
        for id in 311..=400 {
            assert!(
                engine.classify_lambda(id).is_some(),
                "Lambda L{} should be covered by an equivalence class",
                id
            );
        }
    }

    #[test]
    fn test_morphism_signatures_unique() {
        let signatures: Vec<_> = ALL_EQUIVALENCE_CLASSES
            .iter()
            .map(|c| c.morphism_signature())
            .collect();

        // Check all signatures are unique
        let mut seen = std::collections::HashSet::new();
        for sig in &signatures {
            assert!(seen.insert(*sig), "Duplicate morphism signature: {}", sig);
        }
    }
}
