//! --- yaml
//! title: immune
//! file_name: immune.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/prompt/immune.rs
//! status: Goo
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! ---
//! # Epistemic Immune System
//!
//! "A negative constraint morphism: (Problem, History_of_Failure) → Forbidden_Reasoning_Region"
//!
//! This module implements the system's ability to learn from failure.
//! Instead of just evolving *better* prompts, we evolve *anti-prompts* 
//! that explicitly forbid known attractor basins (traps).

use serde::{Deserialize, Serialize};
use super::sieve::TrapDetector;

/// An "Anti-Morphism" – a crystallized memory of a failure pattern.
///
/// It acts as a negative constraint on future generations.
/// If a lineage repeatedly falls into "The Textbook Loop", an AntiMorphism
/// is born that says: "FORBIDDEN: Standard Textbook Derivations".
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct AntiMorphism {
    /// Unique ID of this antibody
    pub id: String,
    /// The parent morphism that generated this failure (the pathogen)
    pub derived_from: String,
    /// The trap signature that triggered this antibody
    pub trap_signature: Vec<TrapDetector>,
    /// Label for the attractor basin (e.g. "canonical_qft_loop")
    pub attractor_label: String,
    
    // The actual immune payload (Constraints)
    pub forbidden_patterns: Vec<String>,
    pub mandatory_reframes: Vec<String>,
    pub escape_strategy: EscapeStrategy,
    
    /// Strength grows with repeated failures (0.0 - 1.0)
    pub immune_strength: f64,
}

impl AntiMorphism {
    pub fn new(
        id: String,
        derived_from: String,
        traps: Vec<TrapDetector>,
        label: String,
        strategy: EscapeStrategy,
    ) -> Self {
        Self {
            id,
            derived_from,
            trap_signature: traps,
            attractor_label: label,
            forbidden_patterns: Vec::new(),
            mandatory_reframes: Vec::new(),
            escape_strategy: strategy,
            immune_strength: 0.1, // Starts weak
        }
    }

    /// Strengthen the antibody based on confirmation of the trap.
    pub fn boost(&mut self, severity: f64) {
        self.immune_strength = (self.immune_strength + severity).min(1.0);
    }
    
    /// Add a specific forbidden pattern (e.g. "Do not use commutators")
    pub fn forbid(&mut self, pattern: &str) {
        if !self.forbidden_patterns.contains(&pattern.to_string()) {
            self.forbidden_patterns.push(pattern.to_string());
        }
    }
}

/// Strategies to escape conceptual attractor basins.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub enum EscapeStrategy {
    /// Shift the domain definition (e.g. QFT -> Effective Field Theory)
    ReframeDomain,
    /// Force explicit testable invariants (break soft reasoning)
    ConstraintInjection,
    /// Switch mathematical formalism (Symbolic -> Geometric)
    FormalismShift,
    /// Explicitly forbid canonical derivations ("Anti-Textbook Mode")
    AntiTextbookMode,
    /// Force physical scale anchoring (units, orders of magnitude)
    DimensionalGrounding,
    /// Randomized orthogonal basis (break the loop)
    OrthonormalRotation,
}
