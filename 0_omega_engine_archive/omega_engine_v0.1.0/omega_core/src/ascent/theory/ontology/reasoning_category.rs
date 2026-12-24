//! --- yaml
//! title: reasoning_category
//! file_name: reasoning_category.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/ascent/lambdas/l029/reasoning_category.rs
//! lambda: L029
//! tower_address: ascent/lambdas/l029/reasoning_category.rs
//! status: Coal
//! invariance_level: Tier 1
//! logic_system: Category of Reasoning
//! substrate: Rust
//! content_hash: 7059db2bbdc580eccf8576b073efa55bc103095bc8f03e74443f3f26e595c159
//! version: 2
//! ---
//!
//! # Reasoning Category (Cat_reason)
//!
//! Formalizes the architecture into a mathematically crisp category, directly
//! responding to Single Obstruction Theory referee recommendations.
//!
//! - **Objects**: Reasoning states (e.g., intermediate theorem data, contexts)
//! - **Morphisms**: Inference steps (Lambdas transitioning state A -> state B)
//! - **Functors**: Domain translations (e.g., Geometry -> Algebra)
//! - **Natural Transformations**: Abstraction bridges (connecting structurally equivalent inference paths)
//! - **Hallucination**: Defined precisely as a morphism that cannot embed in the Ascent Tower (non-dilatability).

use crate::ascent::lambdas::l161::structcat::MorphismKind;

/// A state of reasoning within the agent.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct ReasoningState {
    pub context_id: String,
    pub domain: String,
    pub entropy_bits: usize,
}

/// An inference step transforming one reasoning state to another.
#[derive(Debug, Clone)]
pub struct InferenceStep {
    pub lambda_id: String,
    pub source: ReasoningState,
    pub target: ReasoningState,
    pub morphism_kind: MorphismKind,
}

/// A Domain Translation (Functor) moving reasoning from one domain to another.
#[derive(Debug, Clone)]
pub struct DomainTranslation {
    pub source_domain: String,
    pub target_domain: String,
    /// Maps objects
    pub object_map_name: String,
    /// Maps arrows
    pub morphism_map_name: String,
}

/// Abstraction Bridge (Natural Transformation) between two functors.
#[derive(Debug, Clone)]
pub struct AbstractionBridge {
    pub source_functor: DomainTranslation,
    pub target_functor: DomainTranslation,
    pub components: Vec<String>, // Family of morphisms for each object
}

#[derive(Debug)]
pub enum EmbeddingResult {
    /// The inference step smoothly validly routes through the tower.
    ValidEmbed,
    /// The inference step cannot embed, formally defining a Hallucination.
    Hallucination(String),
}

/// The Reasoning Category itself.
pub struct ReasoningCategory {
    pub states: Vec<ReasoningState>,
    pub inferences: Vec<InferenceStep>,
}

impl Default for ReasoningCategory {
    fn default() -> Self {
        Self::new()
    }
}

impl ReasoningCategory {
    pub fn new() -> Self {
        Self {
            states: Vec::new(),
            inferences: Vec::new(),
        }
    }

    /// Add an object to the category.
    pub fn add_state(&mut self, state: ReasoningState) {
        self.states.push(state);
    }

    /// Add a morphism to the category.
    pub fn add_inference(&mut self, step: InferenceStep) {
        self.inferences.push(step);
    }

    /// Determines if a proposed inference step is mathematically valid (can embed in the tower).
    /// Hallucinations are categorized as morphisms with no valid tower section.
    pub fn check_embedding(
        &self,
        step: &InferenceStep,
        verified_tower_lambdas: &[String],
    ) -> EmbeddingResult {
        // A simple topological check: does the lambda exist in the validated tower registry?
        if verified_tower_lambdas.contains(&step.lambda_id) {
            EmbeddingResult::ValidEmbed
        } else {
            EmbeddingResult::Hallucination(format!(
                "Morphism {} from {} to {} failed to embed in the Ascent Tower. This is a formal computation hallucination.",
                step.lambda_id, step.source.context_id, step.target.context_id
            ))
        }
    }
}
