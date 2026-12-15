//! --- yaml
//! title: prompt_mod
//! file_name: mod.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/prompt/mod.rs
//! status: Goo
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! ---
//! # Prompt Module — Classification-Preserving Morphism Pipeline
//!
//! Note: This module was formerly described as "autopoietic" but the terminology
//! was changed to avoid LLM confusion. The system implements classification-preserving
//! rewrite rules, not true autopoiesis.
//!
//! Everything in this module serves two invariants:
//!
//! 1. **Self-Modification** — The system rewrites its own prompts, selects the
//!    fittest morphisms, and graduates converged solutions to the registry.
//!    The loop closes without human intervention.
//!
//! 2. **Wisdom** — Epistemic value over Shannon bits. The system prefers
//!    silence over confident bullshit. Termination is a valid output.
//!    "I'd rather shut the pipeline down and do the math on the board."
//!
//! ## Module Structure
//!
//! ```text
//! prompt/
//! ├── mod.rs          ← You are here
//! ├── morphism.rs     ← PromptMorphism, SkillMorphism (the typed arrows)
//! ├── sieve.rs        ← EpistemicSieve (the anti-bullshit engine)
//! ├── genealogy.rs    ← PromptGenealogy (generational memory)
//! ├── fitness.rs      ← FitnessVector (multi-dimensional survival metric)
//! ├── forge.rs        ← PromptForge (classification-preserving morphism evolution)
//! ├── curator.rs      ← Curator (harsh acceptance gate)
//! ├── physics.rs      ← PhysicsDomain, SolutionShape (enriched types)
//! └── trace.rs        ← EpistemicTrace, TrapSignature, AntiMorphismConstraint
//! ```
//!
//! ## The Rewrite Loop
//!
//! ```text
//! Problem → PromptForge::select_morphism()
//!         → LLM execution (bounded rounds)
//!         → EpistemicSieve::validate()
//!         → Curator::verdict()
//!         → Genealogy::record()
//!         → FitnessVector::score()
//!         → PromptForge::evolve_morphisms()
//!         → LambdaRegistry::graduate()
//!         → PromptForge::select_morphism() ← LOOP CLOSES
//! ```

pub mod morphism;
pub mod sieve;
pub mod genealogy;
pub mod fitness;
pub mod forge;
pub mod curator;
pub mod physics;
pub mod py_bridge;
pub mod trace;
pub mod sign_resolution;

// Re-exports for convenience
pub use morphism::{PromptMorphism, SkillMorphism, RoundProtocol, Round, RoundPhase};
pub use sieve::{
    EpistemicSieve, EpistemicVerdict, EpistemicConfidence, TrapDetector, TrapAlert,
    CognitiveMeasurement, MeasurementEvent, HilbertBridge,
    DecoherenceDetector, DecoherenceAlert, DecoherenceAlertType,
};
pub use genealogy::{PromptGenealogy, PromptLineage, MorphismOutcome};
pub use fitness::FitnessVector;
pub use forge::{PromptForge, ConvergenceState};
pub use curator::{Curator, CuratorVerdict};
pub use physics::{
    PhysicsDomain, SolutionShape, TestCase, PhysicalInvariant,
    ConservedQuantity, SymmetryGroup, ScaleRegime,
    InvariantPreservationConstraint, ConservationCheck, DomainConstraint,
    PhaseContext, CouplingRegime, LatticeSizeRegime, NodalStructure,
    BaselineNoveltyAnchor,
};
pub use trace::{
    EpistemicTrace, TrapSignature, AntiMorphismConstraint,
    EnsembleDynamics, PhaseLog, RoundTrace, FailurePattern,
    HypothesisSuperposition, Hypothesis, CognitiveDecoherenceEvent,
};
pub mod immune;
pub use immune::{AntiMorphism, EscapeStrategy};

pub mod topos;
pub use topos::{CohomologicalObstruction, AffineResourceCost};

pub mod mcts;
pub use mcts::{MCTSTree, MCTSNode, MCTSForgeState};

pub mod hamiltonian_antibody;
pub use hamiltonian_antibody::{
    HamiltonianAntibodyEngine, HamiltonianAntibody, GeometricFailureMode,
};

pub mod quip;
pub use quip::{
    QuipState, QuipPhase, FragmentBasis, PromptFragment, FragmentCategory,
    PromptRealization, EntropyTracker, AblationResult, FragmentImportance,
    verdict_to_unitary, apply_decoherence,
    apply_verdict_evolution, apply_verdict_penalization,
    fragment_basis_from_morphism,
};

pub use sign_resolution::{
    SignResolutionAttempt, SignResolutionConfig, CriticalPointSummary, ThimbleQuality,
    SignTriggerSummary, attempt_sign_resolution, attempt_sign_resolution_default,
    apply_to_manifold_assessment,
};
pub mod code_presheaf;
