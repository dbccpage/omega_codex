// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l161__prompt_morphism.rs bytes=30568 sha256=04c700de1421e8ac48a9c9b883ade33884e9c02e355cc1cf924b5fa3c1931265
//! --- yaml
//! title: morphism
//! file_name: prompt_morphism.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/ascent/lambdas/l161/prompt_morphism.rs
//! lambda: L161
//! tower_address: ascent.lambdas.l161.prompt_morphism
//! status: Goo
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Omega)
//! substrate: Rust
//! content_hash: 0f392e3439be4145de727e3da24b7e295b393d44564035ee9cfdc5a629c01ada
//! version: 2
//! ---
//! # Prompt Morphism — The Typed Arrow from Problem to Solution
//!
//! A prompt is NOT a string. It is a morphism:
//!
//! ```text
//!   f : Problem(domain, shape) -> LLMInstruction(constraints, protocol)
//! ```
//!
//! The Rust type system enforces:
//! - Domain tagging (QFT, GR, QG, etc.)
//! - Solution shape expectations (symbolic, numeric, hybrid, proof)
//! - Round protocol bounds (5 max, mandatory adversarial by round 2)
//! - Trap detector configuration (which bullshit patterns to watch for)
//! - Genealogical lineage (who generated this, what's its ancestry)
//!
//! These fields are NOT optional metadata. They are structural constraints
//! that the EpistemicSieve enforces. If a prompt morphism doesn't carry
//! proper domain tagging, it cannot enter the pipeline.

use serde::{Deserialize, Serialize};

use crate::ascent::lambdas::l161::structcat::{MorphismKind, MorphismMeta};

use crate::omega_engine::omega_engine_fitness::FitnessVector;
use crate::omega_engine::omega_engine_physics::{PhysicsDomain, SolutionShape};
use crate::omega_engine::omega_engine_sieve::TrapDetector;

// ---------------------------------------------------------------------------
// 1. Epistemic Priority — the value ordering that governs everything
// ---------------------------------------------------------------------------

/// The Epistemic Priority Order (from prompt_evolution_document_v000):
///
/// This is NOT a suggestion. It's the objective function.
/// Every decision in the pipeline respects this ordering.
///
/// Truth > Testability > Invariant Consistency > Clarity > Fluency
///
/// Fluency is LAST. We do NOT optimize for how nice the output reads.
/// We optimize for whether it adds genuine knowledge.
#[derive(Debug, Clone, Copy, Serialize, Deserialize, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum EpistemicPriority {
    /// Lowest — we never optimize for this
    Fluency = 1,
    /// Clear communication of reasoning
    Clarity = 2,
    /// Consistency with known physical invariants
    InvariantConsistency = 3,
    /// Can this be tested? If not, it's not knowledge — it's narrative
    Testability = 4,
    /// Highest — alignment with physical/mathematical truth
    Truth = 5,
}

// ---------------------------------------------------------------------------
// 2. Round Protocol — bounded epistemic search
// ---------------------------------------------------------------------------

/// The Bounded Rounds Protocol from the Epistemic Sieve.
///
/// 5 rounds maximum. Each has a distinct cognitive function.
/// After round 2, mandatory adversarial pressure.
/// After round 4, either deliver or terminate.
///
/// From the design document:
/// "Round 1–2: explore. Round 3: stress test.
///  Round 4–5: summarize, cite, test, terminate."
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct RoundProtocol {
    pub max_rounds: u8,
    pub rounds: Vec<Round>,
}

impl Default for RoundProtocol {
    fn default() -> Self {
        Self {
            max_rounds: 5,
            rounds: vec![
                Round {
                    number: 1,
                    phase: RoundPhase::ManifoldIdentification,
                    forbidden: vec![
                        "Skip symmetry classification".into(),
                        "Assume canonical framework without explicit justification".into(),
                    ],
                    mandatory_outputs: vec![
                        "Framework identification".into(),
                        "Symmetry group classification".into(),
                        "Explicit statement of implicit assumptions".into(),
                    ],
                },
                Round {
                    number: 2,
                    phase: RoundPhase::StructuredExpansion,
                    forbidden: vec![
                        "Accept first derivation without adversarial check".into(),
                        "Proceed without testing limiting cases".into(),
                    ],
                    mandatory_outputs: vec![
                        "Red team critique of round 1 output".into(),
                        "Alternative formulation attempt".into(),
                        "Dimensional analysis check".into(),
                    ],
                },
                Round {
                    number: 3,
                    phase: RoundPhase::AdversarialStressTest,
                    forbidden: vec![
                        "Ignore structural criticisms".into(),
                        "Strengthen conclusion without new evidence".into(),
                    ],
                    mandatory_outputs: vec![
                        "Self-critique of reasoning chain".into(),
                        "Identification of conceptual attractor loops".into(),
                        "Explicit dead-end classification".into(),
                    ],
                },
                Round {
                    number: 4,
                    phase: RoundPhase::ConvergenceOrTermination,
                    forbidden: vec![
                        "Continue without testable output".into(),
                        "Aesthetic refinement without structural gain".into(),
                    ],
                    mandatory_outputs: vec![
                        "Summary of results OR explicit termination reason".into(),
                        "Four reference papers (or justification for fewer)".into(),
                        "Proposed test cases (if results exist)".into(),
                    ],
                },
                Round {
                    number: 5,
                    phase: RoundPhase::FinalEpistemicSieve,
                    forbidden: vec![
                        "New exploration".into(),
                        "Changing framework".into(),
                        "Breakthrough tone".into(),
                    ],
                    mandatory_outputs: vec![
                        "Final epistemic verdict: publishable or terminate".into(),
                        "Honest uncertainty assessment".into(),
                        "Known limitations and open questions".into(),
                    ],
                },
            ],
        }
    }
}

/// A single round in the protocol.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Round {
    pub number: u8,
    pub phase: RoundPhase,
    /// Explicit anti-patterns that are NOT ALLOWED in this round.
    pub forbidden: Vec<String>,
    /// Deliverables that MUST be present in the output.
    pub mandatory_outputs: Vec<String>,
}

/// The cognitive function of each round.
#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq)]
pub enum RoundPhase {
    /// Round 1: Classify the problem's manifold. Detect textbook bias.
    ManifoldIdentification,
    /// Round 2: Expand reasoning + mandatory early adversarial pressure.
    StructuredExpansion,
    /// Round 3: Full red team. Attack every assumption.
    AdversarialStressTest,
    /// Round 4: Either converge to deliverables or explicitly terminate.
    ConvergenceOrTermination,
    /// Round 5: Final sieve. Publishable or reject. No middle ground.
    FinalEpistemicSieve,
}

// ---------------------------------------------------------------------------
// 3. PromptMorphism — the core typed arrow
// ---------------------------------------------------------------------------

/// A prompt morphism: the typed arrow from problem -> LLM instruction.
///
/// This is the fundamental unit of the rewrite pipeline.
/// It carries ALL the metadata needed for:
/// - Execution (geometry, canonical form, round protocol)
/// - Validation (trap detectors, SBE config)
/// - Evolution (genealogy, fitness, convergence)
/// - Memory (lineage, outcomes, survival statistics)
///
/// A morphism is NOT immutable — it evolves across generations.
/// But each generation is a snapshot with a fixed id.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct PromptMorphism {
    /// Categorical metadata: source, target, kind, id
    pub meta: MorphismMeta,

    /// The prompt text as classified by the perception layer
    pub intent_classification: IntentClassification,

    // -- Genealogy --
    /// Which generation of the evolutionary process
    pub generation: u32,
    /// Parent morphism id (None for seed morphisms)
    pub parent_id: Option<String>,
    /// Full ancestry chain (most recent first)
    pub lineage: Vec<String>,

    // -- Epistemic constraints --
    /// The physical domain this morphism operates on
    pub domain: PhysicsDomain,
    /// Expected solution shape
    pub solution_shape: SolutionShape,
    /// Round protocol (default: 5-round bounded)
    pub round_protocol: RoundProtocol,
    /// Active trap detectors for this morphism
    pub trap_detectors: Vec<TrapDetector>,
    /// Epistemic priority ordering (default: Truth > Testability > ...)
    pub priority_order: Vec<EpistemicPriority>,

    // -- Performance history --
    /// Fitness vector (updated after each use)
    pub fitness: Option<FitnessVector>,
    /// SBE scores across all uses
    pub sbe_history: Vec<f64>,
    /// Times the master approved output from this morphism
    pub survival_count: u32,
    /// Times the master rejected output from this morphism
    pub rejection_count: u32,
    /// Times the sieve triggered trap alerts on this morphism
    pub trap_alert_count: u32,
    /// Active antibodies protecting this morphism from known traps
    /// SAFE default: empty vec — no antibodies is valid for fresh morphisms.
    #[serde(default)]
    pub active_antibodies: Vec<crate::omega_engine::AntiMorphismConstraint>,

    // -- Content (KILL-002 fix) --
    /// The actual prompt text this morphism generates.
    /// Without this, "rewrite evolution" was evolving metadata
    /// around a void — the thing being evolved wasn't in the struct.
    /// SAFE default: None — seed morphisms start without content.
    #[serde(default)]
    pub canonical_content: Option<String>,

    // -- FSP Integration (Phase 1) --
    /// Z2 Parity tracking for Fermionic morphisms.
    /// Tracks if this prompt transformation is parity-even or parity-odd,
    /// feeding the SignAccumulator during execution.
    /// SAFE default: Even — valid for non-fermionic morphisms.
    #[serde(default = "default_parity_even")]
    pub parity: crate::ascent::lambdas::l097::linear::Parity,

    // -- Quantum Prompt Integration (Phase 11) --
    /// The uncollapsed cognitive state of this morphism.
    /// Holds the full density matrix representing hypothesis superposition.
    /// When `None`, the morphism operates in classical mode (legacy behavior).
    /// When `Some`, the sieve and forge can reason about the quantum state
    /// WITHOUT collapsing it to scalars until a `CognitiveMeasurement` occurs.
    /// CAUTION default: None means no quantum state tracked — classical fallback.
    #[serde(default)]
    pub cognitive_state: Option<crate::omega_engine::omega_engine_quantum::CognitiveState>,

    // -- QUIP Integration (Phase 12) --
    /// The QUIP density matrix state over prompt fragment space.
    /// When `Some`, the forge uses verdict-driven unitary evolution on the
    /// fragment basis. When `None`, classical prompt evolution (legacy).
    #[serde(default)]
    pub quip_state: Option<crate::omega_engine::omega_engine_quip::QuipState>,
}

fn default_parity_even() -> crate::ascent::lambdas::l097::linear::Parity {
    crate::ascent::lambdas::l097::linear::Parity::Even
}

/// Intent classification from prompt geometry perception.
/// This is the first-pass structural analysis before morphism construction.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct IntentClassification {
    /// Morphism type (Compute, Generate, Transform, Verify, etc.)
    pub morphism_type: String,
    /// Entropy of the input (0.0 = crystal clear, 1.0 = noise)
    pub entropy: f64,
    /// Coherence score from SBE
    pub coherence: f64,
    /// Whether inference is required (vs. direct computation)
    pub requires_inference: bool,
    /// Detected threat level (Crystal, Low, Noise, Hostile)
    pub threat_level: String,
}

impl PromptMorphism {
    /// Create a new seed morphism (generation 0, no parent).
    pub fn seed(
        id: &str,
        name: &str,
        domain: PhysicsDomain,
        solution_shape: SolutionShape,
    ) -> Self {
        Self {
            meta: MorphismMeta::new(
                id,
                name,
                &domain.source_object(),
                &solution_shape.target_object(),
                MorphismKind::Prompt,
                vec![],
            ),
            intent_classification: IntentClassification {
                morphism_type: "Compute".into(),
                entropy: 0.0,
                coherence: 1.0,
                requires_inference: true,
                threat_level: "Crystal".into(),
            },
            generation: 0,
            parent_id: None,
            lineage: Vec::new(),
            domain,
            solution_shape,
            round_protocol: RoundProtocol::default(),
            trap_detectors: TrapDetector::all(),
            priority_order: vec![
                EpistemicPriority::Truth,
                EpistemicPriority::Testability,
                EpistemicPriority::InvariantConsistency,
                EpistemicPriority::Clarity,
                EpistemicPriority::Fluency,
            ],
            fitness: None,
            sbe_history: Vec::new(),
            survival_count: 0,
            rejection_count: 0,
            trap_alert_count: 0,
            active_antibodies: Vec::new(),
            canonical_content: None,
            parity: crate::ascent::lambdas::l097::linear::Parity::Even,
            cognitive_state: None,
            quip_state: None,
        }
    }

    /// Create a child morphism (next generation, inheriting lineage).
    pub fn evolve(
        &self,
        new_id: &str,
        new_name: &str,
        new_constraints: Vec<crate::omega_engine::AntiMorphismConstraint>,
    ) -> Self {
        let mut lineage = vec![self.meta.id.clone()];
        lineage.extend(self.lineage.iter().cloned());

        let mut active_antibodies = self.active_antibodies.clone();
        // S6: Antibody sunset — remove antibodies not triggered in the last 10 generations.
        // This prevents autoimmune death from over-regulation in deep lineages.
        // Uses lineage_span as a proxy for when the antibody was created relative to
        // the current generation. Antibodies older than 10 generations are expired.
        let next_generation = self.generation + 1;
        active_antibodies
            .retain(|ab| ab.target_signature.lineage_span as u32 + 10 > next_generation);
        active_antibodies.extend(new_constraints);

        Self {
            meta: MorphismMeta::new(
                new_id,
                new_name,
                &self.meta.source,
                &self.meta.target,
                MorphismKind::Prompt,
                vec![],
            ),
            intent_classification: self.intent_classification.clone(),
            generation: self.generation + 1,
            parent_id: Some(self.meta.id.clone()),
            lineage,
            domain: self.domain.clone(),
            solution_shape: self.solution_shape.clone(),
            round_protocol: self.round_protocol.clone(),
            trap_detectors: self.trap_detectors.clone(),
            priority_order: self.priority_order.clone(),
            // Fresh performance slate
            fitness: None,
            sbe_history: Vec::new(),
            survival_count: 0,
            rejection_count: 0,
            trap_alert_count: 0,
            active_antibodies,
            // Inherit parent's canonical content — LLM rewrites it in K15 Fusion
            canonical_content: self.canonical_content.clone(),
            // Parity is generally conserved through evolution unless explicitly mutated
            parity: self.parity,
            // Cognitive state is NOT inherited — child starts with fresh quantum state.
            // The parent's density matrix captured its specific hypothesis superposition;
            // the child will develop its own through execution.
            cognitive_state: None,
            // QUIP state IS inherited with small perturbation — the child starts
            // near the parent's fragment distribution, not from scratch.
            quip_state: self.quip_state.as_ref().map(|qs| {
                let mut child_qs = qs.clone();
                // Small decoherence perturbation so the child explores nearby
                crate::omega_engine::omega_engine_quip::apply_decoherence(&mut child_qs, 0.05);
                child_qs
            }),
        }
    }

    /// Survival rate: approval / (approval + rejection).
    /// Returns None if no verdict has been recorded yet.
    pub fn survival_rate(&self) -> Option<f64> {
        let total = self.survival_count + self.rejection_count;
        if total == 0 {
            None
        } else {
            Some(self.survival_count as f64 / total as f64)
        }
    }

    /// Average SBE score across all uses.
    pub fn mean_sbe_score(&self) -> Option<f64> {
        if self.sbe_history.is_empty() {
            None
        } else {
            let sum: f64 = self.sbe_history.iter().sum();
            Some(sum / self.sbe_history.len() as f64)
        }
    }
}

// ---------------------------------------------------------------------------
// 4. SkillMorphism — atomic capability arrow
// ---------------------------------------------------------------------------

/// A skill morphism: Input -> Output (atomic capability).
///
/// Skills are the leaves of the morphism tree. They don't compose
/// with prompts — they ARE what prompts eventually invoke.
///
/// A skill morphism must have:
/// - Explicit input/output types
/// - At least one test case
/// - An SBE score >= threshold
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SkillMorphism {
    pub meta: MorphismMeta,
    pub input_type: String,
    pub output_type: String,
    pub implementation_path: String,
    pub test_cases: Vec<crate::omega_engine::omega_engine_physics::TestCase>,
    pub sbe_score: f64,
    pub generation: u32,
    pub parent_id: Option<String>,
}

// ---------------------------------------------------------------------------
// 5. Tests
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;
    use crate::omega_engine::omega_engine_physics::{PhysicsDomain, SolutionShape};

    #[test]
    fn test_seed_morphism_creation() {
        let m = PromptMorphism::seed(
            "prompt-001",
            "QFT Derivation v1",
            PhysicsDomain::QuantumFieldTheory {
                subfield: crate::omega_engine::omega_engine_physics::QFTSubfield::Perturbative,
            },
            SolutionShape::SymbolicDerivation,
        );

        assert_eq!(m.generation, 0);
        assert!(m.parent_id.is_none());
        assert_eq!(m.lineage.len(), 0);
        assert_eq!(m.round_protocol.max_rounds, 5);
        assert_eq!(m.priority_order[0], EpistemicPriority::Truth);
        assert!(m.survival_rate().is_none());
        assert!(m.mean_sbe_score().is_none());
    }

    #[test]
    fn test_evolve_preserves_lineage() {
        let parent = PromptMorphism::seed(
            "parent-001",
            "Parent",
            PhysicsDomain::Unknown,
            SolutionShape::SymbolicDerivation,
        );

        let child = parent.evolve("child-001", "Child v1", vec![]);
        assert_eq!(child.generation, 1);
        assert_eq!(child.parent_id.as_deref(), Some("parent-001"));
        assert_eq!(child.lineage, vec!["parent-001"]);

        let grandchild = child.evolve("grandchild-001", "Grandchild v1", vec![]);
        assert_eq!(grandchild.generation, 2);
        assert_eq!(grandchild.parent_id.as_deref(), Some("child-001"));
        assert_eq!(grandchild.lineage, vec!["child-001", "parent-001"]);
    }

    #[test]
    fn test_survival_rate() {
        let mut m = PromptMorphism::seed(
            "test-001",
            "Test",
            PhysicsDomain::Unknown,
            SolutionShape::SymbolicDerivation,
        );

        assert!(m.survival_rate().is_none());

        m.survival_count = 3;
        m.rejection_count = 1;
        let rate = m.survival_rate().unwrap();
        assert!((rate - 0.75).abs() < 1e-10);
    }

    #[test]
    fn test_mean_sbe_score() {
        let mut m = PromptMorphism::seed(
            "test-002",
            "Test",
            PhysicsDomain::Unknown,
            SolutionShape::SymbolicDerivation,
        );

        assert!(m.mean_sbe_score().is_none());

        m.sbe_history = vec![0.8, 0.9, 0.7];
        let mean = m.mean_sbe_score().unwrap();
        assert!((mean - 0.8).abs() < 1e-10);
    }

    #[test]
    fn test_epistemic_priority_ordering() {
        // Truth must be strictly greater than all others
        assert!(EpistemicPriority::Truth > EpistemicPriority::Testability);
        assert!(EpistemicPriority::Testability > EpistemicPriority::InvariantConsistency);
        assert!(EpistemicPriority::InvariantConsistency > EpistemicPriority::Clarity);
        assert!(EpistemicPriority::Clarity > EpistemicPriority::Fluency);
    }

    #[test]
    fn test_evolve_with_antibodies() {
        use crate::omega_engine::omega_engine_sieve::TrapDetector;
        use crate::omega_engine::omega_engine_trace::{AntiMorphismConstraint, TrapSignature};

        let parent = PromptMorphism::seed(
            "parent-ab",
            "Parent with antibodies",
            PhysicsDomain::Unknown,
            SolutionShape::SymbolicDerivation,
        );

        let constraint = AntiMorphismConstraint {
            target_signature: TrapSignature {
                dominant_trap: TrapDetector::ConceptualAttractorLoop,
                frequency: 0.9,
                average_round_of_failure: 3.0,
                lineage_span: 2,
                cost_burden: 1.0,
                detector_profile: vec![TrapDetector::ConceptualAttractorLoop],
                evidence_samples: vec!["Loop detected".into()],
            },
            forbidden_topology: vec![],
            enforced_invariants: vec![],
            round_protocol_override: Some(3),
            additional_detectors: vec![TrapDetector::ConceptualAttractorLoop],
            mandatory_outputs: vec!["FalsifiableTests".into()],
            minimum_resource_burn: None,
            solution_shape_override: None,
            intent_override: None,
            target_dimension: None,
            constraint_type: None,
            strength: None,
        };

        let child = parent.evolve("child-ab", "Child with antibodies", vec![constraint]);
        assert_eq!(child.active_antibodies.len(), 1);
        assert_eq!(child.active_antibodies[0].round_protocol_override, Some(3));
    }

    #[test]
    fn test_evolve_resets_performance_but_inherits_content() {
        let mut parent = PromptMorphism::seed(
            "perf-parent",
            "Performance Parent",
            PhysicsDomain::Unknown,
            SolutionShape::NumericSolver {
                signature: "f64 -> f64".into(),
            },
        );

        // Set parent performance history
        parent.survival_count = 10;
        parent.rejection_count = 2;
        parent.sbe_history = vec![0.8, 0.9, 0.85];
        parent.canonical_content = Some("Derive the partition function".into());

        let child = parent.evolve("perf-child", "Performance Child", vec![]);

        // Performance counters should be reset
        assert_eq!(child.survival_count, 0);
        assert_eq!(child.rejection_count, 0);
        assert!(child.sbe_history.is_empty());
        assert!(child.fitness.is_none());

        // Content should be inherited
        assert_eq!(
            child.canonical_content.as_deref(),
            Some("Derive the partition function")
        );
    }

    #[test]
    fn test_evolve_cognitive_state_not_inherited() {
        let parent = PromptMorphism::seed(
            "cog-parent",
            "Cognitive Parent",
            PhysicsDomain::Unknown,
            SolutionShape::SymbolicDerivation,
        );

        let child = parent.evolve("cog-child", "Cognitive Child", vec![]);

        // Cognitive state should NOT be inherited
        assert!(child.cognitive_state.is_none());
    }

    #[test]
    fn test_evolve_preserves_parity() {
        use crate::ascent::lambdas::l097::linear::Parity;

        let mut parent = PromptMorphism::seed(
            "parity-parent",
            "Parity Parent",
            PhysicsDomain::Unknown,
            SolutionShape::SymbolicDerivation,
        );
        parent.parity = Parity::Odd;

        let child = parent.evolve("parity-child", "Parity Child", vec![]);
        assert_eq!(child.parity, Parity::Odd);
    }

    #[test]
    fn test_survival_rate_edge_cases() {
        let mut m = PromptMorphism::seed(
            "edge-001",
            "Edge",
            PhysicsDomain::Unknown,
            SolutionShape::SymbolicDerivation,
        );

        // All approvals
        m.survival_count = 5;
        m.rejection_count = 0;
        assert!((m.survival_rate().unwrap() - 1.0).abs() < 1e-10);

        // All rejections
        m.survival_count = 0;
        m.rejection_count = 5;
        assert!((m.survival_rate().unwrap() - 0.0).abs() < 1e-10);
    }

    #[test]
    fn test_mean_sbe_score_single_entry() {
        let mut m = PromptMorphism::seed(
            "sbe-single",
            "Single SBE",
            PhysicsDomain::Unknown,
            SolutionShape::SymbolicDerivation,
        );

        m.sbe_history = vec![0.42];
        let mean = m.mean_sbe_score().unwrap();
        assert!((mean - 0.42).abs() < 1e-10);
    }

    #[test]
    fn test_skill_morphism_construction() {
        let skill = SkillMorphism {
            meta: MorphismMeta::new(
                "skill-001",
                "Compute Partition Function",
                "StatMechInput",
                "PartitionFunction",
                MorphismKind::Prompt,
                vec![],
            ),
            input_type: "StatMechInput".into(),
            output_type: "PartitionFunction".into(),
            implementation_path: "skills/stat_mech/partition.rs".into(),
            test_cases: vec![],
            sbe_score: 0.85,
            generation: 0,
            parent_id: None,
        };

        assert_eq!(skill.meta.id, "skill-001");
        assert_eq!(skill.input_type, "StatMechInput");
        assert!(skill.sbe_score > 0.0);
        assert!(skill.parent_id.is_none());
    }

    #[test]
    fn test_epistemic_priority_serialization_roundtrip() {
        let priority = EpistemicPriority::Truth;
        let json = serde_json::to_string(&priority).unwrap();
        let deserialized: EpistemicPriority = serde_json::from_str(&json).unwrap();
        assert_eq!(priority, deserialized);
    }

    #[test]
    fn test_round_phase_serialization_roundtrip() {
        let phase = RoundPhase::AdversarialStressTest;
        let json = serde_json::to_string(&phase).unwrap();
        let deserialized: RoundPhase = serde_json::from_str(&json).unwrap();
        assert_eq!(phase, deserialized);
    }

    #[test]
    fn test_round_protocol_default_has_five_rounds() {
        let protocol = RoundProtocol::default();
        assert_eq!(protocol.max_rounds, 5);
        assert_eq!(protocol.rounds.len(), 5);
        assert_eq!(protocol.rounds[0].phase, RoundPhase::ManifoldIdentification);
        assert_eq!(protocol.rounds[4].phase, RoundPhase::FinalEpistemicSieve);
    }

    #[test]
    fn test_round_protocol_rounds_have_mandatory_outputs() {
        let protocol = RoundProtocol::default();
        for round in &protocol.rounds {
            assert!(
                !round.mandatory_outputs.is_empty(),
                "Round {} has no mandatory outputs",
                round.number
            );
            assert!(
                !round.forbidden.is_empty(),
                "Round {} has no forbidden patterns",
                round.number
            );
        }
    }

    #[test]
    fn test_intent_classification_default_values() {
        let m = PromptMorphism::seed(
            "intent-test",
            "Intent Test",
            PhysicsDomain::Unknown,
            SolutionShape::SymbolicDerivation,
        );
        assert_eq!(m.intent_classification.morphism_type, "Compute");
        assert!((m.intent_classification.entropy - 0.0).abs() < 1e-10);
        assert!((m.intent_classification.coherence - 1.0).abs() < 1e-10);
        assert!(m.intent_classification.requires_inference);
        assert_eq!(m.intent_classification.threat_level, "Crystal");
    }

    #[test]
    fn test_seed_has_all_trap_detectors() {
        let m = PromptMorphism::seed(
            "trap-test",
            "Trap Test",
            PhysicsDomain::Unknown,
            SolutionShape::SymbolicDerivation,
        );
        assert_eq!(
            m.trap_detectors.len(),
            crate::omega_engine::omega_engine_sieve::TrapDetector::all().len()
        );
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l161__prompt_morphism.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__prompt_morphism.rs bytes=21280 sha256=5aa0d3eb4427e9639e3d8511149e21efd5e2b5d45c2418bbfa41a5a23ea32ba2

use serde::{Deserialize, Serialize};

use crate::ascent::lambdas::l161::structcat::{MorphismKind, MorphismMeta};

use crate::omega_engine::omega_engine_fitness::FitnessVector;
use crate::omega_engine::omega_engine_physics::{PhysicsDomain, SolutionShape};
use crate::omega_engine::omega_engine_sieve::TrapDetector;

#[derive(Debug, Clone, Copy, Serialize, Deserialize, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum EpistemicPriority {
    Fluency = 1,
    Clarity = 2,
    InvariantConsistency = 3,
    Testability = 4,
    Truth = 5,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct RoundProtocol {
    pub max_rounds: u8,
    pub rounds: Vec<Round>,
}

impl Default for RoundProtocol {
    fn default() -> Self {
        Self {
            max_rounds: 5,
            rounds: vec![
                Round {
                    number: 1,
                    phase: RoundPhase::ManifoldIdentification,
                    forbidden: vec![
                        "Skip symmetry classification".into(),
                        "Assume canonical framework without explicit justification".into(),
                    ],
                    mandatory_outputs: vec![
                        "Framework identification".into(),
                        "Symmetry group classification".into(),
                        "Explicit statement of implicit assumptions".into(),
                    ],
                },
                Round {
                    number: 2,
                    phase: RoundPhase::StructuredExpansion,
                    forbidden: vec![
                        "Accept first derivation without adversarial check".into(),
                        "Proceed without testing limiting cases".into(),
                    ],
                    mandatory_outputs: vec![
                        "Red team critique of round 1 output".into(),
                        "Alternative formulation attempt".into(),
                        "Dimensional analysis check".into(),
                    ],
                },
                Round {
                    number: 3,
                    phase: RoundPhase::AdversarialStressTest,
                    forbidden: vec![
                        "Ignore structural criticisms".into(),
                        "Strengthen conclusion without new evidence".into(),
                    ],
                    mandatory_outputs: vec![
                        "Self-critique of reasoning chain".into(),
                        "Identification of conceptual attractor loops".into(),
                        "Explicit dead-end classification".into(),
                    ],
                },
                Round {
                    number: 4,
                    phase: RoundPhase::ConvergenceOrTermination,
                    forbidden: vec![
                        "Continue without testable output".into(),
                        "Aesthetic refinement without structural gain".into(),
                    ],
                    mandatory_outputs: vec![
                        "Summary of results OR explicit termination reason".into(),
                        "Four reference papers (or justification for fewer)".into(),
                        "Proposed test cases (if results exist)".into(),
                    ],
                },
                Round {
                    number: 5,
                    phase: RoundPhase::FinalEpistemicSieve,
                    forbidden: vec![
                        "New exploration".into(),
                        "Changing framework".into(),
                        "Breakthrough tone".into(),
                    ],
                    mandatory_outputs: vec![
                        "Final epistemic verdict: publishable or terminate".into(),
                        "Honest uncertainty assessment".into(),
                        "Known limitations and open questions".into(),
                    ],
                },
            ],
        }
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Round {
    pub number: u8,
    pub phase: RoundPhase,
    pub forbidden: Vec<String>,
    pub mandatory_outputs: Vec<String>,
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq)]
pub enum RoundPhase {
    ManifoldIdentification,
    StructuredExpansion,
    AdversarialStressTest,
    ConvergenceOrTermination,
    FinalEpistemicSieve,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct PromptMorphism {
    pub meta: MorphismMeta,

    pub intent_classification: IntentClassification,

    pub generation: u32,
    pub parent_id: Option<String>,
    pub lineage: Vec<String>,

    pub domain: PhysicsDomain,
    pub solution_shape: SolutionShape,
    pub round_protocol: RoundProtocol,
    pub trap_detectors: Vec<TrapDetector>,
    pub priority_order: Vec<EpistemicPriority>,

    pub fitness: Option<FitnessVector>,
    pub sbe_history: Vec<f64>,
    pub survival_count: u32,
    pub rejection_count: u32,
    pub trap_alert_count: u32,
    #[serde(default)]
    pub active_antibodies: Vec<crate::omega_engine::AntiMorphismConstraint>,

    #[serde(default)]
    pub canonical_content: Option<String>,

    #[serde(default = "default_parity_even")]
    pub parity: crate::ascent::lambdas::l097::linear::Parity,

    #[serde(default)]
    pub cognitive_state: Option<crate::omega_engine::omega_engine_quantum::CognitiveState>,

    #[serde(default)]
    pub quip_state: Option<crate::omega_engine::omega_engine_quip::QuipState>,
}

fn default_parity_even() -> crate::ascent::lambdas::l097::linear::Parity {
    crate::ascent::lambdas::l097::linear::Parity::Even
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct IntentClassification {
    pub morphism_type: String,
    pub entropy: f64,
    pub coherence: f64,
    pub requires_inference: bool,
    pub threat_level: String,
}

impl PromptMorphism {
    pub fn seed(
        id: &str,
        name: &str,
        domain: PhysicsDomain,
        solution_shape: SolutionShape,
    ) -> Self {
        Self {
            meta: MorphismMeta::new(
                id,
                name,
                &domain.source_object(),
                &solution_shape.target_object(),
                MorphismKind::Prompt,
                vec![],
            ),
            intent_classification: IntentClassification {
                morphism_type: "Compute".into(),
                entropy: 0.0,
                coherence: 1.0,
                requires_inference: true,
                threat_level: "Crystal".into(),
            },
            generation: 0,
            parent_id: None,
            lineage: Vec::new(),
            domain,
            solution_shape,
            round_protocol: RoundProtocol::default(),
            trap_detectors: TrapDetector::all(),
            priority_order: vec![
                EpistemicPriority::Truth,
                EpistemicPriority::Testability,
                EpistemicPriority::InvariantConsistency,
                EpistemicPriority::Clarity,
                EpistemicPriority::Fluency,
            ],
            fitness: None,
            sbe_history: Vec::new(),
            survival_count: 0,
            rejection_count: 0,
            trap_alert_count: 0,
            active_antibodies: Vec::new(),
            canonical_content: None,
            parity: crate::ascent::lambdas::l097::linear::Parity::Even,
            cognitive_state: None,
            quip_state: None,
        }
    }

    pub fn evolve(
        &self,
        new_id: &str,
        new_name: &str,
        new_constraints: Vec<crate::omega_engine::AntiMorphismConstraint>,
    ) -> Self {
        let mut lineage = vec![self.meta.id.clone()];
        lineage.extend(self.lineage.iter().cloned());

        let mut active_antibodies = self.active_antibodies.clone();
        let next_generation = self.generation + 1;
        active_antibodies
            .retain(|ab| ab.target_signature.lineage_span as u32 + 10 > next_generation);
        active_antibodies.extend(new_constraints);

        Self {
            meta: MorphismMeta::new(
                new_id,
                new_name,
                &self.meta.source,
                &self.meta.target,
                MorphismKind::Prompt,
                vec![],
            ),
            intent_classification: self.intent_classification.clone(),
            generation: self.generation + 1,
            parent_id: Some(self.meta.id.clone()),
            lineage,
            domain: self.domain.clone(),
            solution_shape: self.solution_shape.clone(),
            round_protocol: self.round_protocol.clone(),
            trap_detectors: self.trap_detectors.clone(),
            priority_order: self.priority_order.clone(),
            fitness: None,
            sbe_history: Vec::new(),
            survival_count: 0,
            rejection_count: 0,
            trap_alert_count: 0,
            active_antibodies,
            canonical_content: self.canonical_content.clone(),
            parity: self.parity,
            cognitive_state: None,
            quip_state: self.quip_state.as_ref().map(|qs| {
                let mut child_qs = qs.clone();
                crate::omega_engine::omega_engine_quip::apply_decoherence(&mut child_qs, 0.05);
                child_qs
            }),
        }
    }

    pub fn survival_rate(&self) -> Option<f64> {
        let total = self.survival_count + self.rejection_count;
        if total == 0 {
            None
        } else {
            Some(self.survival_count as f64 / total as f64)
        }
    }

    pub fn mean_sbe_score(&self) -> Option<f64> {
        if self.sbe_history.is_empty() {
            None
        } else {
            let sum: f64 = self.sbe_history.iter().sum();
            Some(sum / self.sbe_history.len() as f64)
        }
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SkillMorphism {
    pub meta: MorphismMeta,
    pub input_type: String,
    pub output_type: String,
    pub implementation_path: String,
    pub test_cases: Vec<crate::omega_engine::omega_engine_physics::TestCase>,
    pub sbe_score: f64,
    pub generation: u32,
    pub parent_id: Option<String>,
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::omega_engine::omega_engine_physics::{PhysicsDomain, SolutionShape};

    #[test]
    fn test_seed_morphism_creation() {
        let m = PromptMorphism::seed(
            "prompt-001",
            "QFT Derivation v1",
            PhysicsDomain::QuantumFieldTheory {
                subfield: crate::omega_engine::omega_engine_physics::QFTSubfield::Perturbative,
            },
            SolutionShape::SymbolicDerivation,
        );

        assert_eq!(m.generation, 0);
        assert!(m.parent_id.is_none());
        assert_eq!(m.lineage.len(), 0);
        assert_eq!(m.round_protocol.max_rounds, 5);
        assert_eq!(m.priority_order[0], EpistemicPriority::Truth);
        assert!(m.survival_rate().is_none());
        assert!(m.mean_sbe_score().is_none());
    }

    #[test]
    fn test_evolve_preserves_lineage() {
        let parent = PromptMorphism::seed(
            "parent-001",
            "Parent",
            PhysicsDomain::Unknown,
            SolutionShape::SymbolicDerivation,
        );

        let child = parent.evolve("child-001", "Child v1", vec![]);
        assert_eq!(child.generation, 1);
        assert_eq!(child.parent_id.as_deref(), Some("parent-001"));
        assert_eq!(child.lineage, vec!["parent-001"]);

        let grandchild = child.evolve("grandchild-001", "Grandchild v1", vec![]);
        assert_eq!(grandchild.generation, 2);
        assert_eq!(grandchild.parent_id.as_deref(), Some("child-001"));
        assert_eq!(grandchild.lineage, vec!["child-001", "parent-001"]);
    }

    #[test]
    fn test_survival_rate() {
        let mut m = PromptMorphism::seed(
            "test-001",
            "Test",
            PhysicsDomain::Unknown,
            SolutionShape::SymbolicDerivation,
        );

        assert!(m.survival_rate().is_none());

        m.survival_count = 3;
        m.rejection_count = 1;
        let rate = m.survival_rate().unwrap();
        assert!((rate - 0.75).abs() < 1e-10);
    }

    #[test]
    fn test_mean_sbe_score() {
        let mut m = PromptMorphism::seed(
            "test-002",
            "Test",
            PhysicsDomain::Unknown,
            SolutionShape::SymbolicDerivation,
        );

        assert!(m.mean_sbe_score().is_none());

        m.sbe_history = vec![0.8, 0.9, 0.7];
        let mean = m.mean_sbe_score().unwrap();
        assert!((mean - 0.8).abs() < 1e-10);
    }

    #[test]
    fn test_epistemic_priority_ordering() {
        assert!(EpistemicPriority::Truth > EpistemicPriority::Testability);
        assert!(EpistemicPriority::Testability > EpistemicPriority::InvariantConsistency);
        assert!(EpistemicPriority::InvariantConsistency > EpistemicPriority::Clarity);
        assert!(EpistemicPriority::Clarity > EpistemicPriority::Fluency);
    }

    #[test]
    fn test_evolve_with_antibodies() {
        use crate::omega_engine::omega_engine_sieve::TrapDetector;
        use crate::omega_engine::omega_engine_trace::{AntiMorphismConstraint, TrapSignature};

        let parent = PromptMorphism::seed(
            "parent-ab",
            "Parent with antibodies",
            PhysicsDomain::Unknown,
            SolutionShape::SymbolicDerivation,
        );

        let constraint = AntiMorphismConstraint {
            target_signature: TrapSignature {
                dominant_trap: TrapDetector::ConceptualAttractorLoop,
                frequency: 0.9,
                average_round_of_failure: 3.0,
                lineage_span: 2,
                cost_burden: 1.0,
                detector_profile: vec![TrapDetector::ConceptualAttractorLoop],
                evidence_samples: vec!["Loop detected".into()],
            },
            forbidden_topology: vec![],
            enforced_invariants: vec![],
            round_protocol_override: Some(3),
            additional_detectors: vec![TrapDetector::ConceptualAttractorLoop],
            mandatory_outputs: vec!["FalsifiableTests".into()],
            minimum_resource_burn: None,
            solution_shape_override: None,
            intent_override: None,
            target_dimension: None,
            constraint_type: None,
            strength: None,
        };

        let child = parent.evolve("child-ab", "Child with antibodies", vec![constraint]);
        assert_eq!(child.active_antibodies.len(), 1);
        assert_eq!(child.active_antibodies[0].round_protocol_override, Some(3));
    }

    #[test]
    fn test_evolve_resets_performance_but_inherits_content() {
        let mut parent = PromptMorphism::seed(
            "perf-parent",
            "Performance Parent",
            PhysicsDomain::Unknown,
            SolutionShape::NumericSolver {
                signature: "f64 -> f64".into(),
            },
        );

        parent.survival_count = 10;
        parent.rejection_count = 2;
        parent.sbe_history = vec![0.8, 0.9, 0.85];
        parent.canonical_content = Some("Derive the partition function".into());

        let child = parent.evolve("perf-child", "Performance Child", vec![]);

        assert_eq!(child.survival_count, 0);
        assert_eq!(child.rejection_count, 0);
        assert!(child.sbe_history.is_empty());
        assert!(child.fitness.is_none());

        assert_eq!(
            child.canonical_content.as_deref(),
            Some("Derive the partition function")
        );
    }

    #[test]
    fn test_evolve_cognitive_state_not_inherited() {
        let parent = PromptMorphism::seed(
            "cog-parent",
            "Cognitive Parent",
            PhysicsDomain::Unknown,
            SolutionShape::SymbolicDerivation,
        );

        let child = parent.evolve("cog-child", "Cognitive Child", vec![]);

        assert!(child.cognitive_state.is_none());
    }

    #[test]
    fn test_evolve_preserves_parity() {
        use crate::ascent::lambdas::l097::linear::Parity;

        let mut parent = PromptMorphism::seed(
            "parity-parent",
            "Parity Parent",
            PhysicsDomain::Unknown,
            SolutionShape::SymbolicDerivation,
        );
        parent.parity = Parity::Odd;

        let child = parent.evolve("parity-child", "Parity Child", vec![]);
        assert_eq!(child.parity, Parity::Odd);
    }

    #[test]
    fn test_survival_rate_edge_cases() {
        let mut m = PromptMorphism::seed(
            "edge-001",
            "Edge",
            PhysicsDomain::Unknown,
            SolutionShape::SymbolicDerivation,
        );

        m.survival_count = 5;
        m.rejection_count = 0;
        assert!((m.survival_rate().unwrap() - 1.0).abs() < 1e-10);

        m.survival_count = 0;
        m.rejection_count = 5;
        assert!((m.survival_rate().unwrap() - 0.0).abs() < 1e-10);
    }

    #[test]
    fn test_mean_sbe_score_single_entry() {
        let mut m = PromptMorphism::seed(
            "sbe-single",
            "Single SBE",
            PhysicsDomain::Unknown,
            SolutionShape::SymbolicDerivation,
        );

        m.sbe_history = vec![0.42];
        let mean = m.mean_sbe_score().unwrap();
        assert!((mean - 0.42).abs() < 1e-10);
    }

    #[test]
    fn test_skill_morphism_construction() {
        let skill = SkillMorphism {
            meta: MorphismMeta::new(
                "skill-001",
                "Compute Partition Function",
                "StatMechInput",
                "PartitionFunction",
                MorphismKind::Prompt,
                vec![],
            ),
            input_type: "StatMechInput".into(),
            output_type: "PartitionFunction".into(),
            implementation_path: "skills/stat_mech/partition.rs".into(),
            test_cases: vec![],
            sbe_score: 0.85,
            generation: 0,
            parent_id: None,
        };

        assert_eq!(skill.meta.id, "skill-001");
        assert_eq!(skill.input_type, "StatMechInput");
        assert!(skill.sbe_score > 0.0);
        assert!(skill.parent_id.is_none());
    }

    #[test]
    fn test_epistemic_priority_serialization_roundtrip() {
        let priority = EpistemicPriority::Truth;
        let json = serde_json::to_string(&priority).unwrap();
        let deserialized: EpistemicPriority = serde_json::from_str(&json).unwrap();
        assert_eq!(priority, deserialized);
    }

    #[test]
    fn test_round_phase_serialization_roundtrip() {
        let phase = RoundPhase::AdversarialStressTest;
        let json = serde_json::to_string(&phase).unwrap();
        let deserialized: RoundPhase = serde_json::from_str(&json).unwrap();
        assert_eq!(phase, deserialized);
    }

    #[test]
    fn test_round_protocol_default_has_five_rounds() {
        let protocol = RoundProtocol::default();
        assert_eq!(protocol.max_rounds, 5);
        assert_eq!(protocol.rounds.len(), 5);
        assert_eq!(protocol.rounds[0].phase, RoundPhase::ManifoldIdentification);
        assert_eq!(protocol.rounds[4].phase, RoundPhase::FinalEpistemicSieve);
    }

    #[test]
    fn test_round_protocol_rounds_have_mandatory_outputs() {
        let protocol = RoundProtocol::default();
        for round in &protocol.rounds {
            assert!(
                !round.mandatory_outputs.is_empty(),
                "Round {} has no mandatory outputs",
                round.number
            );
            assert!(
                !round.forbidden.is_empty(),
                "Round {} has no forbidden patterns",
                round.number
            );
        }
    }

    #[test]
    fn test_intent_classification_default_values() {
        let m = PromptMorphism::seed(
            "intent-test",
            "Intent Test",
            PhysicsDomain::Unknown,
            SolutionShape::SymbolicDerivation,
        );
        assert_eq!(m.intent_classification.morphism_type, "Compute");
        assert!((m.intent_classification.entropy - 0.0).abs() < 1e-10);
        assert!((m.intent_classification.coherence - 1.0).abs() < 1e-10);
        assert!(m.intent_classification.requires_inference);
        assert_eq!(m.intent_classification.threat_level, "Crystal");
    }

    #[test]
    fn test_seed_has_all_trap_detectors() {
        let m = PromptMorphism::seed(
            "trap-test",
            "Trap Test",
            PhysicsDomain::Unknown,
            SolutionShape::SymbolicDerivation,
        );
        assert_eq!(
            m.trap_detectors.len(),
            crate::omega_engine::omega_engine_sieve::TrapDetector::all().len()
        );
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__prompt_morphism.rs
