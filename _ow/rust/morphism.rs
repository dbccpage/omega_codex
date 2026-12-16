// --- begin source: omega_engine_v0/src__prompt__morphism.rs bytes=21360 sha256=617e745c5fd22e30b5305d6a843fd02f6ef77f168b79e05821d61222d47fb82b
//! --- yaml
//! title: morphism
//! file_name: morphism.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/prompt/morphism.rs
//! status: Goo
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! ---
//! # Prompt Morphism — The Typed Arrow from Problem to Solution
//!
//! A prompt is NOT a string. It is a morphism:
//!
//! ```text
//!   f : Problem(domain, shape) → LLMInstruction(constraints, protocol)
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

use crate::catkit::morphism::{MorphismKind, MorphismMeta};

use super::fitness::FitnessVector;
use super::physics::{PhysicsDomain, SolutionShape};
use super::sieve::TrapDetector;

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

/// A prompt morphism: the typed arrow from problem → LLM instruction.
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
    /// Times the curator approved output from this morphism
    pub survival_count: u32,
    /// Times the curator rejected output from this morphism
    pub rejection_count: u32,
    /// Times the sieve triggered trap alerts on this morphism
    pub trap_alert_count: u32,
    /// Active antibodies protecting this morphism from known traps
    /// SAFE default: empty vec — no antibodies is valid for fresh morphisms.
    #[serde(default)]
    pub active_antibodies: Vec<crate::prompt::AntiMorphismConstraint>,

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
    pub parity: crate::catkit::grassmann::Parity,

    // -- Quantum Prompt Integration (Phase 11) --

    /// The uncollapsed cognitive state of this morphism.
    /// Holds the full density matrix representing hypothesis superposition.
    /// When `None`, the morphism operates in classical mode (legacy behavior).
    /// When `Some`, the sieve and forge can reason about the quantum state
    /// WITHOUT collapsing it to scalars until a `CognitiveMeasurement` occurs.
    /// CAUTION default: None means no quantum state tracked — classical fallback.
    #[serde(default)]
    pub cognitive_state: Option<crate::quantum::CognitiveState>,

    // -- QUIP Integration (Phase 12) --

    /// The QUIP density matrix state over prompt fragment space.
    /// When `Some`, the forge uses verdict-driven unitary evolution on the
    /// fragment basis. When `None`, classical prompt evolution (legacy).
    #[serde(default)]
    pub quip_state: Option<crate::prompt::quip::QuipState>,
}

fn default_parity_even() -> crate::catkit::grassmann::Parity {
    crate::catkit::grassmann::Parity::Even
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
            parity: crate::catkit::grassmann::Parity::Even,
            cognitive_state: None,
            quip_state: None,
        }
    }

    /// Create a child morphism (next generation, inheriting lineage).
    pub fn evolve(&self, new_id: &str, new_name: &str, new_constraints: Vec<crate::prompt::AntiMorphismConstraint>) -> Self {
        let mut lineage = vec![self.meta.id.clone()];
        lineage.extend(self.lineage.iter().cloned());

        let mut active_antibodies = self.active_antibodies.clone();
        active_antibodies.extend(new_constraints);

        Self {
            meta: MorphismMeta::new(
                new_id,
                new_name,
                &self.meta.source,
                &self.meta.target,
                MorphismKind::Prompt,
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
                crate::prompt::quip::apply_decoherence(&mut child_qs, 0.05);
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

/// A skill morphism: Input → Output (atomic capability).
///
/// Skills are the leaves of the morphism tree. They don't compose
/// with prompts — they ARE what prompts eventually invoke.
///
/// A skill morphism must have:
/// - Explicit input/output types
/// - At least one test case
/// - An SBE score ≥ threshold
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SkillMorphism {
    pub meta: MorphismMeta,
    pub input_type: String,
    pub output_type: String,
    pub implementation_path: String,
    pub test_cases: Vec<super::physics::TestCase>,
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
    use crate::prompt::physics::{PhysicsDomain, SolutionShape};

    #[test]
    fn test_seed_morphism_creation() {
        let m = PromptMorphism::seed(
            "prompt-001",
            "QFT Derivation v1",
            PhysicsDomain::QuantumFieldTheory {
                subfield: super::super::physics::QFTSubfield::Perturbative,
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
}
// --- end source: omega_engine_v0/src__prompt__morphism.rs
// --- begin source: omega_engine_v0/src__catkit__morphism.rs bytes=15698 sha256=c3b0d2a3653d166bd07384bf910649341c8f46d16591fb590ff4dab638eefea9
//! --- yaml
//! title: morphism
//! file_name: morphism.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/catkit/morphism.rs
//! status: Goo
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! ---

//! # Morphism — The Universal Arrow
//!
//! In Anomalon, everything is a morphism:
//!
//! - A **prompt** is a morphism: `TaskDescription → LLMOutput`
//! - An **agent** is a morphism: `Task → Code`
//! - A **skill** is a morphism: `Input → Output`
//! - A **meta-skill** is a natural transformation: `Skill → Skill`
//! - A **pipeline** (Diamond Press) is composition: `Monkey ∘ Jester ∘ Sentinel`
//!
//! The rest of the industry gives prompts funny names and job titles.
//! We give them categorical structure with composition laws.
//!
//! ## Category Laws (enforced by types + tests)
//!
//! 1. **Identity**: `id ∘ f = f = f ∘ id`
//! 2. **Associativity**: `(h ∘ g) ∘ f = h ∘ (g ∘ f)`
//! 3. **Type Safety**: `f: A → B, g: B → C ⟹ g ∘ f: A → C`
//!    (Rust's type system enforces this at compile time)
//!
//! ## Graded Morphisms
//!
//! For Z₂-graded categories (fermionic/super), morphisms carry a grade.
//! The `Grade` trait abstracts over grading systems:
//! - Trivial grade `()` — ordinary categories
//! - `Parity` (from `grassmann.rs`) — Z₂-graded (fermionic) categories
//! - Custom grades for other grading structures

use std::fmt;
use std::sync::Arc;
use serde::{Serialize, Deserialize};

// ---------------------------------------------------------------------------
// 1. MorphismKind — classifies the arrow without changing its laws
// ---------------------------------------------------------------------------

/// Every morphism in the system has a kind. This is metadata, not structure —
/// the composition laws don't care what kind a morphism is.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum MorphismKind {
    /// A prompt template: TaskDescription → LLMOutput
    Prompt,
    /// An agent invocation: Task → Code (Monkey, Jester, Sentinel)
    Agent,
    /// A skill: Input → Output (atomic capability)
    Skill,
    /// A meta-skill: Skill → Skill (natural transformation)
    MetaSkill,
    /// A pipeline: composed morphisms (Diamond Press = Expand ∘ Prune ∘ Compress)
    Pipeline,
    /// Identity morphism on an object
    Identity,
    /// Isomorphism (invertible morphism): A ↔ B
    Iso,
}

// ---------------------------------------------------------------------------
// 2. MorphismMeta — the "name tag" that travels with the arrow
// ---------------------------------------------------------------------------

/// Metadata for a morphism instance. This is the categorical "label" —
/// source object, target object, and the arrow's identity.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct MorphismMeta {
    /// Unique identifier for this morphism (e.g., "monkey_expand", "jester_prune")
    pub id: String,
    /// Human-readable name
    pub name: String,
    /// Source object type (domain)
    pub source: String,
    /// Target object type (codomain)
    pub target: String,
    /// Classification
    pub kind: MorphismKind,
    /// Composition depth (0 = atomic, N = composed from N atomics)
    pub depth: u32,
    /// SHA-256 of the prompt/skill content (for content-addressable identity)
    pub content_hash: Option<String>,
}

impl MorphismMeta {
    pub fn new(id: &str, name: &str, source: &str, target: &str, kind: MorphismKind) -> Self {
        Self {
            id: id.to_string(),
            name: name.to_string(),
            source: source.to_string(),
            target: target.to_string(),
            kind,
            depth: 0,
            content_hash: None,
        }
    }

    /// Create metadata for a composed morphism: g ∘ f
    pub fn compose(f: &MorphismMeta, g: &MorphismMeta) -> Self {
        assert_eq!(
            f.target, g.source,
            "Type mismatch in composition: {} → {} cannot compose with {} → {}",
            f.source, f.target, g.source, g.target
        );
        Self {
            id: format!("{}∘{}", g.id, f.id),
            name: format!("{} ∘ {}", g.name, f.name),
            source: f.source.clone(),
            target: g.target.clone(),
            kind: MorphismKind::Pipeline,
            depth: f.depth.max(g.depth) + 1,
            content_hash: None,
        }
    }

    /// Create identity morphism metadata for an object
    pub fn identity(object: &str) -> Self {
        Self {
            id: format!("id_{}", object),
            name: format!("id({})", object),
            source: object.to_string(),
            target: object.to_string(),
            kind: MorphismKind::Identity,
            depth: 0,
            content_hash: None,
        }
    }
}

impl fmt::Display for MorphismMeta {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {} → {} [{:?}]", self.name, self.source, self.target, self.kind)
    }
}

// ---------------------------------------------------------------------------
// 3. Morphism trait — the core abstraction
// ---------------------------------------------------------------------------

/// The universal arrow trait. Every prompt, agent, skill, and pipeline
/// implements this. The Rust type system enforces source/target alignment
/// at compile time via the A and B type parameters.
///
/// ```text
/// f: Morphism<TaskDescription, LLMOutput>     // a prompt
/// g: Morphism<LLMOutput, Code>                 // a code extractor
/// g.compose(f): Morphism<TaskDescription, Code> // a pipeline
/// ```
pub trait Morphism<A, B>: Send + Sync {
    /// Apply the morphism to an input, producing output or error.
    fn apply(&self, input: A) -> anyhow::Result<B>;

    /// Get the categorical metadata for this morphism.
    fn meta(&self) -> &MorphismMeta;
}

// ---------------------------------------------------------------------------
// 3b. Grade trait — unified grading for morphisms
// ---------------------------------------------------------------------------

/// A grade type for graded morphisms (Z₂-graded, Z-graded, etc.).
///
/// This trait abstracts over grading structures used in:
/// - Fermionic (super) categories with Z₂ parity
/// - Chain complexes with Z-degree
/// - Custom grading systems
///
/// The key law: grades compose under morphism composition.
/// For Z₂: Odd ∘ Odd = Even (fermionic Koszul rule).
pub trait Grade: Clone + Default + Send + Sync + fmt::Debug {
    /// Compose grades: the grade of `g ∘ f` is `f.grade().compose(g.grade())`.
    fn compose(&self, other: &Self) -> Self;

    /// Identity grade: the grade of identity morphisms.
    fn identity() -> Self {
        Self::default()
    }
}

/// Trivial grade for ordinary (ungraded) categories.
/// All morphisms have the same trivial grade.
impl Grade for () {
    fn compose(&self, _other: &Self) -> Self {
        ()
    }
}

/// Integer grade for chain complexes.
/// The grade of `g ∘ f` is the sum of their grades.
impl Grade for i32 {
    fn compose(&self, other: &Self) -> Self {
        self + other
    }
}

// ---------------------------------------------------------------------------
// 3c. GradedMorphism trait — morphisms with grade tracking
// ---------------------------------------------------------------------------

/// A morphism with a grade (generalizes parity tracking in fermionic categories).
///
/// This is the canonical trait for morphisms in graded categories.
/// `FermionicMorphism` in `fermionic.rs` is a specialization with `G = Parity`.
///
/// ## Composition Law
///
/// For graded morphisms, the grade of `g ∘ f` is `f.grade().compose(g.grade())`.
/// This captures the Koszul sign rule for fermionic categories.
pub trait GradedMorphism<A, B, G: Grade>: Morphism<A, B> {
    /// The grade of this morphism.
    fn grade(&self) -> G;
}

/// Blanket implementation: any ungraded morphism is trivially graded with `()`.
impl<A, B, M: Morphism<A, B>> GradedMorphism<A, B, ()> for M {
    fn grade(&self) -> () {
        ()
    }
}

// ---------------------------------------------------------------------------
// 4. Concrete morphism types
// ---------------------------------------------------------------------------

/// A closure-based morphism — wraps any Fn(A) -> Result<B> with metadata.
pub struct FnMorphism<A, B> {
    meta: MorphismMeta,
    f: Arc<dyn Fn(A) -> anyhow::Result<B> + Send + Sync>,
}

impl<A, B> FnMorphism<A, B> {
    pub fn new<F>(meta: MorphismMeta, f: F) -> Self
    where
        F: Fn(A) -> anyhow::Result<B> + Send + Sync + 'static,
    {
        Self {
            meta,
            f: Arc::new(f),
        }
    }
}

impl<A: Send + Sync, B: Send + Sync> Morphism<A, B> for FnMorphism<A, B> {
    fn apply(&self, input: A) -> anyhow::Result<B> {
        (self.f)(input)
    }

    fn meta(&self) -> &MorphismMeta {
        &self.meta
    }
}

/// Identity morphism — returns its input unchanged.
pub struct IdMorphism {
    meta: MorphismMeta,
}

impl IdMorphism {
    pub fn new(object: &str) -> Self {
        Self {
            meta: MorphismMeta::identity(object),
        }
    }
}

impl<A: Send + Sync> Morphism<A, A> for IdMorphism {
    fn apply(&self, input: A) -> anyhow::Result<A> {
        Ok(input)
    }

    fn meta(&self) -> &MorphismMeta {
        &self.meta
    }
}

/// Composed morphism: g ∘ f (apply f first, then g).
pub struct ComposedMorphism<A, B, C> {
    meta: MorphismMeta,
    f: Arc<dyn Morphism<A, B>>,
    g: Arc<dyn Morphism<B, C>>,
}

impl<A, B, C> ComposedMorphism<A, B, C>
where
    A: Send + Sync + 'static,
    B: Send + Sync + 'static,
    C: Send + Sync + 'static,
{
    pub fn new(f: Arc<dyn Morphism<A, B>>, g: Arc<dyn Morphism<B, C>>) -> Self {
        let meta = MorphismMeta::compose(f.meta(), g.meta());
        Self { meta, f, g }
    }
}

impl<A, B, C> Morphism<A, C> for ComposedMorphism<A, B, C>
where
    A: Send + Sync + 'static,
    B: Send + Sync + 'static,
    C: Send + Sync + 'static,
{
    fn apply(&self, input: A) -> anyhow::Result<C> {
        let b = self.f.apply(input)?;
        self.g.apply(b)
    }

    fn meta(&self) -> &MorphismMeta {
        &self.meta
    }
}

// ---------------------------------------------------------------------------
// 5. Convenience: compose function (mirrors arrows/kit.rs but typed)
// ---------------------------------------------------------------------------

/// Compose two morphisms: `g ∘ f` (f first, then g).
/// Rust's type system ensures f.target == g.source at compile time.
pub fn compose<A, B, C>(
    f: Arc<dyn Morphism<A, B>>,
    g: Arc<dyn Morphism<B, C>>,
) -> Arc<dyn Morphism<A, C>>
where
    A: Send + Sync + 'static,
    B: Send + Sync + 'static,
    C: Send + Sync + 'static,
{
    Arc::new(ComposedMorphism::new(f, g))
}

/// Lift a pure function into a Morphism.
pub fn arr<A, B, F>(id: &str, name: &str, source: &str, target: &str, f: F) -> Arc<dyn Morphism<A, B>>
where
    A: Send + Sync + 'static,
    B: Send + Sync + 'static,
    F: Fn(A) -> anyhow::Result<B> + Send + Sync + 'static,
{
    Arc::new(FnMorphism::new(
        MorphismMeta::new(id, name, source, target, MorphismKind::Skill),
        f,
    ))
}

/// Create an identity morphism for an object type.
pub fn id<A: Send + Sync + 'static>(object: &str) -> Arc<dyn Morphism<A, A>> {
    Arc::new(IdMorphism::new(object))
}

// ---------------------------------------------------------------------------
// 6. Category laws verification (for tests)
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_identity_law_left() {
        // id ∘ f = f
        let f: Arc<dyn Morphism<i32, i32>> = arr(
            "double", "double", "Int", "Int",
            |x| Ok(x * 2),
        );
        let id_int: Arc<dyn Morphism<i32, i32>> = id("Int");
        let composed = compose(id_int, f);
        assert_eq!(composed.apply(5).unwrap(), 10);
        assert_eq!(composed.meta().source, "Int");
        assert_eq!(composed.meta().target, "Int");
    }

    #[test]
    fn test_identity_law_right() {
        // f ∘ id = f
        let f: Arc<dyn Morphism<i32, i32>> = arr(
            "double", "double", "Int", "Int",
            |x| Ok(x * 2),
        );
        let id_int: Arc<dyn Morphism<i32, i32>> = id("Int");
        let composed = compose(f, id_int);
        assert_eq!(composed.apply(5).unwrap(), 10);
    }

    #[test]
    fn test_associativity() {
        // (h ∘ g) ∘ f = h ∘ (g ∘ f)
        let f: Arc<dyn Morphism<i32, i32>> = arr(
            "add1", "+1", "Int", "Int", |x| Ok(x + 1),
        );
        let g: Arc<dyn Morphism<i32, i32>> = arr(
            "double", "×2", "Int", "Int", |x| Ok(x * 2),
        );
        let h: Arc<dyn Morphism<i32, i32>> = arr(
            "sub3", "-3", "Int", "Int", |x| Ok(x - 3),
        );

        // (h ∘ g) ∘ f
        let hg = compose(g.clone(), h.clone());
        let hg_f = compose(f.clone(), hg);

        // h ∘ (g ∘ f)
        let gf = compose(f, g);
        let h_gf = compose(gf, h);

        // For input 5: f(5)=6, g(6)=12, h(12)=9
        assert_eq!(hg_f.apply(5).unwrap(), 9);
        assert_eq!(h_gf.apply(5).unwrap(), 9);
    }

    #[test]
    fn test_morphism_meta_composition() {
        let f_meta = MorphismMeta::new("monkey", "Monkey", "Task", "RawCode", MorphismKind::Agent);
        let g_meta = MorphismMeta::new("jester", "Jester", "RawCode", "CritiquedCode", MorphismKind::Agent);
        let composed = MorphismMeta::compose(&f_meta, &g_meta);

        assert_eq!(composed.source, "Task");
        assert_eq!(composed.target, "CritiquedCode");
        assert_eq!(composed.kind, MorphismKind::Pipeline);
        assert_eq!(composed.depth, 1);
        assert_eq!(composed.id, "jester∘monkey");
    }

    #[test]
    fn test_diamond_press_as_composition() {
        // Diamond Press = Sentinel ∘ Jester ∘ Monkey
        let monkey: Arc<dyn Morphism<String, String>> = arr(
            "monkey", "Monkey (Expand)", "Task", "RawCode",
            |task| Ok(format!("// Generated from: {}\nfn main() {{}}", task)),
        );
        let jester: Arc<dyn Morphism<String, String>> = arr(
            "jester", "Jester (Prune)", "RawCode", "CritiquedCode",
            |code| Ok(format!("// REVIEWED\n{}", code)),
        );
        let sentinel: Arc<dyn Morphism<String, String>> = arr(
            "sentinel", "Sentinel (Compress)", "CritiquedCode", "HardenedCode",
            |code| Ok(format!("// HARDENED\n{}", code)),
        );

        // Compose: Sentinel ∘ Jester ∘ Monkey
        let pipeline = compose(compose(monkey, jester), sentinel);

        let result = pipeline.apply("Solve hydrogen atom".to_string()).unwrap();
        assert!(result.starts_with("// HARDENED\n// REVIEWED\n// Generated from:"));

        let meta = pipeline.meta();
        assert_eq!(meta.source, "Task");
        assert_eq!(meta.target, "HardenedCode");
        assert_eq!(meta.kind, MorphismKind::Pipeline);
        assert_eq!(meta.depth, 2); // two levels of composition
    }
}
// --- end source: omega_engine_v0/src__catkit__morphism.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l020__morphism.rs bytes=6270 sha256=745cb656122e4dc3d3f8bff6da501c20c7c2702d3a6afb27d4b6f17d0ab34b4b
//! # Morphism — The Universal Arrow
//!
//! `f : A → B` — a structure-preserving map between objects.
//!
//! Three axioms (with composition from `composition.rs`):
//! 1. Typing:        f : A → B has exactly one source and one target
//! 2. Identity:      id_A : A → A exists for every object A
//! 3. Composition:   f : A → B, g : B → C ⟹ g ∘ f : A → C
//!
//! Everything in the Tower is a morphism:
//! - A Lambda is a morphism:  `State_before → State_after`
//! - A prompt is a morphism:  `TaskDescription → LLMOutput`
//! - A pipeline is composition: `f₃ ∘ f₂ ∘ f₁`
//!
//! The Lambda layer (l161/structcat.rs) builds the typed, fallible
//! version (`Morphism<A,B>`) on top of this ground-level definition.

use std::fmt;

// ─── Morphism Kind ───────────────────────────────────────────────────

/// Classification of an arrow. Metadata — does not affect composition laws.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum ArrowKind {
    /// Identity morphism: id_A
    Identity,
    /// Atomic arrow: a single primitive operation
    Atom,
    /// Composed arrow: g ∘ f
    Composite,
    /// Isomorphism: invertible arrow with an explicit inverse
    Iso,
}

// ─── Arrow ───────────────────────────────────────────────────────────

/// A morphism (arrow) in a category: `source → target`.
///
/// This is the ontology-level record. It carries no behavior —
/// behavior lives in the Lambda layer as `Morphism<A,B>::apply`.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Arrow {
    pub name: String,
    pub source: String,
    pub target: String,
    pub kind: ArrowKind,
    /// Composition depth: 0 for atoms and identities, n for n-fold composites.
    pub depth: u32,
}

impl Arrow {
    pub fn new(name: &str, source: &str, target: &str) -> Self {
        Self {
            name: name.into(),
            source: source.into(),
            target: target.into(),
            kind: ArrowKind::Atom,
            depth: 0,
        }
    }

    pub fn identity(object: &str) -> Self {
        Self {
            name: format!("id_{}", object),
            source: object.into(),
            target: object.into(),
            kind: ArrowKind::Identity,
            depth: 0,
        }
    }

    /// Compose `self` with `other`: `other ∘ self`.
    /// Returns `None` on type mismatch (`self.target ≠ other.source`).
    pub fn compose(&self, other: &Arrow) -> Option<Arrow> {
        if self.target != other.source {
            return None;
        }
        Some(Arrow {
            name: format!("{}∘{}", other.name, self.name),
            source: self.source.clone(),
            target: other.target.clone(),
            kind: ArrowKind::Composite,
            depth: self.depth.max(other.depth) + 1,
        })
    }

    /// Is this an identity arrow?
    pub fn is_identity(&self) -> bool {
        self.kind == ArrowKind::Identity
    }

    /// Is this an endomorphism (source = target)?
    pub fn is_endo(&self) -> bool {
        self.source == self.target
    }
}

impl fmt::Display for Arrow {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {} → {}", self.name, self.source, self.target)
    }
}

// ─── Morphism trait (ontology level) ─────────────────────────────────

/// The minimal morphism contract: anything that has a source, target, and
/// can be described as an arrow.
///
/// The Lambda layer's `Morphism<A,B>` (l161) extends this with typed
/// `apply` and runtime metadata.
pub trait HasArrow {
    fn arrow(&self) -> &Arrow;

    fn source(&self) -> &str {
        &self.arrow().source
    }
    fn target(&self) -> &str {
        &self.arrow().target
    }
    fn is_identity(&self) -> bool {
        self.arrow().is_identity()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_arrow_compose() {
        let f = Arrow::new("f", "A", "B");
        let g = Arrow::new("g", "B", "C");
        let gf = f.compose(&g).unwrap();
        assert_eq!(gf.source, "A");
        assert_eq!(gf.target, "C");
        assert_eq!(gf.kind, ArrowKind::Composite);
        assert_eq!(gf.depth, 1);
    }

    #[test]
    fn test_arrow_type_mismatch() {
        let f = Arrow::new("f", "A", "B");
        let h = Arrow::new("h", "C", "D");
        assert!(f.compose(&h).is_none());
    }

    #[test]
    fn test_identity_left() {
        let id = Arrow::identity("A");
        let f = Arrow::new("f", "A", "B");
        let composed = id.compose(&f).unwrap();
        assert_eq!(composed.source, "A");
        assert_eq!(composed.target, "B");
    }

    #[test]
    fn test_identity_right() {
        let f = Arrow::new("f", "A", "B");
        let id = Arrow::identity("B");
        let composed = f.compose(&id).unwrap();
        assert_eq!(composed.source, "A");
        assert_eq!(composed.target, "B");
    }

    #[test]
    fn test_associativity() {
        let f = Arrow::new("f", "A", "B");
        let g = Arrow::new("g", "B", "C");
        let h = Arrow::new("h", "C", "D");

        // (h ∘ g) ∘ f
        let hg = g.compose(&h).unwrap();
        let hg_f = f.compose(&hg).unwrap();

        // h ∘ (g ∘ f)
        let gf = f.compose(&g).unwrap();
        let h_gf = gf.compose(&h).unwrap();

        // Same source and target
        assert_eq!(hg_f.source, h_gf.source);
        assert_eq!(hg_f.target, h_gf.target);
    }

    #[test]
    fn test_endo_detection() {
        let endo = Arrow::new("twist", "V", "V");
        assert!(endo.is_endo());
        let non_endo = Arrow::new("f", "A", "B");
        assert!(!non_endo.is_endo());
    }

    #[test]
    fn test_display() {
        let f = Arrow::new("f", "A", "B");
        assert_eq!(format!("{}", f), "f: A → B");
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l020__morphism.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__morphism.rs bytes=3900 sha256=ba6a93b5c01eeca7e8faef4dcb3427767350fe5b0c0a844a78d2bd7689329783

use std::fmt;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum ArrowKind {
    Identity,
    Atom,
    Composite,
    Iso,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Arrow {
    pub name: String,
    pub source: String,
    pub target: String,
    pub kind: ArrowKind,
    pub depth: u32,
}

impl Arrow {
    pub fn new(name: &str, source: &str, target: &str) -> Self {
        Self {
            name: name.into(),
            source: source.into(),
            target: target.into(),
            kind: ArrowKind::Atom,
            depth: 0,
        }
    }

    pub fn identity(object: &str) -> Self {
        Self {
            name: format!("id_{}", object),
            source: object.into(),
            target: object.into(),
            kind: ArrowKind::Identity,
            depth: 0,
        }
    }

    pub fn compose(&self, other: &Arrow) -> Option<Arrow> {
        if self.target != other.source {
            return None;
        }
        Some(Arrow {
            name: format!("{}∘{}", other.name, self.name),
            source: self.source.clone(),
            target: other.target.clone(),
            kind: ArrowKind::Composite,
            depth: self.depth.max(other.depth) + 1,
        })
    }

    pub fn is_identity(&self) -> bool {
        self.kind == ArrowKind::Identity
    }

    pub fn is_endo(&self) -> bool {
        self.source == self.target
    }
}

impl fmt::Display for Arrow {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {} → {}", self.name, self.source, self.target)
    }
}

pub trait HasArrow {
    fn arrow(&self) -> &Arrow;

    fn source(&self) -> &str {
        &self.arrow().source
    }
    fn target(&self) -> &str {
        &self.arrow().target
    }
    fn is_identity(&self) -> bool {
        self.arrow().is_identity()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_arrow_compose() {
        let f = Arrow::new("f", "A", "B");
        let g = Arrow::new("g", "B", "C");
        let gf = f.compose(&g).unwrap();
        assert_eq!(gf.source, "A");
        assert_eq!(gf.target, "C");
        assert_eq!(gf.kind, ArrowKind::Composite);
        assert_eq!(gf.depth, 1);
    }

    #[test]
    fn test_arrow_type_mismatch() {
        let f = Arrow::new("f", "A", "B");
        let h = Arrow::new("h", "C", "D");
        assert!(f.compose(&h).is_none());
    }

    #[test]
    fn test_identity_left() {
        let id = Arrow::identity("A");
        let f = Arrow::new("f", "A", "B");
        let composed = id.compose(&f).unwrap();
        assert_eq!(composed.source, "A");
        assert_eq!(composed.target, "B");
    }

    #[test]
    fn test_identity_right() {
        let f = Arrow::new("f", "A", "B");
        let id = Arrow::identity("B");
        let composed = f.compose(&id).unwrap();
        assert_eq!(composed.source, "A");
        assert_eq!(composed.target, "B");
    }

    #[test]
    fn test_associativity() {
        let f = Arrow::new("f", "A", "B");
        let g = Arrow::new("g", "B", "C");
        let h = Arrow::new("h", "C", "D");

        let hg = g.compose(&h).unwrap();
        let hg_f = f.compose(&hg).unwrap();

        let gf = f.compose(&g).unwrap();
        let h_gf = gf.compose(&h).unwrap();

        assert_eq!(hg_f.source, h_gf.source);
        assert_eq!(hg_f.target, h_gf.target);
    }

    #[test]
    fn test_endo_detection() {
        let endo = Arrow::new("twist", "V", "V");
        assert!(endo.is_endo());
        let non_endo = Arrow::new("f", "A", "B");
        assert!(!non_endo.is_endo());
    }

    #[test]
    fn test_display() {
        let f = Arrow::new("f", "A", "B");
        assert_eq!(format!("{}", f), "f: A → B");
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__morphism.rs
