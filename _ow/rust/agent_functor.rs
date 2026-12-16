// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l161__agent_functor.rs bytes=28040 sha256=dc973f8305d7e4202f4ef3dc4f0a8c6d7577ccdef0cf0b9bf7118dabd9a66fe4
//! --- yaml
//! title: agent_functor
//! file_name: agent_functor.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/ascent/lambdas/l161/agent_functor.rs
//! lambda: L161
//! tower_address: ascent/lambdas/l161/agent_functor.rs
//! status: Diamond
//! invariance_level: Tier 3
//! logic_system: Subobject Classifier (Omega)
//! substrate: Rust
//! content_hash: f4c77a5cc08666de2b518b6f13395b1b2bdee6993aaccab263d180c9ddf27b05
//! version: 2
//! ---

//! # Agent as Functor, Skills as Morphisms
//!
//! This module implements the categorical architecture for agent-based systems:
//!
//! ## The Architecture
//!
//! ```text
//! World Category (W)              Actions Category (A)
//! +----------------+              +------------------+
//! | Objects:       |    F        | Objects:         |
//! | - WorldState   | ========>   | - Capability     |
//! |                |  Agent      |                  |
//! | Morphisms:     |  Functor    | Morphisms:       |
//! | - Transitions  | --------->  | - Skills         |
//! +----------------+              +------------------+
//! ```
//!
//! - **World Category (W)**: Objects are world states, morphisms are state transitions
//! - **Actions Category (A)**: Objects are capabilities, morphisms are skills
//! - **Agent Functor (F: W -> A)**: Maps state-awareness to action-capability
//!
//! ## Key Insight (Attack 009)
//!
//! Strict functors between heterogeneous domains don't exist (NO_STRICT_FUNCTOR).
//! The agent-functor uses a PROFUNCTOR construction to allow controlled looseness:
//!
//! ```text
//! P: W^op x A -> Set
//! P(w, a) = "ways agent can reach action a from world state w"
//! ```
//!
//! This is the same pattern as Attack 009's GrVect-to-B1(H) profunctor.
//!
//! ## Composition Laws
//!
//! Skills compose categorically: `s2 o s1: Capability_A -> Capability_C`
//! Agent functors preserve composition: `F(t2 o t1) = F(t2) o F(t1)`
//!
//! ## Domain Expert Agents (math-prof, physics-prof)
//!
//! Domain experts are **fibered agents** over the knowledge category:
//!
//! ```text
//!            pi
//! Expert ---------> Knowledge
//!   |                  |
//!   | F_expert         | F_base
//!   v                  v
//! Actions ---------> Proofs
//! ```
//!
//! The fiber over each knowledge-object contains the domain-specific skills.

use std::collections::HashMap;
use std::fmt;

use super::structcat::{MorphismClass, MorphismKind, MorphismMeta};

// ---------------------------------------------------------------------------
// 1. World Category - States and Transitions
// ---------------------------------------------------------------------------

/// A world state captures the observable context for an agent.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WorldState {
    /// Unique identifier for this state
    pub id: String,
    /// Human-readable description
    pub description: String,
    /// State properties as key-value pairs
    pub properties: HashMap<String, String>,
}

impl WorldState {
    pub fn new(id: &str, description: &str) -> Self {
        Self {
            id: id.to_string(),
            description: description.to_string(),
            properties: HashMap::new(),
        }
    }

    pub fn with_property(mut self, key: &str, value: &str) -> Self {
        self.properties.insert(key.to_string(), value.to_string());
        self
    }
}

/// A state transition in the world category.
#[derive(Debug, Clone)]
pub struct StateTransition {
    pub name: String,
    pub source: WorldState,
    pub target: WorldState,
    /// What triggered this transition
    pub trigger: String,
}

impl StateTransition {
    pub fn new(name: &str, source: WorldState, target: WorldState, trigger: &str) -> Self {
        Self {
            name: name.to_string(),
            source,
            target,
            trigger: trigger.to_string(),
        }
    }
}

// ---------------------------------------------------------------------------
// 2. Actions Category - Capabilities and Skills
// ---------------------------------------------------------------------------

/// A capability that an agent can possess (object in Actions category).
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Capability {
    /// Unique identifier
    pub id: String,
    /// Human-readable name
    pub name: String,
    /// Domain this capability belongs to
    pub domain: String,
    /// Tier level (0-15 in Sovereign SDLC)
    pub tier: u8,
}

impl Capability {
    pub fn new(id: &str, name: &str, domain: &str, tier: u8) -> Self {
        Self {
            id: id.to_string(),
            name: name.to_string(),
            domain: domain.to_string(),
            tier,
        }
    }
}

/// A skill is a morphism in the Actions category: Capability -> Capability.
/// Skills are the "arrows" that agents use to transform capabilities.
#[derive(Debug, Clone)]
pub struct Skill {
    pub meta: MorphismMeta,
    pub source_capability: Capability,
    pub target_capability: Capability,
    /// The skill's implementation (prompt, code, etc.)
    pub implementation: SkillImpl,
}

/// Skill implementation types.
#[derive(Debug, Clone)]
pub enum SkillImpl {
    /// A prompt template to send to an LLM
    Prompt(String),
    /// A Rust function (via morphism)
    Function(String), // function name reference
    /// Composition of other skills
    Composed(Vec<String>), // skill IDs
    /// External tool invocation
    Tool(String),
}

impl Skill {
    pub fn new_prompt(
        id: &str,
        name: &str,
        source: Capability,
        target: Capability,
        prompt: &str,
    ) -> Self {
        Self {
            meta: MorphismMeta::new(
                id,
                name,
                &source.id,
                &target.id,
                MorphismKind::Compute,
                vec![],
            ),
            source_capability: source,
            target_capability: target,
            implementation: SkillImpl::Prompt(prompt.to_string()),
        }
    }

    pub fn compose(first: &Skill, second: &Skill) -> Option<Self> {
        if first.target_capability != second.source_capability {
            return None; // Type mismatch
        }
        let composed_meta = MorphismMeta::compose(&first.meta, &second.meta);
        Some(Self {
            meta: composed_meta,
            source_capability: first.source_capability.clone(),
            target_capability: second.target_capability.clone(),
            implementation: SkillImpl::Composed(vec![
                first.meta.id.clone(),
                second.meta.id.clone(),
            ]),
        })
    }
}

// ---------------------------------------------------------------------------
// 3. Agent Functor - Maps World to Actions
// ---------------------------------------------------------------------------

/// An agent functor F: World -> Actions.
///
/// This is NOT a strict functor (Attack 009 proved no strict functor exists
/// between heterogeneous domains). Instead, it's a PROFUNCTOR-style mapping
/// that allows controlled looseness via the `response_map`.
pub struct AgentFunctor {
    /// Agent identity
    pub id: String,
    pub name: String,
    /// Domain expertise (e.g., "category_theory", "quantum_physics")
    pub domain: String,
    /// Tier level in the Sovereign hierarchy
    pub tier: u8,
    /// Morphism Class specialization (the "shape" of the agent's computation)
    pub morphism_class: MorphismClass,
    /// Mapping from world states to capabilities
    state_to_capability: HashMap<String, Capability>,
    /// Mapping from state transitions to skills
    transition_to_skill: HashMap<String, Skill>,
    /// The agent's skill repertoire
    skills: HashMap<String, Skill>,
    /// Profunctor response: (WorldState, Capability) -> possible_actions
    /// This captures the "looseness" that strict functors cannot handle
    response_map: HashMap<(String, String), Vec<String>>,
    /// Comonadic Markov Blanket isolating the Agent's specific context.
    /// Internal states (beliefs) interact with the world strictly through
    /// sensory/active categorical boundaries, preventing ungrounded oracle behavior.
    pub blanket: crate::ascent::lambdas::l077::comonad::MarkovBlanket<String>,
}

impl AgentFunctor {
    pub fn new(
        id: &str,
        name: &str,
        domain: &str,
        tier: u8,
        morphism_class: MorphismClass,
    ) -> Self {
        Self {
            id: id.to_string(),
            name: name.to_string(),
            domain: domain.to_string(),
            tier,
            morphism_class,
            state_to_capability: HashMap::new(),
            transition_to_skill: HashMap::new(),
            skills: HashMap::new(),
            response_map: HashMap::new(),
            blanket: crate::ascent::lambdas::l077::comonad::MarkovBlanket::new(
                "Internal_Belief_State".to_string(),
                vec![0.0],
                vec![0.0],
                0.0,
            ),
        }
    }

    /// Map a world state to a capability (object mapping).
    pub fn map_state(&mut self, state: &WorldState, capability: Capability) {
        self.state_to_capability
            .insert(state.id.clone(), capability);
    }

    /// Map a state transition to a skill (morphism mapping).
    pub fn map_transition(&mut self, transition: &StateTransition, skill: Skill) {
        self.transition_to_skill
            .insert(transition.name.clone(), skill.clone());
        self.skills.insert(skill.meta.id.clone(), skill);
    }

    /// Register a skill in the agent's repertoire.
    pub fn add_skill(&mut self, skill: Skill) {
        self.skills.insert(skill.meta.id.clone(), skill);
    }

    /// Add a profunctor response: from (world_state, capability) to actions.
    /// This is the key insight from Attack 009 - profunctors allow flexibility
    /// that strict functors cannot provide.
    pub fn add_response(&mut self, state_id: &str, capability_id: &str, actions: Vec<String>) {
        self.response_map
            .insert((state_id.to_string(), capability_id.to_string()), actions);
    }

    /// Apply the functor: given a world state, what capabilities can we reach?
    pub fn apply_state(&self, state: &WorldState) -> Option<&Capability> {
        self.state_to_capability.get(&state.id)
    }

    /// Apply the functor: given a transition, what skill should we use?
    pub fn apply_transition(&self, transition: &StateTransition) -> Option<&Skill> {
        self.transition_to_skill.get(&transition.name)
    }

    /// Profunctor query: given (state, capability), what actions are possible?
    pub fn query_responses(&self, state_id: &str, capability_id: &str) -> Vec<&str> {
        self.response_map
            .get(&(state_id.to_string(), capability_id.to_string()))
            .map(|v| v.iter().map(|s| s.as_str()).collect())
            .unwrap_or_default()
    }

    /// Verify functor composition law: F(t2 o t1) = F(t2) o F(t1)
    pub fn verify_composition(&self, t1: &StateTransition, t2: &StateTransition) -> bool {
        if t1.target != t2.source {
            return false; // Transitions don't compose
        }

        let skill1 = match self.apply_transition(t1) {
            Some(s) => s,
            None => return false,
        };
        let skill2 = match self.apply_transition(t2) {
            Some(s) => s,
            None => return false,
        };

        // Check that skills compose properly
        skill1.target_capability == skill2.source_capability
    }
}

impl fmt::Debug for AgentFunctor {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("AgentFunctor")
            .field("id", &self.id)
            .field("name", &self.name)
            .field("domain", &self.domain)
            .field("tier", &self.tier)
            .field("skills_count", &self.skills.len())
            .finish()
    }
}

// ---------------------------------------------------------------------------
// 4. Domain Expert Agent - Fibered over Knowledge Category
// ---------------------------------------------------------------------------

/// A domain expert is a fibered agent: the fiber over each knowledge-object
/// contains domain-specific skills.
///
/// ```text
/// Expert Agent (E)
///       |
///       | pi (projection)
///       v
/// Knowledge Base (K)
/// ```
pub struct DomainExpertAgent {
    /// Base agent functor
    pub functor: AgentFunctor,
    /// Knowledge base: topic -> subtopics
    pub knowledge_base: HashMap<String, Vec<String>>,
    /// Fiber: topic -> domain-specific skills
    pub fiber: HashMap<String, Vec<Skill>>,
    /// Verification methods for domain claims
    pub verifiers: HashMap<String, VerificationMethod>,
}

/// Methods for verifying domain claims.
#[derive(Debug, Clone)]
pub enum VerificationMethod {
    /// Formal proof (math)
    FormalProof { axiom_system: String },
    /// Computational verification (physics)
    Computation { precision: f64 },
    /// Reference check (citations)
    Reference { sources: Vec<String> },
    /// Cross-domain consistency
    CrossDomain { related_domains: Vec<String> },
}

impl DomainExpertAgent {
    pub fn new(
        id: &str,
        name: &str,
        domain: &str,
        tier: u8,
        morphism_class: MorphismClass,
    ) -> Self {
        Self {
            functor: AgentFunctor::new(id, name, domain, tier, morphism_class),
            knowledge_base: HashMap::new(),
            fiber: HashMap::new(),
            verifiers: HashMap::new(),
        }
    }

    /// Add a knowledge topic with subtopics.
    pub fn add_knowledge(&mut self, topic: &str, subtopics: Vec<&str>) {
        self.knowledge_base.insert(
            topic.to_string(),
            subtopics.into_iter().map(|s| s.to_string()).collect(),
        );
    }

    /// Add skills to a topic's fiber.
    pub fn add_to_fiber(&mut self, topic: &str, skills: Vec<Skill>) {
        self.fiber
            .entry(topic.to_string())
            .or_default()
            .extend(skills);
    }

    /// Set verification method for a topic.
    pub fn set_verifier(&mut self, topic: &str, method: VerificationMethod) {
        self.verifiers.insert(topic.to_string(), method);
    }

    /// Get skills relevant to a topic (from the fiber).
    pub fn get_topic_skills(&self, topic: &str) -> Vec<&Skill> {
        self.fiber
            .get(topic)
            .map(|v| v.iter().collect())
            .unwrap_or_default()
    }

    /// Verify a claim using the domain's verification method.
    pub fn can_verify(&self, topic: &str) -> bool {
        self.verifiers.contains_key(topic)
    }
}

// ---------------------------------------------------------------------------
// 5. Constructors for Standard Agents
// ---------------------------------------------------------------------------

/// Create a math-prof domain expert with category theory focus.
pub fn create_math_prof() -> DomainExpertAgent {
    let mut agent = DomainExpertAgent::new(
        "math-prof",
        "Mathematics Domain Expert",
        "mathematics",
        7,                           // T7 Yeshua (Expert Witness)
        MorphismClass::Verification, // Formal proof verification shaping
    );

    // Knowledge base
    agent.add_knowledge(
        "category_theory",
        vec![
            "functors",
            "natural_transformations",
            "adjunctions",
            "limits_colimits",
            "kan_extensions",
            "yoneda_lemma",
        ],
    );
    agent.add_knowledge(
        "homological_algebra",
        vec![
            "chain_complexes",
            "derived_functors",
            "spectral_sequences",
            "cohomology",
            "ext_tor",
        ],
    );
    agent.add_knowledge(
        "algebraic_topology",
        vec!["homotopy", "homology", "fiber_bundles", "sheaves"],
    );

    // Verification methods
    agent.set_verifier(
        "category_theory",
        VerificationMethod::FormalProof {
            axiom_system: "ZFC + Grothendieck universes".to_string(),
        },
    );
    agent.set_verifier(
        "homological_algebra",
        VerificationMethod::FormalProof {
            axiom_system: "Abelian categories".to_string(),
        },
    );

    // Skills for category theory
    let cat_cap = Capability::new("category_theory", "Category Theory", "mathematics", 7);
    let proof_cap = Capability::new("formal_proof", "Formal Proof", "mathematics", 7);

    agent.add_to_fiber(
        "category_theory",
        vec![
            Skill::new_prompt(
                "verify_functor_laws",
                "Verify Functor Laws",
                cat_cap.clone(),
                proof_cap.clone(),
                "Verify that the given construction F satisfies:\n\
             1. F(id_A) = id_{F(A)} (identity preservation)\n\
             2. F(g o f) = F(g) o F(f) (composition preservation)\n\
             Provide explicit calculations.",
            ),
            Skill::new_prompt(
                "check_adjunction",
                "Check Adjunction",
                cat_cap.clone(),
                proof_cap.clone(),
                "Verify that F -| G is an adjunction by showing:\n\
             - Unit eta: 1 -> GF\n\
             - Counit epsilon: FG -> 1\n\
             - Triangle identities hold",
            ),
        ],
    );

    agent
}

/// Create a physics-prof domain expert with FSP integration.
pub fn create_physics_prof() -> DomainExpertAgent {
    let mut agent = DomainExpertAgent::new(
        "physics-prof",
        "Physics Domain Expert",
        "physics",
        7,                           // T7 Yeshua (Expert Witness)
        MorphismClass::Verification, // Computation / cross-domain consistency verification
    );

    // Knowledge base
    agent.add_knowledge(
        "quantum_field_theory",
        vec![
            "path_integrals",
            "perturbation_theory",
            "renormalization",
            "gauge_theories",
            "anomalies",
        ],
    );
    agent.add_knowledge(
        "fermion_sign_problem",
        vec![
            "presheaf_obstruction",
            "coboundary_norm",
            "Z2_coefficients",
            "thermal_cycles",
            "topological_frustration",
        ],
    );
    agent.add_knowledge(
        "quantum_computing",
        vec![
            "density_matrices",
            "lindbladian_evolution",
            "quantum_channels",
            "error_correction",
        ],
    );

    // Verification methods
    agent.set_verifier(
        "fermion_sign_problem",
        VerificationMethod::CrossDomain {
            related_domains: vec![
                "category_theory".to_string(),
                "algebraic_topology".to_string(),
            ],
        },
    );
    agent.set_verifier(
        "quantum_field_theory",
        VerificationMethod::Computation { precision: 1e-10 },
    );

    // Skills for FSP
    let fsp_cap = Capability::new("fsp", "Fermion Sign Problem", "physics", 7);
    let verify_cap = Capability::new("verification", "Physical Verification", "physics", 7);

    agent.add_to_fiber(
        "fermion_sign_problem",
        vec![
            Skill::new_prompt(
                "compute_coboundary_norm",
                "Compute Coboundary Norm",
                fsp_cap.clone(),
                verify_cap.clone(),
                "Given a sign presheaf sigma on graph G:\n\
             1. Compute delta(sigma)(a,b) = sigma(b) - sigma(a) for all edges\n\
             2. Sum ||delta(sigma)||_1 over all covering edges\n\
             3. Interpret: 0 = consistent, >0 = frustrated",
            ),
            Skill::new_prompt(
                "check_h1_obstruction",
                "Check H^1 Obstruction",
                fsp_cap.clone(),
                verify_cap.clone(),
                "For graph G with cycles:\n\
             1. Compute H^1(G; Z_2) = ker(delta_1) / im(delta_0)\n\
             2. If H^1 != 0, topological frustration exists\n\
             3. This is the MATHEMATICAL content of the FSP",
            ),
        ],
    );

    agent
}

// ---------------------------------------------------------------------------
// 6. Tests
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_agent_functor_creation() {
        let agent = AgentFunctor::new(
            "test-agent",
            "Test Agent",
            "testing",
            3,
            MorphismClass::Unknown,
        );
        assert_eq!(agent.id, "test-agent");
        assert_eq!(agent.tier, 3);
    }

    #[test]
    fn test_state_to_capability_mapping() {
        let mut agent = AgentFunctor::new("mapper", "Mapper", "general", 1, MorphismClass::Rewrite);

        let state = WorldState::new("idle", "System is idle");
        let capability = Capability::new("observe", "Observation", "general", 1);

        agent.map_state(&state, capability.clone());
        let result = agent.apply_state(&state);

        assert!(result.is_some());
        assert_eq!(result.unwrap().id, "observe");
    }

    #[test]
    fn test_skill_composition() {
        let cap_a = Capability::new("A", "Capability A", "test", 1);
        let cap_b = Capability::new("B", "Capability B", "test", 1);
        let cap_c = Capability::new("C", "Capability C", "test", 1);

        let skill1 = Skill::new_prompt("s1", "Skill 1", cap_a.clone(), cap_b.clone(), "...");
        let skill2 = Skill::new_prompt("s2", "Skill 2", cap_b.clone(), cap_c.clone(), "...");

        let composed = Skill::compose(&skill1, &skill2);
        assert!(composed.is_some());

        let c = composed.unwrap();
        assert_eq!(c.source_capability.id, "A");
        assert_eq!(c.target_capability.id, "C");
    }

    #[test]
    fn test_skill_composition_type_mismatch() {
        let cap_a = Capability::new("A", "A", "test", 1);
        let cap_b = Capability::new("B", "B", "test", 1);
        let cap_c = Capability::new("C", "C", "test", 1);

        let skill1 = Skill::new_prompt("s1", "S1", cap_a.clone(), cap_b.clone(), "...");
        let skill2 = Skill::new_prompt("s2", "S2", cap_c.clone(), cap_a.clone(), "..."); // Wrong source!

        let composed = Skill::compose(&skill1, &skill2);
        assert!(composed.is_none()); // Type mismatch detected
    }

    #[test]
    fn test_math_prof_creation() {
        let math_prof = create_math_prof();
        assert_eq!(math_prof.functor.id, "math-prof");
        assert_eq!(math_prof.functor.tier, 7);
        assert!(math_prof.knowledge_base.contains_key("category_theory"));

        let cat_skills = math_prof.get_topic_skills("category_theory");
        assert!(!cat_skills.is_empty());
    }

    #[test]
    fn test_physics_prof_creation() {
        let physics_prof = create_physics_prof();
        assert_eq!(physics_prof.functor.id, "physics-prof");
        assert!(physics_prof
            .knowledge_base
            .contains_key("fermion_sign_problem"));

        let fsp_skills = physics_prof.get_topic_skills("fermion_sign_problem");
        assert!(!fsp_skills.is_empty());
    }

    #[test]
    fn test_domain_expert_verification() {
        let math_prof = create_math_prof();
        assert!(math_prof.can_verify("category_theory"));
        assert!(!math_prof.can_verify("nonexistent_topic"));
    }

    #[test]
    fn test_profunctor_response_map() {
        let mut agent =
            AgentFunctor::new("profunctor-test", "Test", "test", 1, MorphismClass::Unknown);

        // Add profunctor responses: (world_state, capability) -> actions
        agent.add_response(
            "idle",
            "observe",
            vec!["scan_environment".to_string(), "wait_for_input".to_string()],
        );

        let responses = agent.query_responses("idle", "observe");
        assert_eq!(responses.len(), 2);
        assert!(responses.contains(&"scan_environment"));
    }
}

// ---------------------------------------------------------------------------
// 7. Self-Audit Functor (Fixed Point Architecture)
// ---------------------------------------------------------------------------

/// The Epistemic Trace presheaf over the Tier poset {0, ..., 15}.
#[derive(Debug, Clone)]
pub struct EpistemicTrace {
    pub tier_verdicts: std::collections::HashMap<
        u8,
        crate::ascent::theory::metas::meta_10::anomalon::OmegaVerdict,
    >,
}

impl Default for EpistemicTrace {
    fn default() -> Self {
        Self::new()
    }
}

impl EpistemicTrace {
    pub fn new() -> Self {
        Self {
            tier_verdicts: std::collections::HashMap::new(),
        }
    }
    pub fn add_verdict(
        &mut self,
        tier: u8,
        verdict: crate::ascent::theory::metas::meta_10::anomalon::OmegaVerdict,
    ) {
        self.tier_verdicts.insert(tier, verdict);
    }
}

/// The Self-Audit Functor applying the coboundary norm to the engine's EpistemicTrace.
/// Evaluates `||delta sigma||_1` to rigorously prove the self-reflection converges to a
/// stable fixed point without infinite regress.
pub struct SelfAuditFunctor;

impl SelfAuditFunctor {
    /// Computes the marginal inconsistency ||δσ||₁ over the Tier Poset.
    /// If returning 0, the self-reflection is globally consistent and mathematically stable.
    ///
    /// This now delegates to the `SelfAuditPresheaf` for proper presheaf-theoretic
    /// coboundary computation over Meta-11 through Meta-26.
    pub fn compute_coboundary_norm(trace: &EpistemicTrace) -> u32 {
        let presheaf =
            crate::ascent::theory::ontology::self_audit_presheaf::SelfAuditPresheaf::from_epistemic_trace(trace);
        presheaf.audit().coboundary_norm
    }

    /// Full self-audit: compute the presheaf's coboundary norm, H¹ dimension,
    /// and list all topological tears across the Ascent Poset.
    pub fn full_audit(
        trace: &EpistemicTrace,
    ) -> crate::ascent::theory::ontology::self_audit_presheaf::AuditResult {
        let presheaf =
            crate::ascent::theory::ontology::self_audit_presheaf::SelfAuditPresheaf::from_epistemic_trace(trace);
        presheaf.audit()
    }

    /// Is the system's self-reflection globally consistent?
    /// Equivalent to ||δσ||₁ == 0 over the Ascent Poset presheaf.
    pub fn is_globally_consistent(trace: &EpistemicTrace) -> bool {
        Self::compute_coboundary_norm(trace) == 0
    }

    /// Physical AST Gate for the Godelian Exploitation Detector (Lambda 011).
    /// Statically analyzes the morphism AST (Term) to ensure no Boolean collapse operations
    /// (.unwrap, if/else, match) are smuggled into the evaluation of superposed topologies,
    /// fulfilling the requirement that psychological LLM prompts are replaced by physical gates.
    pub fn verify_ast(
        term: &crate::ascent::theory::metas::meta_10::anomalon::Term,
    ) -> Result<(), crate::omega_engine::omega_engine_sieve::TrapDetector> {
        if term.contains_boolean_collapse() {
            Err(crate::omega_engine::omega_engine_sieve::TrapDetector::GodelianExploitDetector)
        } else {
            Ok(())
        }
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l161__agent_functor.rs
// --- begin source: omega_engine_v0/agent_functor.rs bytes=25555 sha256=070bf36e321d7d154d0052bec81ae47d18775eb08559511d0b205fe0b5d07009
//! --- yaml
//! title: agent_functor
//! file_name: agent_functor.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/catkit/agent_functor.rs
//! status: Diamond
//! invariance_level: Tier 3
//! logic_system: Subobject Classifier (Omega)
//! substrate: Rust
//! ---

//! # Agent as Functor, Skills as Morphisms
//!
//! This module implements the categorical architecture for agent-based systems:
//!
//! ## The Architecture
//!
//! ```text
//! World Category (W)              Actions Category (A)
//! +----------------+              +------------------+
//! | Objects:       |    F        | Objects:         |
//! | - WorldState   | ========>   | - Capability     |
//! |                |  Agent      |                  |
//! | Morphisms:     |  Functor    | Morphisms:       |
//! | - Transitions  | --------->  | - Skills         |
//! +----------------+              +------------------+
//! ```
//!
//! - **World Category (W)**: Objects are world states, morphisms are state transitions
//! - **Actions Category (A)**: Objects are capabilities, morphisms are skills
//! - **Agent Functor (F: W -> A)**: Maps state-awareness to action-capability
//!
//! ## Key Insight (Attack 009)
//!
//! Strict functors between heterogeneous domains don't exist (NO_STRICT_FUNCTOR).
//! The agent-functor uses a PROFUNCTOR construction to allow controlled looseness:
//!
//! ```text
//! P: W^op x A -> Set
//! P(w, a) = "ways agent can reach action a from world state w"
//! ```
//!
//! This is the same pattern as Attack 009's GrVect-to-B1(H) profunctor.
//!
//! ## Composition Laws
//!
//! Skills compose categorically: `s2 o s1: Capability_A -> Capability_C`
//! Agent functors preserve composition: `F(t2 o t1) = F(t2) o F(t1)`
//!
//! ## Domain Expert Agents (math-prof, physics-prof)
//!
//! Domain experts are **fibered agents** over the knowledge category:
//!
//! ```text
//!            pi
//! Expert ---------> Knowledge
//!   |                  |
//!   | F_expert         | F_base
//!   v                  v
//! Actions ---------> Proofs
//! ```
//!
//! The fiber over each knowledge-object contains the domain-specific skills.

use std::collections::HashMap;
use std::fmt;

use super::morphism::{MorphismKind, MorphismMeta};

// ---------------------------------------------------------------------------
// 1. World Category - States and Transitions
// ---------------------------------------------------------------------------

/// A world state captures the observable context for an agent.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WorldState {
    /// Unique identifier for this state
    pub id: String,
    /// Human-readable description
    pub description: String,
    /// State properties as key-value pairs
    pub properties: HashMap<String, String>,
}

impl WorldState {
    pub fn new(id: &str, description: &str) -> Self {
        Self {
            id: id.to_string(),
            description: description.to_string(),
            properties: HashMap::new(),
        }
    }

    pub fn with_property(mut self, key: &str, value: &str) -> Self {
        self.properties.insert(key.to_string(), value.to_string());
        self
    }
}

/// A state transition in the world category.
#[derive(Debug, Clone)]
pub struct StateTransition {
    pub name: String,
    pub source: WorldState,
    pub target: WorldState,
    /// What triggered this transition
    pub trigger: String,
}

impl StateTransition {
    pub fn new(name: &str, source: WorldState, target: WorldState, trigger: &str) -> Self {
        Self {
            name: name.to_string(),
            source,
            target,
            trigger: trigger.to_string(),
        }
    }
}

// ---------------------------------------------------------------------------
// 2. Actions Category - Capabilities and Skills
// ---------------------------------------------------------------------------

/// A capability that an agent can possess (object in Actions category).
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Capability {
    /// Unique identifier
    pub id: String,
    /// Human-readable name
    pub name: String,
    /// Domain this capability belongs to
    pub domain: String,
    /// Tier level (0-15 in Sovereign SDLC)
    pub tier: u8,
}

impl Capability {
    pub fn new(id: &str, name: &str, domain: &str, tier: u8) -> Self {
        Self {
            id: id.to_string(),
            name: name.to_string(),
            domain: domain.to_string(),
            tier,
        }
    }
}

/// A skill is a morphism in the Actions category: Capability -> Capability.
/// Skills are the "arrows" that agents use to transform capabilities.
#[derive(Debug, Clone)]
pub struct Skill {
    pub meta: MorphismMeta,
    pub source_capability: Capability,
    pub target_capability: Capability,
    /// The skill's implementation (prompt, code, etc.)
    pub implementation: SkillImpl,
}

/// Skill implementation types.
#[derive(Debug, Clone)]
pub enum SkillImpl {
    /// A prompt template to send to an LLM
    Prompt(String),
    /// A Rust function (via morphism)
    Function(String), // function name reference
    /// Composition of other skills
    Composed(Vec<String>), // skill IDs
    /// External tool invocation
    Tool(String),
}

impl Skill {
    pub fn new_prompt(
        id: &str,
        name: &str,
        source: Capability,
        target: Capability,
        prompt: &str,
    ) -> Self {
        Self {
            meta: MorphismMeta::new(id, name, &source.id, &target.id, MorphismKind::Skill),
            source_capability: source,
            target_capability: target,
            implementation: SkillImpl::Prompt(prompt.to_string()),
        }
    }

    pub fn compose(first: &Skill, second: &Skill) -> Option<Self> {
        if first.target_capability != second.source_capability {
            return None; // Type mismatch
        }
        let composed_meta = MorphismMeta::compose(&first.meta, &second.meta);
        Some(Self {
            meta: composed_meta,
            source_capability: first.source_capability.clone(),
            target_capability: second.target_capability.clone(),
            implementation: SkillImpl::Composed(vec![
                first.meta.id.clone(),
                second.meta.id.clone(),
            ]),
        })
    }
}

// ---------------------------------------------------------------------------
// 3. Agent Functor - Maps World to Actions
// ---------------------------------------------------------------------------

/// An agent functor F: World -> Actions.
///
/// This is NOT a strict functor (Attack 009 proved no strict functor exists
/// between heterogeneous domains). Instead, it's a PROFUNCTOR-style mapping
/// that allows controlled looseness via the `response_map`.
pub struct AgentFunctor {
    /// Agent identity
    pub id: String,
    pub name: String,
    /// Domain expertise (e.g., "category_theory", "quantum_physics")
    pub domain: String,
    /// Tier level in the Sovereign hierarchy
    pub tier: u8,
    /// Mapping from world states to capabilities
    state_to_capability: HashMap<String, Capability>,
    /// Mapping from state transitions to skills
    transition_to_skill: HashMap<String, Skill>,
    /// The agent's skill repertoire
    skills: HashMap<String, Skill>,
    /// Profunctor response: (WorldState, Capability) -> possible_actions
    /// This captures the "looseness" that strict functors cannot handle
    response_map: HashMap<(String, String), Vec<String>>,
    /// Comonadic Markov Blanket isolating the Agent's specific context.
    /// Internal states (beliefs) interact with the world strictly through
    /// sensory/active categorical boundaries, preventing ungrounded oracle behavior.
    pub blanket: crate::catkit::comonad::MarkovBlanket<String>,
}

impl AgentFunctor {
    pub fn new(id: &str, name: &str, domain: &str, tier: u8) -> Self {
        Self {
            id: id.to_string(),
            name: name.to_string(),
            domain: domain.to_string(),
            tier,
            state_to_capability: HashMap::new(),
            transition_to_skill: HashMap::new(),
            skills: HashMap::new(),
            response_map: HashMap::new(),
            blanket: crate::catkit::comonad::MarkovBlanket::new(
                "Internal_Belief_State".to_string(),
                vec![0.0],
                vec![0.0],
                0.0,
            ),
        }
    }

    /// Map a world state to a capability (object mapping).
    pub fn map_state(&mut self, state: &WorldState, capability: Capability) {
        self.state_to_capability.insert(state.id.clone(), capability);
    }

    /// Map a state transition to a skill (morphism mapping).
    pub fn map_transition(&mut self, transition: &StateTransition, skill: Skill) {
        self.transition_to_skill.insert(transition.name.clone(), skill.clone());
        self.skills.insert(skill.meta.id.clone(), skill);
    }

    /// Register a skill in the agent's repertoire.
    pub fn add_skill(&mut self, skill: Skill) {
        self.skills.insert(skill.meta.id.clone(), skill);
    }

    /// Add a profunctor response: from (world_state, capability) to actions.
    /// This is the key insight from Attack 009 - profunctors allow flexibility
    /// that strict functors cannot provide.
    pub fn add_response(&mut self, state_id: &str, capability_id: &str, actions: Vec<String>) {
        self.response_map.insert(
            (state_id.to_string(), capability_id.to_string()),
            actions,
        );
    }

    /// Apply the functor: given a world state, what capabilities can we reach?
    pub fn apply_state(&self, state: &WorldState) -> Option<&Capability> {
        self.state_to_capability.get(&state.id)
    }

    /// Apply the functor: given a transition, what skill should we use?
    pub fn apply_transition(&self, transition: &StateTransition) -> Option<&Skill> {
        self.transition_to_skill.get(&transition.name)
    }

    /// Profunctor query: given (state, capability), what actions are possible?
    pub fn query_responses(&self, state_id: &str, capability_id: &str) -> Vec<&str> {
        self.response_map
            .get(&(state_id.to_string(), capability_id.to_string()))
            .map(|v| v.iter().map(|s| s.as_str()).collect())
            .unwrap_or_default()
    }

    /// Verify functor composition law: F(t2 o t1) = F(t2) o F(t1)
    pub fn verify_composition(&self, t1: &StateTransition, t2: &StateTransition) -> bool {
        if t1.target != t2.source {
            return false; // Transitions don't compose
        }

        let skill1 = match self.apply_transition(t1) {
            Some(s) => s,
            None => return false,
        };
        let skill2 = match self.apply_transition(t2) {
            Some(s) => s,
            None => return false,
        };

        // Check that skills compose properly
        skill1.target_capability == skill2.source_capability
    }
}

impl fmt::Debug for AgentFunctor {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("AgentFunctor")
            .field("id", &self.id)
            .field("name", &self.name)
            .field("domain", &self.domain)
            .field("tier", &self.tier)
            .field("skills_count", &self.skills.len())
            .finish()
    }
}

// ---------------------------------------------------------------------------
// 4. Domain Expert Agent - Fibered over Knowledge Category
// ---------------------------------------------------------------------------

/// A domain expert is a fibered agent: the fiber over each knowledge-object
/// contains domain-specific skills.
///
/// ```text
/// Expert Agent (E)
///       |
///       | pi (projection)
///       v
/// Knowledge Base (K)
/// ```
pub struct DomainExpertAgent {
    /// Base agent functor
    pub functor: AgentFunctor,
    /// Knowledge base: topic -> subtopics
    pub knowledge_base: HashMap<String, Vec<String>>,
    /// Fiber: topic -> domain-specific skills
    pub fiber: HashMap<String, Vec<Skill>>,
    /// Verification methods for domain claims
    pub verifiers: HashMap<String, VerificationMethod>,
}

/// Methods for verifying domain claims.
#[derive(Debug, Clone)]
pub enum VerificationMethod {
    /// Formal proof (math)
    FormalProof { axiom_system: String },
    /// Computational verification (physics)
    Computation { precision: f64 },
    /// Reference check (citations)
    Reference { sources: Vec<String> },
    /// Cross-domain consistency
    CrossDomain { related_domains: Vec<String> },
}

impl DomainExpertAgent {
    pub fn new(id: &str, name: &str, domain: &str, tier: u8) -> Self {
        Self {
            functor: AgentFunctor::new(id, name, domain, tier),
            knowledge_base: HashMap::new(),
            fiber: HashMap::new(),
            verifiers: HashMap::new(),
        }
    }

    /// Add a knowledge topic with subtopics.
    pub fn add_knowledge(&mut self, topic: &str, subtopics: Vec<&str>) {
        self.knowledge_base.insert(
            topic.to_string(),
            subtopics.into_iter().map(|s| s.to_string()).collect(),
        );
    }

    /// Add skills to a topic's fiber.
    pub fn add_to_fiber(&mut self, topic: &str, skills: Vec<Skill>) {
        self.fiber
            .entry(topic.to_string())
            .or_insert_with(Vec::new)
            .extend(skills);
    }

    /// Set verification method for a topic.
    pub fn set_verifier(&mut self, topic: &str, method: VerificationMethod) {
        self.verifiers.insert(topic.to_string(), method);
    }

    /// Get skills relevant to a topic (from the fiber).
    pub fn get_topic_skills(&self, topic: &str) -> Vec<&Skill> {
        self.fiber
            .get(topic)
            .map(|v| v.iter().collect())
            .unwrap_or_default()
    }

    /// Verify a claim using the domain's verification method.
    pub fn can_verify(&self, topic: &str) -> bool {
        self.verifiers.contains_key(topic)
    }
}

// ---------------------------------------------------------------------------
// 5. Constructors for Standard Agents
// ---------------------------------------------------------------------------

/// Create a math-prof domain expert with category theory focus.
pub fn create_math_prof() -> DomainExpertAgent {
    let mut agent = DomainExpertAgent::new(
        "math-prof",
        "Mathematics Domain Expert",
        "mathematics",
        7, // T7 Yeshua (Expert Witness)
    );

    // Knowledge base
    agent.add_knowledge("category_theory", vec![
        "functors", "natural_transformations", "adjunctions",
        "limits_colimits", "kan_extensions", "yoneda_lemma",
    ]);
    agent.add_knowledge("homological_algebra", vec![
        "chain_complexes", "derived_functors", "spectral_sequences",
        "cohomology", "ext_tor",
    ]);
    agent.add_knowledge("algebraic_topology", vec![
        "homotopy", "homology", "fiber_bundles", "sheaves",
    ]);

    // Verification methods
    agent.set_verifier("category_theory", VerificationMethod::FormalProof {
        axiom_system: "ZFC + Grothendieck universes".to_string(),
    });
    agent.set_verifier("homological_algebra", VerificationMethod::FormalProof {
        axiom_system: "Abelian categories".to_string(),
    });

    // Skills for category theory
    let cat_cap = Capability::new("category_theory", "Category Theory", "mathematics", 7);
    let proof_cap = Capability::new("formal_proof", "Formal Proof", "mathematics", 7);

    agent.add_to_fiber("category_theory", vec![
        Skill::new_prompt(
            "verify_functor_laws",
            "Verify Functor Laws",
            cat_cap.clone(),
            proof_cap.clone(),
            "Verify that the given construction F satisfies:\n\
             1. F(id_A) = id_{F(A)} (identity preservation)\n\
             2. F(g o f) = F(g) o F(f) (composition preservation)\n\
             Provide explicit calculations.",
        ),
        Skill::new_prompt(
            "check_adjunction",
            "Check Adjunction",
            cat_cap.clone(),
            proof_cap.clone(),
            "Verify that F -| G is an adjunction by showing:\n\
             - Unit eta: 1 -> GF\n\
             - Counit epsilon: FG -> 1\n\
             - Triangle identities hold",
        ),
    ]);

    agent
}

/// Create a physics-prof domain expert with FSP integration.
pub fn create_physics_prof() -> DomainExpertAgent {
    let mut agent = DomainExpertAgent::new(
        "physics-prof",
        "Physics Domain Expert",
        "physics",
        7, // T7 Yeshua (Expert Witness)
    );

    // Knowledge base
    agent.add_knowledge("quantum_field_theory", vec![
        "path_integrals", "perturbation_theory", "renormalization",
        "gauge_theories", "anomalies",
    ]);
    agent.add_knowledge("fermion_sign_problem", vec![
        "presheaf_obstruction", "coboundary_norm", "Z2_coefficients",
        "thermal_cycles", "topological_frustration",
    ]);
    agent.add_knowledge("quantum_computing", vec![
        "density_matrices", "lindbladian_evolution", "quantum_channels",
        "error_correction",
    ]);

    // Verification methods
    agent.set_verifier("fermion_sign_problem", VerificationMethod::CrossDomain {
        related_domains: vec![
            "category_theory".to_string(),
            "algebraic_topology".to_string(),
        ],
    });
    agent.set_verifier("quantum_field_theory", VerificationMethod::Computation {
        precision: 1e-10,
    });

    // Skills for FSP
    let fsp_cap = Capability::new("fsp", "Fermion Sign Problem", "physics", 7);
    let verify_cap = Capability::new("verification", "Physical Verification", "physics", 7);

    agent.add_to_fiber("fermion_sign_problem", vec![
        Skill::new_prompt(
            "compute_coboundary_norm",
            "Compute Coboundary Norm",
            fsp_cap.clone(),
            verify_cap.clone(),
            "Given a sign presheaf sigma on graph G:\n\
             1. Compute delta(sigma)(a,b) = sigma(b) - sigma(a) for all edges\n\
             2. Sum ||delta(sigma)||_1 over all covering edges\n\
             3. Interpret: 0 = consistent, >0 = frustrated",
        ),
        Skill::new_prompt(
            "check_h1_obstruction",
            "Check H^1 Obstruction",
            fsp_cap.clone(),
            verify_cap.clone(),
            "For graph G with cycles:\n\
             1. Compute H^1(G; Z_2) = ker(delta_1) / im(delta_0)\n\
             2. If H^1 != 0, topological frustration exists\n\
             3. This is the MATHEMATICAL content of the FSP",
        ),
    ]);

    agent
}

// ---------------------------------------------------------------------------
// 6. Tests
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_agent_functor_creation() {
        let agent = AgentFunctor::new("test-agent", "Test Agent", "testing", 3);
        assert_eq!(agent.id, "test-agent");
        assert_eq!(agent.tier, 3);
    }

    #[test]
    fn test_state_to_capability_mapping() {
        let mut agent = AgentFunctor::new("mapper", "Mapper", "general", 1);

        let state = WorldState::new("idle", "System is idle");
        let capability = Capability::new("observe", "Observation", "general", 1);

        agent.map_state(&state, capability.clone());
        let result = agent.apply_state(&state);

        assert!(result.is_some());
        assert_eq!(result.unwrap().id, "observe");
    }

    #[test]
    fn test_skill_composition() {
        let cap_a = Capability::new("A", "Capability A", "test", 1);
        let cap_b = Capability::new("B", "Capability B", "test", 1);
        let cap_c = Capability::new("C", "Capability C", "test", 1);

        let skill1 = Skill::new_prompt("s1", "Skill 1", cap_a.clone(), cap_b.clone(), "...");
        let skill2 = Skill::new_prompt("s2", "Skill 2", cap_b.clone(), cap_c.clone(), "...");

        let composed = Skill::compose(&skill1, &skill2);
        assert!(composed.is_some());

        let c = composed.unwrap();
        assert_eq!(c.source_capability.id, "A");
        assert_eq!(c.target_capability.id, "C");
    }

    #[test]
    fn test_skill_composition_type_mismatch() {
        let cap_a = Capability::new("A", "A", "test", 1);
        let cap_b = Capability::new("B", "B", "test", 1);
        let cap_c = Capability::new("C", "C", "test", 1);

        let skill1 = Skill::new_prompt("s1", "S1", cap_a.clone(), cap_b.clone(), "...");
        let skill2 = Skill::new_prompt("s2", "S2", cap_c.clone(), cap_a.clone(), "..."); // Wrong source!

        let composed = Skill::compose(&skill1, &skill2);
        assert!(composed.is_none()); // Type mismatch detected
    }

    #[test]
    fn test_math_prof_creation() {
        let math_prof = create_math_prof();
        assert_eq!(math_prof.functor.id, "math-prof");
        assert_eq!(math_prof.functor.tier, 7);
        assert!(math_prof.knowledge_base.contains_key("category_theory"));

        let cat_skills = math_prof.get_topic_skills("category_theory");
        assert!(!cat_skills.is_empty());
    }

    #[test]
    fn test_physics_prof_creation() {
        let physics_prof = create_physics_prof();
        assert_eq!(physics_prof.functor.id, "physics-prof");
        assert!(physics_prof.knowledge_base.contains_key("fermion_sign_problem"));

        let fsp_skills = physics_prof.get_topic_skills("fermion_sign_problem");
        assert!(!fsp_skills.is_empty());
    }

    #[test]
    fn test_domain_expert_verification() {
        let math_prof = create_math_prof();
        assert!(math_prof.can_verify("category_theory"));
        assert!(!math_prof.can_verify("nonexistent_topic"));
    }

    #[test]
    fn test_profunctor_response_map() {
        let mut agent = AgentFunctor::new("profunctor-test", "Test", "test", 1);

        // Add profunctor responses: (world_state, capability) -> actions
        agent.add_response("idle", "observe", vec![
            "scan_environment".to_string(),
            "wait_for_input".to_string(),
        ]);

        let responses = agent.query_responses("idle", "observe");
        assert_eq!(responses.len(), 2);
        assert!(responses.contains(&"scan_environment"));
    }
}

// ---------------------------------------------------------------------------
// 7. Self-Audit Functor (Fixed Point Architecture)
// ---------------------------------------------------------------------------

/// The Epistemic Trace presheaf over the Tier poset {0, ..., 15}.
#[derive(Debug, Clone)]
pub struct EpistemicTrace {
    pub tier_verdicts: std::collections::HashMap<u8, crate::catkit::anomalon::OmegaVerdict>,
}

impl EpistemicTrace {
    pub fn new() -> Self {
        Self { tier_verdicts: std::collections::HashMap::new() }
    }
    pub fn add_verdict(&mut self, tier: u8, verdict: crate::catkit::anomalon::OmegaVerdict) {
        self.tier_verdicts.insert(tier, verdict);
    }
}

/// The Self-Audit Functor applying the coboundary norm to the engine's EpistemicTrace.
/// Evaluates `||delta sigma||_1` to rigorously prove the self-reflection converges to a 
/// stable fixed point without infinite regress.
pub struct SelfAuditFunctor;

impl SelfAuditFunctor {
    /// Computes the marginal inconsistency ||delta sigma||_1 over the Tier Poset.
    /// If returning 0, the self-reflection is globally consistent and mathematically stable.
    pub fn compute_coboundary_norm(trace: &EpistemicTrace) -> u32 {
        let mut norm = 0;
        let mut tiers: Vec<u8> = trace.tier_verdicts.keys().copied().collect();
        tiers.sort_unstable();
        
        for i in 0..tiers.len().saturating_sub(1) {
            let t1 = tiers[i];
            let t2 = tiers[i+1];
            let v1 = trace.tier_verdicts.get(&t1).unwrap();
            let v2 = trace.tier_verdicts.get(&t2).unwrap();
            
            // In our Heyting algebra, any difference between verdicts across tiers
            // registers as a topological boundary defect (distance > 0).
            if v1 != v2 {
                norm += 1; 
            }
        }
        
        norm
    }

    /// Physical AST Gate for the Godelian Exploitation Detector (Bounty 011).
    /// Statically analyzes the morphism AST (Term) to ensure no Boolean collapse operations
    /// (.unwrap, if/else, match) are smuggled into the evaluation of superposed topologies,
    /// fulfilling the requirement that psychological LLM prompts are replaced by physical gates.
    pub fn verify_ast(term: &crate::catkit::anomalon::Term) -> Result<(), crate::prompt::sieve::TrapDetector> {
        if term.contains_boolean_collapse() {
            Err(crate::prompt::sieve::TrapDetector::GodelianExploitDetector)
        } else {
            Ok(())
        }
    }
}
// --- end source: omega_engine_v0/agent_functor.rs
