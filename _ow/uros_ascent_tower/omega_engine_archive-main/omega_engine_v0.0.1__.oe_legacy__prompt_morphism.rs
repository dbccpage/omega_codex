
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
