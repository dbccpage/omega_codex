use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub enum ForgeAction {
    Continue,
    Graduate { morphism_id: String },
    Evolve {
        morphism_id: String,
        strategy: EvolutionStrategy,
        constraints: Vec<crate::obstruction_engine::AntiMorphismConstraint>,
    },
    Kill { morphism_id: String },
    Ablate {
        morphism_id: String,
        blueprint: crate::obstruction_engine::engine::actions::ablation_blueprint::AblationBlueprint,
    },
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub enum EvolutionStrategy {
    Standard,
    ConstraintInjection,
    OrthonormalRotation,
    Refinement,
    Crossover(String),
    MCTS { node_id: String },
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub enum ConstraintType {
    ProjectOut,
    Align,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct TrapSignature {
    pub dominant_trap: crate::obstruction_engine::omega_engine_sieve::TrapDetector,
    pub frequency: f64,
    pub average_round_of_failure: f64,
    pub lineage_span: u32,
    pub cost_burden: f64,
    pub detector_profile: Vec<crate::obstruction_engine::omega_engine_sieve::TrapDetector>,
    pub evidence_samples: Vec<String>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct AntiMorphismConstraint {
    pub target_signature: TrapSignature,
    pub forbidden_topology: Vec<crate::obstruction_engine::omega_engine_topos::CohomologicalObstruction>,
    pub enforced_invariants: Vec<crate::obstruction_engine::adapters::mcts_forge::PhysicalInvariant>,
    pub round_protocol_override: Option<u32>,
    pub intent_override: Option<String>,
    pub solution_shape_override: Option<crate::obstruction_engine::adapters::mcts_forge::SolutionShape>,
    pub mandatory_outputs: Vec<String>,
    pub minimum_resource_burn: Option<crate::obstruction_engine::omega_engine_hamiltonian_antibody::ResourceCost>,
    pub additional_detectors: Vec<crate::obstruction_engine::omega_engine_sieve::TrapDetector>,
    pub target_dimension: Option<usize>,
    pub constraint_type: Option<ConstraintType>,
    pub strength: Option<f64>,
}
