//! --- yaml
//! title: config
//! file_name: config.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/config.rs
//! status: Useful
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! ---
//!
//! # Omega Engine Configuration — One YAML, All Knobs
//!
//! Loads `omega_engine.yaml` and provides typed access to every
//! tunable parameter in the system. No magic numbers scattered
//! through the codebase. Change the YAML, change the behavior.
//!
//! Usage:
//! ```rust,no_run
//! let config = OmegaConfig::load("omega_engine.yaml").unwrap();
//! let monkey_llm = &config.characters.monkey.llm;
//! let sbe_threshold = config.sbe.coherence_threshold;
//! ```

use serde::{Deserialize, Serialize};
use std::collections::HashMap;
use std::path::Path;

// ---------------------------------------------------------------------------
// 1. Top-level config
// ---------------------------------------------------------------------------

/// The complete Omega Engine configuration.
/// Deserialized from `omega_engine.yaml`.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct OmegaConfig {
    pub characters: CharactersConfig,
    pub pipeline: PipelineConfig,
    pub sbe: SbeConfig,
    pub prompt_geometry: PromptGeometryConfig,
    pub curator: CuratorConfig,
    pub fitness: FitnessConfig,
    pub convergence: ConvergenceConfig,
    pub trap_detectors: TrapDetectorsConfig,
    pub genealogy: GenealogyConfig,
    pub epistemic_sieve: EpistemicSieveConfig,
    pub storage: StorageConfig,
    pub cost: CostConfig,
}

impl OmegaConfig {
    /// Load configuration from a YAML file.
    pub fn load<P: AsRef<Path>>(path: P) -> anyhow::Result<Self> {
        let content = std::fs::read_to_string(path)?;
        let config: OmegaConfig = serde_yaml::from_str(&content)?;
        Ok(config)
    }

    /// Load from a YAML string (for testing or embedding).
    pub fn from_str(yaml: &str) -> anyhow::Result<Self> {
        let config: OmegaConfig = serde_yaml::from_str(yaml)?;
        Ok(config)
    }
}

// ---------------------------------------------------------------------------
// 2. Characters
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CharactersConfig {
    pub monkey: CharacterConfig,
    pub jester: CharacterConfig,
    pub sentinel: CharacterConfig,
    pub cartographer: CharacterConfig,
    pub stabilizer: CharacterConfig,
    pub curator: CharacterConfig,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CharacterConfig {
    /// Which LLM model to use
    pub llm: String,
    /// Temperature for generation
    pub temperature: f64,
    /// Maximum tokens per call
    pub max_tokens: u32,
    /// Role identifier
    pub role: String,
    /// Number of parallel generations (only for monkey)
    #[serde(default = "default_count")]
    pub count: u32,
}

fn default_count() -> u32 { 1 }

// ---------------------------------------------------------------------------
// 3. Pipeline
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct PipelineConfig {
    pub max_rounds: u8,
    pub adversarial_rounds: Vec<u8>,
    pub deliverable_rounds: Vec<u8>,
    pub early_stop_after_sterile_rounds: u8,
    pub monkey_generations_per_round: u8,
    pub cartography_every_round: bool,
    pub cartography_rounds: Vec<u8>,
}

// ---------------------------------------------------------------------------
// 4. SBE
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SbeConfig {
    pub hilbert_dim: usize,
    pub coherence_threshold: f64,
    pub entropy_threshold: f64,
    pub distance_threshold: f64,
    pub embedding_model: String,
}

// ---------------------------------------------------------------------------
// 5. Prompt Geometry
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct PromptGeometryConfig {
    pub entropy_rejection_threshold: f64,
    pub min_efficiency_floor: f64,
    pub threat_levels: ThreatLevelsConfig,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ThreatLevelsConfig {
    pub crystal_max_entropy: f64,
    pub low_max_entropy: f64,
    pub noise_max_entropy: f64,
}

// ---------------------------------------------------------------------------
// 6. Curator
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CuratorConfig {
    pub sbe_threshold: f64,
    pub max_severe_alerts: u32,
    pub death_threshold: u32,
    pub min_epistemic_value_for_promotion: f64,
    pub min_quality_for_promotion: f64,
}

// ---------------------------------------------------------------------------
// 7. Fitness
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct FitnessConfig {
    pub weights: FitnessWeightsConfig,
    pub anti_weights: FitnessAntiWeightsConfig,
    pub death: FitnessDeathConfig,
    pub ema_alpha: f64,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct FitnessWeightsConfig {
    pub epistemic_value: f64,
    pub quality: f64,
    pub sbe_yield: f64,
    pub genealogical_influence: f64,
    pub morphism_productivity: f64,
    pub pagerank_centrality: f64,
    pub domain_novelty: f64,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct FitnessAntiWeightsConfig {
    pub trap_trigger_rate: f64,
    pub conceptual_loop_count: f64,
    pub textbook_regression_rate: f64,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct FitnessDeathConfig {
    pub min_epistemic_value: f64,
    pub max_conceptual_loops: u32,
}

// ---------------------------------------------------------------------------
// 8. Convergence
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ConvergenceConfig {
    pub stability_window: usize,
    pub edit_distance_threshold: f64,
    pub sbe_variance_threshold: f64,
}

// ---------------------------------------------------------------------------
// 9. Trap Detectors
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct TrapDetectorsConfig {
    pub conceptual_attractor_loop: f64,
    pub circular_formalism: f64,
    pub elegant_nonsense: f64,
    pub renormalized_restatement: f64,
    pub textbook_regression: f64,
    pub dimensional_abstraction_drift: f64,
    pub misapplied_symmetry: f64,
    pub hidden_boundary_condition: f64,
    pub severe_threshold: f64,
}

// ---------------------------------------------------------------------------
// 10. Genealogy
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct GenealogyConfig {
    pub pagerank_damping: f64,
    pub pagerank_iterations: u32,
    pub max_lineage_depth: u32,
}

// ---------------------------------------------------------------------------
// 11. Epistemic Sieve
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct EpistemicSieveConfig {
    pub in_manifold_confidence: f64,
    pub out_of_manifold_confidence: f64,
    pub min_invariants_for_continuation: u32,
    pub disallowed_patterns: Vec<String>,
}

// ---------------------------------------------------------------------------
// 12. Storage
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct StorageConfig {
    pub knowledge_dir: String,
    // design_rules_document_v000 §§9,11
    pub hardened_lambdas_dir: String,
    pub lambda_registry_file: String,
    // design_rules_document_v000 §13
    pub prompt_cache_dir: String,
    pub prompt_fitness_file: String,
    pub curator_journal_file: String,
    pub hardened_prompt_cache_file: String,
    // design_rules_document_v000 §10
    pub promoted_dir: String,
    // design_rules_document_v000 §12
    pub universal_basis_dir: String,
    pub prompt_genealogy_file: String,
    // design_rules_document_v000 §§6-8
    pub forge_transcripts_dir: String,
}

// ---------------------------------------------------------------------------
// 13. Cost
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CostConfig {
    pub max_cost_per_problem: f64,
    pub max_tokens_per_run: u32,
    pub escalation_policy: String,
}

// ---------------------------------------------------------------------------
// 14. Tests
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;

    const TEST_YAML: &str = r#"
characters:
  monkey:
    llm: "test-model"
    temperature: 0.9
    max_tokens: 4096
    count: 3
    role: "generator"
  jester:
    llm: "test-model"
    temperature: 0.7
    max_tokens: 2048
    role: "adversary"
  sentinel:
    llm: "test-model"
    temperature: 0.3
    max_tokens: 2048
    role: "validator"
  cartographer:
    llm: "test-model"
    temperature: 0.2
    max_tokens: 2048
    role: "mapper"
  stabilizer:
    llm: "test-big-model"
    temperature: 0.4
    max_tokens: 8192
    role: "consolidator"
  curator:
    llm: "test-big-model"
    temperature: 0.1
    max_tokens: 1024
    role: "judge"

pipeline:
  max_rounds: 5
  adversarial_rounds: [2, 3]
  deliverable_rounds: [4, 5]
  early_stop_after_sterile_rounds: 2
  monkey_generations_per_round: 3
  cartography_every_round: false
  cartography_rounds: [1, 4]

sbe:
  hilbert_dim: 384
  coherence_threshold: 0.5
  entropy_threshold: 3.0
  distance_threshold: 2.0
  embedding_model: "all-MiniLM-L6-v2"

prompt_geometry:
  entropy_rejection_threshold: 0.8
  min_efficiency_floor: 0.1
  threat_levels:
    crystal_max_entropy: 0.3
    low_max_entropy: 0.5
    noise_max_entropy: 0.8

curator:
  sbe_threshold: 0.6
  max_severe_alerts: 0
  death_threshold: 3
  min_epistemic_value_for_promotion: 0.5
  min_quality_for_promotion: 0.5

fitness:
  weights:
    epistemic_value: 5.0
    quality: 4.0
    sbe_yield: 3.0
    genealogical_influence: 3.0
    morphism_productivity: 2.0
    pagerank_centrality: 2.0
    domain_novelty: 1.0
  anti_weights:
    trap_trigger_rate: 4.0
    conceptual_loop_count: 2.0
    textbook_regression_rate: 1.5
  death:
    min_epistemic_value: 0.05
    max_conceptual_loops: 3
  ema_alpha: 0.3

convergence:
  stability_window: 3
  edit_distance_threshold: 0.05
  sbe_variance_threshold: 0.01

trap_detectors:
  conceptual_attractor_loop: 1.0
  circular_formalism: 0.95
  elegant_nonsense: 0.9
  renormalized_restatement: 0.8
  textbook_regression: 0.7
  dimensional_abstraction_drift: 0.6
  misapplied_symmetry: 0.5
  hidden_boundary_condition: 0.4
  severe_threshold: 0.8

genealogy:
  pagerank_damping: 0.85
  pagerank_iterations: 20
  max_lineage_depth: 50

epistemic_sieve:
  in_manifold_confidence: 0.8
  out_of_manifold_confidence: 0.2
  min_invariants_for_continuation: 1
  disallowed_patterns:
    - "breakthrough"
    - "revolutionary"

storage:
  knowledge_dir: ".intelligence/.knowledge"
  hardened_lambdas_dir: ".intelligence/.knowledge/.hardened_lambdas"
  lambda_registry_file: ".intelligence/.knowledge/.hardened_lambdas/lambda_registry.jsonl"
  prompt_cache_dir: ".intelligence/.knowledge/.promoted_prompts/.prompt_cache"
  prompt_fitness_file: ".intelligence/.knowledge/.promoted_prompts/.prompt_cache/prompt_fitness.jsonl"
  curator_journal_file: ".intelligence/.knowledge/.promoted_prompts/.prompt_cache/curator_journal.jsonl"
  hardened_prompt_cache_file: ".intelligence/.knowledge/.promoted_prompts/.prompt_cache/hardened_prompt_cache.jsonl"
  promoted_dir: ".intelligence/.promoted_prompts"
  universal_basis_dir: ".intelligence/.knowledge/.universal_basis"
  prompt_genealogy_file: "prompt_genealogy.jsonl"
  forge_transcripts_dir: ".vault/.forge_transcripts"

cost:
  max_cost_per_problem: 0.50
  max_tokens_per_run: 50000
  escalation_policy: "lazy"
"#;

    #[test]
    fn test_parse_config() {
        let config = OmegaConfig::from_str(TEST_YAML).unwrap();

        assert_eq!(config.characters.monkey.llm, "test-model");
        assert_eq!(config.characters.monkey.count, 3);
        assert_eq!(config.characters.stabilizer.llm, "test-big-model");

        assert_eq!(config.pipeline.max_rounds, 5);
        assert_eq!(config.pipeline.adversarial_rounds, vec![2, 3]);

        assert_eq!(config.sbe.hilbert_dim, 384);
        assert!((config.sbe.coherence_threshold - 0.5).abs() < 1e-10);

        assert!((config.curator.sbe_threshold - 0.6).abs() < 1e-10);
        assert_eq!(config.curator.max_severe_alerts, 0);

        assert!((config.fitness.weights.epistemic_value - 5.0).abs() < 1e-10);
        assert!((config.fitness.ema_alpha - 0.3).abs() < 1e-10);

        assert!((config.trap_detectors.conceptual_attractor_loop - 1.0).abs() < 1e-10);
        assert!((config.trap_detectors.severe_threshold - 0.8).abs() < 1e-10);

        assert!((config.genealogy.pagerank_damping - 0.85).abs() < 1e-10);

        assert_eq!(config.cost.escalation_policy, "lazy");
    }

    #[test]
    fn test_character_defaults() {
        // Character without explicit count should default to 1
        let config = OmegaConfig::from_str(TEST_YAML).unwrap();
        assert_eq!(config.characters.jester.count, 1);
    }
}
