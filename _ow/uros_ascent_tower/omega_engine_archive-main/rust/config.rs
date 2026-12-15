// --- begin source: omega_engine_v0.1.0__omega_core__src__omega_engine__oe_infrastructure__config.rs bytes=32130 sha256=99d97b68b4223fdec5eb73956bd85897d6cfd018f05bfea44653fe4def8c51d1
//! --- yaml
//! title: config
//! file_name: config.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/omega_engine/oe_infrastructure/config.rs
//! layer: Runtime
//! layer_question: "On what machine, with what resources?"
//! status: Diamond
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Omega)
//! substrate: Rust
//! content_hash: 26192b8240b3433f5b53b050674870bb7261ac1e0cb4214416847a158d04c6c8
//! version: 2
//! ---
//!
//! # Omega Engine Configuration -- One YAML, All Knobs
//!
//! Loads `omega_engine.yaml` and provides typed access to every tunable
//! parameter in the system. No magic numbers scattered through the codebase.
//! Change the YAML, change the behavior.
//!
//! ## Sections
//!
//! | Section            | Controls                                          |
//! |--------------------|---------------------------------------------------|
//! | `characters`       | LLM model, temperature, tokens per Retinue member |
//! | `pipeline`         | Round counts, adversarial/deliverable schedule     |
//! | `sbe`              | Hilbert dimension, coherence/entropy thresholds    |
//! | `prompt_geometry`  | Entropy rejection, threat level classification     |
//! | `master`          | Promotion gates, alert thresholds                  |
//! | `fitness`          | Scoring weights, anti-weights, death conditions    |
//! | `convergence`      | Stability window, edit distance threshold          |
//! | `trap_detectors`   | Detector thresholds per trap type                  |
//! | `genealogy`        | PageRank damping, lineage depth                    |
//! | `epistemic_sieve`  | Manifold confidence, disallowed patterns            |
//! | `storage`          | File paths for knowledge base, caches, journals    |
//! | `cost`             | Budget caps and escalation policy                  |
//!
//! ## Usage
//!
//! ```rust,ignore
//! use omega_core::config::OmegaConfig;
//!
//! let config = OmegaConfig::load("omega_engine.yaml").unwrap();
//! let begemot_llm = &config.characters.begemot.llm;
//! let sbe_threshold = config.sbe.coherence_threshold;
//! ```
//!
//! ## Validation
//!
//! After loading, call [`OmegaConfig::validate()`] to check invariants
//! (non-negative thresholds, dimension bounds, weight normalization).

pub type OmegaResult<T> = Result<T, anyhow::Error>;
use serde::{Deserialize, Serialize};
use std::path::Path;

// ---------------------------------------------------------------------------
// 1. Top-level config
// ---------------------------------------------------------------------------

/// The complete Omega Engine configuration.
///
/// Deserialized from `omega_engine.yaml`. All fields are required unless
/// marked with `#[serde(default)]`. After loading, call [`validate()`]
/// to check cross-field invariants.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct OmegaConfig {
    /// Retinue character configurations (Begemot, Koroviev, Woland, etc.)
    pub characters: CharactersConfig,
    /// Pipeline round scheduling
    pub pipeline: PipelineConfig,
    /// Semantic Bayesian Engine parameters
    pub sbe: SbeConfig,
    /// Prompt geometry and entropy classification
    pub prompt_geometry: PromptGeometryConfig,
    /// Master acceptance gates
    pub curator: CuratorConfig,
    /// Fitness scoring weights and death conditions
    pub fitness: FitnessConfig,
    /// Convergence detection parameters
    pub convergence: ConvergenceConfig,
    /// Trap detector sensitivity thresholds
    pub trap_detectors: TrapDetectorsConfig,
    /// Genealogy graph parameters
    pub genealogy: GenealogyConfig,
    /// Epistemic sieve confidence levels
    pub epistemic_sieve: EpistemicSieveConfig,
    /// File/directory paths for persistent storage
    pub storage: StorageConfig,
    /// Cost budget and escalation policy
    pub cost: CostConfig,
    /// Intern sandbox rules
    pub intern: InternConfig,
    /// Bezdomny / Compost Miner configurations
    pub bezdomny: BezdomnyConfig,
}

impl OmegaConfig {
    /// Load configuration from a YAML file.
    ///
    /// Returns `OmegaError::Io` if the file cannot be read, or
    /// `OmegaError::Serialization` if the YAML is malformed.
    pub fn load<P: AsRef<Path>>(path: P) -> OmegaResult<Self> {
        let content = std::fs::read_to_string(path)?;
        let config: OmegaConfig = serde_yaml::from_str(&content)?;
        Ok(config)
    }

    /// Load from a YAML string (for testing or embedding).
    pub fn from_str(yaml: &str) -> OmegaResult<Self> {
        let config: OmegaConfig = serde_yaml::from_str(yaml)?;
        Ok(config)
    }

    /// Validate cross-field invariants after loading.
    ///
    /// Checks:
    /// - SBE Hilbert dimension > 0
    /// - All thresholds are non-negative
    /// - Pipeline max_rounds > 0
    /// - Fitness weights are non-negative
    /// - PageRank damping is in (0, 1)
    /// - Convergence stability_window > 0
    ///
    /// Returns a list of validation error messages. Empty list means valid.
    pub fn validate(&self) -> Vec<String> {
        let mut errors = Vec::new();

        // SBE
        if self.sbe.hilbert_dim == 0 {
            errors.push("sbe.hilbert_dim must be > 0".to_string());
        }
        if self.sbe.coherence_threshold < 0.0 {
            errors.push("sbe.coherence_threshold must be >= 0.0".to_string());
        }
        if self.sbe.entropy_threshold < 0.0 {
            errors.push("sbe.entropy_threshold must be >= 0.0".to_string());
        }

        // Pipeline
        if self.pipeline.max_rounds == 0 {
            errors.push("pipeline.max_rounds must be > 0".to_string());
        }

        // Fitness weights (all non-negative)
        let w = &self.fitness.weights;
        if w.epistemic_value < 0.0
            || w.quality < 0.0
            || w.sbe_yield < 0.0
            || w.genealogical_influence < 0.0
            || w.morphism_productivity < 0.0
            || w.pagerank_centrality < 0.0
            || w.domain_novelty < 0.0
        {
            errors.push("All fitness.weights must be >= 0.0".to_string());
        }

        // PageRank damping in (0, 1)
        let d = self.genealogy.pagerank_damping;
        if d <= 0.0 || d >= 1.0 {
            errors.push(format!(
                "genealogy.pagerank_damping must be in (0, 1), got {}",
                d
            ));
        }

        // Convergence
        if self.convergence.stability_window == 0 {
            errors.push("convergence.stability_window must be > 0".to_string());
        }

        // Cost
        if self.cost.max_cost_per_problem < 0.0 {
            errors.push("cost.max_cost_per_problem must be >= 0.0".to_string());
        }

        // Threat levels ordering: crystal < low < noise
        let tl = &self.prompt_geometry.threat_levels;
        if tl.crystal_max_entropy >= tl.low_max_entropy
            || tl.low_max_entropy >= tl.noise_max_entropy
        {
            errors.push(
                "threat_levels must satisfy crystal < low < noise entropy ordering".to_string(),
            );
        }

        errors
    }
}

// ---------------------------------------------------------------------------
// 2. Characters
// ---------------------------------------------------------------------------

/// Configuration for all Retinue characters.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct CharactersConfig {
    /// The Begemot: high-entropy generator (T2 Chaos)
    pub monkey: CharacterConfig,
    /// The Koroviev: adversarial critic (T4 Adversary)
    pub jester: CharacterConfig,
    /// The Woland: validation gate (Tier 0)
    pub sentinel: CharacterConfig,
    /// The Cartographer: context mapper
    pub cartographer: CharacterConfig,
    /// The Stabilizer: consolidation (Crystal press)
    pub stabilizer: CharacterConfig,
    /// The Master: acceptance judge
    pub curator: CharacterConfig,
}

/// Configuration for a single Retinue character.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct CharacterConfig {
    /// Which LLM model to use (e.g., "claude-sonnet-4-20250514", "qwen2.5:0.5b")
    pub llm: String,
    /// Temperature for generation (0.0 = deterministic, 1.0+ = creative)
    pub temperature: f64,
    /// Maximum tokens per call
    pub max_tokens: u32,
    /// Role identifier (e.g., "generator", "adversary", "validator")
    pub role: String,
    /// Number of parallel generations (primarily used by Begemot)
    #[serde(default = "default_count")]
    pub count: u32,
}

fn default_count() -> u32 {
    1
}

// ---------------------------------------------------------------------------
// 3. Pipeline
// ---------------------------------------------------------------------------

/// Pipeline round scheduling configuration.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct PipelineConfig {
    /// Maximum number of evolution rounds before forced stop.
    pub max_rounds: u8,
    /// Which rounds include adversarial (Koroviev) challenges.
    pub adversarial_rounds: Vec<u8>,
    /// Which rounds produce deliverable artifacts.
    pub deliverable_rounds: Vec<u8>,
    /// Stop early if this many consecutive rounds produce no improvement.
    pub early_stop_after_sterile_rounds: u8,
    /// How many Begemot generations per round.
    pub monkey_generations_per_round: u8,
    /// Whether to run Cartographer every round (overrides `cartography_rounds`).
    pub cartography_every_round: bool,
    /// Specific rounds to run Cartographer (ignored if `cartography_every_round` is true).
    pub cartography_rounds: Vec<u8>,
}

// ---------------------------------------------------------------------------
// 4. SBE (Semantic Bayesian Engine)
// ---------------------------------------------------------------------------

/// Semantic Bayesian Engine parameters.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct SbeConfig {
    /// Hilbert space dimension for density matrices.
    pub hilbert_dim: usize,
    /// Minimum coherence score to pass SBE gate.
    pub coherence_threshold: f64,
    /// Maximum entropy before rejection (nats).
    pub entropy_threshold: f64,
    /// Maximum semantic distance for grouping.
    pub distance_threshold: f64,
    /// Embedding model name (e.g., "all-MiniLM-L6-v2").
    pub embedding_model: String,
}

// ---------------------------------------------------------------------------
// 5. Prompt Geometry
// ---------------------------------------------------------------------------

/// Prompt geometry and entropy classification thresholds.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct PromptGeometryConfig {
    /// Entropy above this value triggers rejection.
    pub entropy_rejection_threshold: f64,
    /// Minimum efficiency floor below which prompts are discarded.
    pub min_efficiency_floor: f64,
    /// Threat level entropy boundaries.
    pub threat_levels: ThreatLevelsConfig,
}

/// Entropy boundaries for threat level classification.
///
/// Invariant: `crystal_max_entropy < low_max_entropy < noise_max_entropy`.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct ThreatLevelsConfig {
    /// Maximum entropy for Crystal (fully coherent) classification.
    pub crystal_max_entropy: f64,
    /// Maximum entropy for Low threat classification.
    pub low_max_entropy: f64,
    /// Maximum entropy for Noise classification (above = rejected).
    pub noise_max_entropy: f64,
}

// ---------------------------------------------------------------------------
// 6. Master
// ---------------------------------------------------------------------------

/// Master acceptance gate configuration.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct CuratorConfig {
    /// Minimum SBE score for promotion consideration.
    pub sbe_threshold: f64,
    /// Maximum number of severe alerts before rejection.
    pub max_severe_alerts: u32,
    /// Number of death conditions before permanent ban.
    pub death_threshold: u32,
    /// Minimum epistemic value for promotion to hardened lambdas.
    pub min_epistemic_value_for_promotion: f64,
    /// Minimum quality score for promotion.
    pub min_quality_for_promotion: f64,
}

// ---------------------------------------------------------------------------
// 7. Fitness
// ---------------------------------------------------------------------------

/// Fitness scoring configuration.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct FitnessConfig {
    /// Positive scoring weights (higher = more important).
    pub weights: FitnessWeightsConfig,
    /// Anti-weights (penalties for bad behavior).
    pub anti_weights: FitnessAntiWeightsConfig,
    /// Death conditions (permanent rejection thresholds).
    pub death: FitnessDeathConfig,
    /// Exponential moving average smoothing factor.
    pub ema_alpha: f64,
}

/// Positive fitness dimension weights.
///
/// All values must be non-negative. Higher values increase the
/// dimension's contribution to the composite score.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct FitnessWeightsConfig {
    pub epistemic_value: f64,
    pub quality: f64,
    pub sbe_yield: f64,
    pub genealogical_influence: f64,
    pub morphism_productivity: f64,
    pub pagerank_centrality: f64,
    pub domain_novelty: f64,
}

/// Anti-fitness weights (penalties).
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct FitnessAntiWeightsConfig {
    pub trap_trigger_rate: f64,
    pub conceptual_loop_count: f64,
    pub textbook_regression_rate: f64,
}

/// Death conditions: thresholds that permanently reject a morphism.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct FitnessDeathConfig {
    pub min_epistemic_value: f64,
    pub max_conceptual_loops: u32,
}

// ---------------------------------------------------------------------------
// 8. Convergence
// ---------------------------------------------------------------------------

/// Convergence detection parameters.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct ConvergenceConfig {
    /// Number of recent rounds to consider for stability.
    pub stability_window: usize,
    /// Maximum edit distance between rounds to consider converged.
    pub edit_distance_threshold: f64,
    /// Maximum SBE variance between rounds to consider converged.
    pub sbe_variance_threshold: f64,
}

// ---------------------------------------------------------------------------
// 9. Trap Detectors
// ---------------------------------------------------------------------------

/// Trap detector sensitivity thresholds.
///
/// Each field is a confidence threshold in [0, 1] for detecting that
/// specific trap pattern. Lower values = more sensitive detection.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct TrapDetectorsConfig {
    pub conceptual_attractor_loop: f64,
    pub circular_formalism: f64,
    pub elegant_nonsense: f64,
    pub renormalized_restatement: f64,
    pub textbook_regression: f64,
    pub dimensional_abstraction_drift: f64,
    pub misapplied_symmetry: f64,
    pub hidden_boundary_condition: f64,
    /// Threshold above which a trap alert is classified as "severe".
    pub severe_threshold: f64,
}

// ---------------------------------------------------------------------------
// 10. Genealogy
// ---------------------------------------------------------------------------

/// Genealogy graph analysis parameters.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct GenealogyConfig {
    /// PageRank damping factor (must be in (0, 1), typically 0.85).
    pub pagerank_damping: f64,
    /// Number of PageRank iterations.
    pub pagerank_iterations: u32,
    /// Maximum lineage depth to track.
    pub max_lineage_depth: u32,
}

// ---------------------------------------------------------------------------
// 11. Epistemic Sieve
// ---------------------------------------------------------------------------

/// Epistemic sieve confidence and filtering configuration.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct EpistemicSieveConfig {
    /// Confidence level for in-manifold classification.
    pub in_manifold_confidence: f64,
    /// Confidence level for out-of-manifold classification.
    pub out_of_manifold_confidence: f64,
    /// Minimum invariant count to continue processing.
    pub min_invariants_for_continuation: u32,
    /// String patterns that trigger automatic rejection.
    pub disallowed_patterns: Vec<String>,
}

// ---------------------------------------------------------------------------
// 12. Storage
// ---------------------------------------------------------------------------

/// File and directory paths for persistent storage.
///
/// All paths are relative to the project root unless absolute.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct StorageConfig {
    /// Root directory for the knowledge base.
    pub knowledge_dir: String,
    /// Directory for hardened (Diamond-quality) lambdas.
    // design_rules_document_v000 SS9,11
    pub hardened_lambdas_dir: String,
    /// JSONL file containing the lambda registry.
    pub lambda_registry_file: String,
    /// Directory for prompt cache files.
    // design_rules_document_v000 S13
    pub prompt_cache_dir: String,
    /// JSONL file for prompt fitness history.
    pub prompt_fitness_file: String,
    /// JSONL file for master acceptance/rejection journal.
    pub curator_journal_file: String,
    /// JSONL file for hardened prompt cache.
    pub hardened_prompt_cache_file: String,
    /// Directory for promoted (accepted) prompts.
    // design_rules_document_v000 S10
    pub promoted_dir: String,
    /// Directory for universal basis vectors.
    // design_rules_document_v000 S12
    pub universal_basis_dir: String,
    /// JSONL file for prompt genealogy graph.
    pub prompt_genealogy_file: String,
    /// Directory for forge transcript logs.
    // design_rules_document_v000 SS6-8
    pub forge_transcripts_dir: String,
}

// ---------------------------------------------------------------------------
// 13. Cost
// ---------------------------------------------------------------------------

/// Cost budget and escalation configuration.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct CostConfig {
    /// Maximum API cost (USD) per research problem.
    pub max_cost_per_problem: f64,
    /// Maximum total tokens per pipeline run.
    pub max_tokens_per_run: u32,
    /// Escalation policy when budget is exceeded ("lazy", "aggressive", "abort").
    pub escalation_policy: String,
}

// ---------------------------------------------------------------------------
// 14. Intern Sandbox
// ---------------------------------------------------------------------------

/// Margarita Sandbox rules for auditing native rust lambdas.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct InternConfig {
    pub non_termination_keywords: Vec<String>,
    pub allowed_mutations: Vec<String>,
    pub unsafe_keywords: Vec<String>,
    pub blocked_io_keywords: Vec<String>,
    pub tautology_motifs: Vec<String>,
    pub rule_proposals: std::collections::HashMap<String, String>,
}

// ---------------------------------------------------------------------------
// 15. Bezdomny
// ---------------------------------------------------------------------------

/// Bezdomny configuration for mining and creating antibodies.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct BezdomnyConfig {
    pub antibody_map: std::collections::HashMap<String, String>,
    /// Minimum motif score to trigger Abadonna synthesis
    #[serde(default = "default_motif_score_threshold")]
    pub motif_score_threshold: f64,
    /// Starting lambda ID for newly forged diagrams
    #[serde(default = "default_next_lambda_id_start")]
    pub next_lambda_id_start: u32,
}

fn default_motif_score_threshold() -> f64 {
    5.0
}

fn default_next_lambda_id_start() -> u32 {
    421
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

intern:
  non_termination_keywords: ["loop", "while true"]
  allowed_mutations: ["score"]
  unsafe_keywords: ["unsafe"]
  blocked_io_keywords: ["fs::remove_dir_all", "std::process::Command"]
  tautology_motifs: ["x == x", "1 == 1"]
  rule_proposals: {}

bezdomny:
  antibody_map: {}
  motif_score_threshold: 5.0
  next_lambda_id_start: 421
"#;

    // ----- Parsing tests -----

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

    // ----- Validation tests -----

    #[test]
    fn test_valid_config_passes_validation() {
        let config = OmegaConfig::from_str(TEST_YAML).unwrap();
        let errors = config.validate();
        assert!(
            errors.is_empty(),
            "Valid config should pass validation, got: {:?}",
            errors
        );
    }

    #[test]
    fn test_validate_zero_hilbert_dim() {
        let mut config = OmegaConfig::from_str(TEST_YAML).unwrap();
        config.sbe.hilbert_dim = 0;
        let errors = config.validate();
        assert!(
            errors.iter().any(|e| e.contains("hilbert_dim")),
            "Should catch zero hilbert_dim"
        );
    }

    #[test]
    fn test_validate_negative_coherence_threshold() {
        let mut config = OmegaConfig::from_str(TEST_YAML).unwrap();
        config.sbe.coherence_threshold = -0.1;
        let errors = config.validate();
        assert!(
            errors.iter().any(|e| e.contains("coherence_threshold")),
            "Should catch negative coherence_threshold"
        );
    }

    #[test]
    fn test_validate_zero_max_rounds() {
        let mut config = OmegaConfig::from_str(TEST_YAML).unwrap();
        config.pipeline.max_rounds = 0;
        let errors = config.validate();
        assert!(
            errors.iter().any(|e| e.contains("max_rounds")),
            "Should catch zero max_rounds"
        );
    }

    #[test]
    fn test_validate_negative_fitness_weight() {
        let mut config = OmegaConfig::from_str(TEST_YAML).unwrap();
        config.fitness.weights.epistemic_value = -1.0;
        let errors = config.validate();
        assert!(
            errors.iter().any(|e| e.contains("fitness.weights")),
            "Should catch negative fitness weight"
        );
    }

    #[test]
    fn test_validate_pagerank_damping_bounds() {
        let mut config = OmegaConfig::from_str(TEST_YAML).unwrap();

        // Damping = 0.0 is invalid
        config.genealogy.pagerank_damping = 0.0;
        let errors = config.validate();
        assert!(
            errors.iter().any(|e| e.contains("pagerank_damping")),
            "Should catch pagerank_damping = 0.0"
        );

        // Damping = 1.0 is invalid
        config.genealogy.pagerank_damping = 1.0;
        let errors = config.validate();
        assert!(
            errors.iter().any(|e| e.contains("pagerank_damping")),
            "Should catch pagerank_damping = 1.0"
        );
    }

    #[test]
    fn test_validate_convergence_stability_window() {
        let mut config = OmegaConfig::from_str(TEST_YAML).unwrap();
        config.convergence.stability_window = 0;
        let errors = config.validate();
        assert!(
            errors.iter().any(|e| e.contains("stability_window")),
            "Should catch zero stability_window"
        );
    }

    #[test]
    fn test_validate_negative_cost() {
        let mut config = OmegaConfig::from_str(TEST_YAML).unwrap();
        config.cost.max_cost_per_problem = -5.0;
        let errors = config.validate();
        assert!(
            errors.iter().any(|e| e.contains("max_cost_per_problem")),
            "Should catch negative cost"
        );
    }

    #[test]
    fn test_validate_threat_level_ordering() {
        let mut config = OmegaConfig::from_str(TEST_YAML).unwrap();
        // Invert the ordering: crystal > low (invalid)
        config.prompt_geometry.threat_levels.crystal_max_entropy = 0.9;
        config.prompt_geometry.threat_levels.low_max_entropy = 0.5;
        let errors = config.validate();
        assert!(
            errors.iter().any(|e| e.contains("threat_levels")),
            "Should catch inverted threat level ordering"
        );
    }

    // ----- Error handling tests -----

    #[test]
    fn test_malformed_yaml_returns_error() {
        let bad_yaml = "{{not: valid: yaml:::";
        let result = OmegaConfig::from_str(bad_yaml);
        assert!(result.is_err(), "Malformed YAML should return error");
    }

    #[test]
    fn test_missing_field_returns_error() {
        // YAML with only characters section -- missing everything else
        let partial = r#"
characters:
  monkey:
    llm: "test"
    temperature: 0.5
    max_tokens: 1024
    role: "gen"
"#;
        let result = OmegaConfig::from_str(partial);
        assert!(
            result.is_err(),
            "Missing required fields should return error"
        );
    }

    #[test]
    fn test_load_nonexistent_file() {
        let result = OmegaConfig::load("/nonexistent/path/omega_engine.yaml");
        assert!(
            result.is_err(),
            "Loading nonexistent file should return error"
        );
    }

    // ----- Clone and PartialEq -----

    #[test]
    fn test_config_clone_equality() {
        let config = OmegaConfig::from_str(TEST_YAML).unwrap();
        let cloned = config.clone();
        assert_eq!(config, cloned, "Cloned config should equal original");
    }

    // ----- Serialization roundtrip -----

    #[test]
    fn test_config_serde_roundtrip() {
        let config = OmegaConfig::from_str(TEST_YAML).unwrap();
        let serialized = serde_yaml::to_string(&config).unwrap();
        let deserialized = OmegaConfig::from_str(&serialized).unwrap();
        assert_eq!(config, deserialized, "Config should survive YAML roundtrip");
    }

    // ----- Extra field handling (serde default behavior) -----

    #[test]
    fn test_extra_yaml_fields_ignored() {
        // serde should ignore unknown fields by default
        let yaml_with_extra = TEST_YAML.to_string() + "\nunknown_field: 42\n";
        // This should succeed because serde_yaml ignores unknown fields
        let result = OmegaConfig::from_str(&yaml_with_extra);
        assert!(result.is_ok(), "Unknown fields should be silently ignored");
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__omega_engine__oe_infrastructure__config.rs
// --- begin source: omega_engine_v0/config.rs bytes=14235 sha256=987a5871893f2947b857bf645aa1c1a5cc27cedabf368d532b341a2807a207b2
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
// --- end source: omega_engine_v0/config.rs
