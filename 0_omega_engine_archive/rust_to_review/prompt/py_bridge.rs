//! --- yaml
//! title: py_bridge
//! file_name: py_bridge.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/prompt/py_bridge.rs
//! status: Goo
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! ---
//! # PyO3 Bridge for the Prompt Module
//!
//! This module wraps the pure-Rust prompt types with `#[pyclass]` and
//! `#[pymethods]` so Python can drive the rewrite pipeline.
//!
//! Design decision: we use JSON-based serde at the Python boundary
//! rather than adding `#[pyclass]` to every domain type. This keeps
//! the domain types pure (no PyO3 dependency) and gives Python maximum
//! flexibility to inspect/serialize/log everything.
//!
//! ## Exposed to Python:
//!
//! - `PyPromptMorphism` — create, evolve, query prompt morphisms
//! - `PyEpistemicSieve` — run the bounded rounds protocol
//! - `PyFitnessVector` — multi-dimensional fitness scoring
//! - `PyCurator` — binary accept/reject verdicts
//! - `PyPromptForge` — the full rewrite loop engine
//! - Helper functions for creating morphisms, scoring, etc.
//!
//! ## P4 Bridge hardening (FSP Round 001)
//! - P4.1: `PyQuantumMetrics::validate()` rejects all-zero metrics at boundary.
//! - P4.3 (future): Complex amplitude serialization at boundary — phase preserved;
//!   currently only f64 purity/entropy cross; add Complex64 when Python needs phase.

use pyo3::prelude::*;
use pyo3::exceptions::PyValueError;
use serde::{Serialize, Deserialize};
use std::path::PathBuf;

use super::morphism::PromptMorphism;
use super::sieve::{EpistemicSieve, RoundResult, TrapDetector};
use super::fitness::{FitnessVector, FitnessObservation};
use super::genealogy::{MorphismOutcome, PromptGenealogy};
use super::curator::Curator;
use super::forge::PromptForge;
use super::physics::{PhysicsDomain, SolutionShape};
use super::trace::AntiMorphismConstraint;
use crate::quantum::DensityMatrix;

// ---------------------------------------------------------------------------
// 0. Quantum Metrics — Exposed Physics
// ---------------------------------------------------------------------------

#[pyclass(name = "QuantumMetrics")]
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct PyQuantumMetrics {
    #[pyo3(get)]
    pub purity: f64,
    #[pyo3(get)]
    pub entropy: f64,
}

#[pymethods]
impl PyQuantumMetrics {
    /// Reject all-zero metrics: likely missing data, not a valid measurement.
    fn validate(&self) -> PyResult<()> {
        if self.purity == 0.0 && self.entropy == 0.0 {
            return Err(PyValueError::new_err(
                "All quantum metrics are zero — likely missing data, not valid measurement",
            ));
        }
        Ok(())
    }

    fn __repr__(&self) -> String {
        format!("QuantumMetrics(purity={:.4}, entropy={:.4})", self.purity, self.entropy)
    }
    
    #[getter]
    fn is_coherent(&self) -> bool {
        self.purity > 0.8
    }
}

/// A prompt morphism exposed to Python.
///
/// Create with `PyPromptMorphism.seed(...)`, evolve with `.evolve(...)`,
/// query with `.to_json()`, `.survival_rate()`, etc.
#[pyclass(name = "PromptMorphism")]
#[derive(Clone)]
pub struct PyPromptMorphism {
    inner: PromptMorphism,
}

#[pymethods]
impl PyPromptMorphism {
    /// Create a new seed morphism (generation 0).
    ///
    /// Args:
    ///     id: Unique identifier for this morphism
    ///     name: Human-readable name
    ///     domain_json: JSON string for PhysicsDomain (e.g. '"Unknown"' or '{"QuantumFieldTheory":{"subfield":"Perturbative"}}')
    ///     shape_json: JSON string for SolutionShape (e.g. '"SymbolicDerivation"')
    #[new]
    fn new(id: &str, name: &str, domain_json: &str, shape_json: &str) -> PyResult<Self> {
        let domain: PhysicsDomain = serde_json::from_str(domain_json)
            .map_err(|e| PyValueError::new_err(format!("Invalid domain JSON: {}", e)))?;
        let shape: SolutionShape = serde_json::from_str(shape_json)
            .map_err(|e| PyValueError::new_err(format!("Invalid shape JSON: {}", e)))?;

        Ok(Self {
            inner: PromptMorphism::seed(id, name, domain, shape),
        })
    }

    /// Create a child morphism (next generation, inheriting lineage).
    fn evolve(&self, new_id: &str, new_name: &str) -> Self {
        Self {
            inner: self.inner.evolve(new_id, new_name, Vec::new()),
        }
    }

    /// Serialize the full morphism to JSON.
    fn to_json(&self) -> PyResult<String> {
        serde_json::to_string_pretty(&self.inner)
            .map_err(|e| PyValueError::new_err(e.to_string()))
    }

    /// Get the morphism ID.
    #[getter]
    fn id(&self) -> String {
        self.inner.meta.id.clone()
    }

    /// Get the morphism name.
    #[getter]
    fn name(&self) -> String {
        self.inner.meta.name.clone()
    }

    /// Get the generation number.
    #[getter]
    fn generation(&self) -> u32 {
        self.inner.generation
    }

    /// Get the parent ID (None for seed morphisms).
    #[getter]
    fn parent_id(&self) -> Option<String> {
        self.inner.parent_id.clone()
    }

    /// Get the full lineage chain.
    #[getter]
    fn lineage(&self) -> Vec<String> {
        self.inner.lineage.clone()
    }

    /// Get the domain as JSON.
    #[getter]
    fn domain_json(&self) -> PyResult<String> {
        serde_json::to_string(&self.inner.domain)
            .map_err(|e| PyValueError::new_err(e.to_string()))
    }

    /// Survival rate: approval / (approval + rejection). None if no verdicts.
    fn survival_rate(&self) -> Option<f64> {
        self.inner.survival_rate()
    }

    /// Average SBE score across all uses.
    fn mean_sbe_score(&self) -> Option<f64> {
        self.inner.mean_sbe_score()
    }

    /// Number of curator approvals.
    #[getter]
    fn survival_count(&self) -> u32 {
        self.inner.survival_count
    }

    /// Number of curator rejections.
    #[getter]
    fn rejection_count(&self) -> u32 {
        self.inner.rejection_count
    }

    /// Number of trap alert triggers.
    #[getter]
    fn trap_alert_count(&self) -> u32 {
        self.inner.trap_alert_count
    }

    /// SBE score history.
    #[getter]
    fn sbe_history(&self) -> Vec<f64> {
        self.inner.sbe_history.clone()
    }

    /// Get the active antibodies as JSON.
    #[getter]
    fn active_antibodies_json(&self) -> PyResult<String> {
        serde_json::to_string_pretty(&self.inner.active_antibodies)
            .map_err(|e| PyValueError::new_err(e.to_string()))
    }

    /// Get the round protocol max rounds.
    #[getter]
    fn max_rounds(&self) -> u8 {
        self.inner.round_protocol.max_rounds
    }

    fn __repr__(&self) -> String {
        format!(
            "PromptMorphism(id='{}', gen={}, domain={}, survival={:?})",
            self.inner.meta.id,
            self.inner.generation,
            self.inner.domain.source_object(),
            self.inner.survival_rate(),
        )
    }
}

// ---------------------------------------------------------------------------
// 2. PyEpistemicSieve — Python-facing epistemic sieve
// ---------------------------------------------------------------------------

/// The Epistemic Sieve: the anti-bullshit engine exposed to Python.
///
/// Create with `PyEpistemicSieve(domain_json)`, feed round results
/// with `.record_round(...)`, check `.must_terminate()`, get `.verdict()`.
#[pyclass(name = "EpistemicSieve")]
pub struct PyEpistemicSieve {
    inner: EpistemicSieve,
}

#[pymethods]
impl PyEpistemicSieve {
    /// Create a new sieve for a given domain.
    #[new]
    fn new(domain_json: &str) -> PyResult<Self> {
        let domain: PhysicsDomain = serde_json::from_str(domain_json)
            .map_err(|e| PyValueError::new_err(format!("Invalid domain JSON: {}", e)))?;
        Ok(Self {
            inner: EpistemicSieve::new(&domain),
        })
    }

    /// Record a round result (from JSON).
    fn record_round(&mut self, result_json: &str) -> PyResult<()> {
        let result: RoundResult = serde_json::from_str(result_json)
            .map_err(|e| PyValueError::new_err(format!("Invalid round result JSON: {}", e)))?;
        self.inner.record_round(result);
        Ok(())
    }

    /// Check if the sieve mandates termination.
    fn must_terminate(&self) -> bool {
        self.inner.must_terminate()
    }

    /// Whether a conceptual attractor loop is detected.
    fn detect_conceptual_loop(&self) -> bool {
        self.inner.detect_conceptual_loop()
    }

    /// Get the current manifold confidence [0.0, 1.0].
    #[getter]
    fn manifold_confidence(&self) -> f64 {
        self.inner.manifold_confidence
    }

    /// Get the current round count.
    #[getter]
    fn current_round(&self) -> usize {
        self.inner.round_results.len()
    }

    /// Compute the final verdict as JSON.
    fn verdict_json(&self) -> PyResult<String> {
        let verdict = self.inner.verdict();
        serde_json::to_string_pretty(&verdict)
            .map_err(|e| PyValueError::new_err(e.to_string()))
    }

    /// Attach a morphism's constraints to the sieve.
    ///
    /// This is crucial for Phase 10 enforcement: the Sieve must know *which*
    /// anti-morphisms are active for this specific generation.
    fn attach_morphism(&mut self, morphism: &PyPromptMorphism) {
        self.inner.constraints = morphism.inner.active_antibodies.clone();
    }

    fn __repr__(&self) -> String {
        format!(
            "EpistemicSieve(rounds={}, terminate={}, confidence={:.2})",
            self.inner.round_results.len(),
            self.inner.must_terminate(),
            self.inner.manifold_confidence,
        )
    }
}

// ---------------------------------------------------------------------------
// 3. PyFitnessVector — Python-facing fitness scoring
// ---------------------------------------------------------------------------

/// Multi-dimensional fitness vector exposed to Python.
#[pyclass(name = "FitnessVector")]
#[derive(Clone)]
pub struct PyFitnessVector {
    inner: FitnessVector,
}

#[pymethods]
impl PyFitnessVector {
    /// Create a default (zero) fitness vector.
    #[new]
    fn new() -> Self {
        Self {
            inner: FitnessVector::default(),
        }
    }

    /// Create from JSON.
    #[staticmethod]
    fn from_json(json: &str) -> PyResult<Self> {
        let inner: FitnessVector = serde_json::from_str(json)
            .map_err(|e| PyValueError::new_err(format!("Invalid fitness JSON: {}", e)))?;
        Ok(Self { inner })
    }

    /// Serialize to JSON.
    fn to_json(&self) -> PyResult<String> {
        serde_json::to_string_pretty(&self.inner)
            .map_err(|e| PyValueError::new_err(e.to_string()))
    }

    /// Compute composite fitness score.
    fn composite_score(&self) -> f64 {
        self.inner.composite_score()
    }

    /// Whether the morphism is "alive" (fit enough to survive).
    fn is_alive(&self) -> bool {
        self.inner.is_alive()
    }

    /// Update with a new observation (from JSON).
    fn update(&mut self, observation_json: &str) -> PyResult<()> {
        let obs: FitnessObservation = serde_json::from_str(observation_json)
            .map_err(|e| PyValueError::new_err(format!("Invalid observation JSON: {}", e)))?;
        self.inner.update(&obs);
        Ok(())
    }

    // -- Individual dimension getters --

    #[getter]
    fn epistemic_value(&self) -> f64 { self.inner.epistemic_value }
    #[getter]
    fn sbe_yield(&self) -> f64 { self.inner.sbe_yield }
    #[getter]
    fn quality(&self) -> f64 { self.inner.quality }
    #[getter]
    fn domain_novelty(&self) -> f64 { self.inner.domain_novelty }
    #[getter]
    fn pagerank_centrality(&self) -> f64 { self.inner.pagerank_centrality }
    #[getter]
    fn trap_trigger_rate(&self) -> f64 { self.inner.trap_trigger_rate }
    #[getter]
    fn conceptual_loop_count(&self) -> u32 { self.inner.conceptual_loop_count }

    fn __repr__(&self) -> String {
        format!(
            "FitnessVector(score={:.3}, alive={}, epistemic={:.3}, quality={:.3})",
            self.inner.composite_score(),
            self.inner.is_alive(),
            self.inner.epistemic_value,
            self.inner.quality,
        )
    }
}

// ---------------------------------------------------------------------------
// 4. PyCurator — Python-facing curator
// ---------------------------------------------------------------------------

/// The harsh acceptance gate exposed to Python.
#[pyclass(name = "Curator")]
pub struct PyCurator {
    inner: Curator,
}

#[pymethods]
impl PyCurator {
    /// Create a curator with default thresholds.
    #[new]
    fn new() -> Self {
        Self {
            inner: Curator::default(),
        }
    }

    /// Set the SBE threshold.
    #[setter]
    fn set_sbe_threshold(&mut self, val: f64) {
        self.inner.sbe_threshold = val;
    }

    /// Get the SBE threshold.
    #[getter]
    fn sbe_threshold(&self) -> f64 {
        self.inner.sbe_threshold
    }

    /// Judge an outcome. Returns verdict as JSON.
    ///
    /// Args:
    ///     outcome_json: MorphismOutcome as JSON
    ///     fitness_json: FitnessVector as JSON
    ///     consecutive_rejections: number of consecutive prior rejections
    fn judge(
        &self,
        outcome_json: &str,
        fitness_json: &str,
        consecutive_rejections: u32,
    ) -> PyResult<String> {
        let outcome: MorphismOutcome = serde_json::from_str(outcome_json)
            .map_err(|e| PyValueError::new_err(format!("Invalid outcome JSON: {}", e)))?;
        let fitness: FitnessVector = serde_json::from_str(fitness_json)
            .map_err(|e| PyValueError::new_err(format!("Invalid fitness JSON: {}", e)))?;

        let verdict = self.inner.judge(&outcome, &fitness, consecutive_rejections);
        serde_json::to_string_pretty(&verdict)
            .map_err(|e| PyValueError::new_err(e.to_string()))
    }

    fn __repr__(&self) -> String {
        format!(
            "Curator(sbe_threshold={:.3}, death_threshold={})",
            self.inner.sbe_threshold,
            self.inner.death_threshold,
        )
    }
}

// ---------------------------------------------------------------------------
// 5. PyPromptForge — Python-facing rewrite engine
// ---------------------------------------------------------------------------

/// The PromptForge: the full rewrite loop engine exposed to Python.
///
/// Create with `PyPromptForge(store_path)`, add seeds, observe outcomes,
/// and let the forge evolve, graduate, or kill morphisms.
#[pyclass(name = "PromptForge")]
pub struct PyPromptForge {
    inner: PromptForge,
}

#[pymethods]
impl PyPromptForge {
    /// Create a new forge.
    ///
    /// Args:
    ///     store_path: Path to the JSONL genealogy store directory
    #[new]
    fn new(store_path: &str) -> Self {
        let genealogy = PromptGenealogy::new(PathBuf::from(store_path));
        Self {
            inner: PromptForge::new(genealogy),
        }
    }

    /// Add a seed morphism to the forge.
    fn add_seed(&mut self, morphism: &PyPromptMorphism) {
        self.inner.add_seed(morphism.inner.clone());
    }

    /// Select the best morphism for a domain. Returns JSON or None.
    fn select_morphism(&self, domain_json: &str) -> PyResult<Option<String>> {
        let domain: PhysicsDomain = serde_json::from_str(domain_json)
            .map_err(|e| PyValueError::new_err(format!("Invalid domain JSON: {}", e)))?;

        match self.inner.select_morphism(&domain) {
            Some(m) => {
                let json = serde_json::to_string_pretty(m)
                    .map_err(|e| PyValueError::new_err(e.to_string()))?;
                Ok(Some(json))
            }
            None => Ok(None),
        }
    }

    /// Observe an execution outcome. Returns the ForgeAction as JSON.
    ///
    /// The forge will:
    /// 1. Record the outcome in genealogy
    /// 2. Update morphism fitness
    /// 3. Run the curator
    /// 4. Return one of: Continue, Graduate, Evolve, Kill
    fn observe_outcome(&mut self, morphism_id: &str, outcome_json: &str) -> PyResult<String> {
        let outcome: MorphismOutcome = serde_json::from_str(outcome_json)
            .map_err(|e| PyValueError::new_err(format!("Invalid outcome JSON: {}", e)))?;

        let action = self.inner.observe_outcome(morphism_id, outcome);
        serde_json::to_string_pretty(&action)
            .map_err(|e| PyValueError::new_err(e.to_string()))
    }

    /// Evolve a morphism to a new generation. Returns the new child ID.
    fn evolve(&mut self, morphism_id: &str) -> Option<String> {
        self.inner.evolve(morphism_id, Vec::new())
    }

    /// Kill a morphism (remove from active pool).
    fn kill(&mut self, morphism_id: &str) {
        self.inner.kill(morphism_id);
    }

    /// Number of active morphisms.
    #[getter]
    fn active_count(&self) -> usize {
        self.inner.active_count()
    }

    /// Number of registered skills (hardened logic from curator).
    #[getter]
    fn registry_count(&self) -> usize {
        self.inner.registry.len()
    }

    /// Recompute PageRank across the genealogy.
    fn recompute_rankings(&mut self) {
        self.inner.recompute_rankings();
    }

    /// Get all active morphism IDs.
    fn active_ids(&self) -> Vec<String> {
        self.inner.morphisms.keys().cloned().collect()
    }

    /// Get a morphism by ID as JSON. Returns None if not found.
    fn get_morphism_json(&self, morphism_id: &str) -> PyResult<Option<String>> {
        match self.inner.morphisms.get(morphism_id) {
            Some(m) => {
                let json = serde_json::to_string_pretty(m)
                    .map_err(|e| PyValueError::new_err(e.to_string()))?;
                Ok(Some(json))
            }
            None => Ok(None),
        }
    }

    /// Initialize QUIP state (if missing) and measure. Caches the realization
    /// so that `observe_outcome` evolves the *same* sample sent to the LLM.
    /// Call after `select_morphism` and before LLM execution.
    fn prepare_quip_measurement(&mut self, morphism_id: &str) {
        self.inner.prepare_quip_measurement(morphism_id);
    }

    /// Render a prompt from the cached QUIP realization, falling back to
    /// canonical_content when no QUIP state exists.
    fn render_prompt(&self, morphism_id: &str) -> Option<String> {
        self.inner.render_prompt(morphism_id)
    }

    fn get_anti_morphism_constraint_prompt(&self, morphism_id: &str) -> String {
        match self.inner.morphisms.get(morphism_id) {
            Some(m) => self.inner.anti_morphism_constraint_prompt_text(m),
            None => String::new(),
        }
    }

    fn __repr__(&self) -> String {
        format!("PromptForge(active={})", self.inner.active_count())
    }
}

// ---------------------------------------------------------------------------
// 6. Standalone helper functions
// ---------------------------------------------------------------------------

/// Create a PromptMorphism seed from JSON domain and shape specifications.
/// Returns the full morphism as JSON.
#[pyfunction]
pub fn create_prompt_morphism(
    id: &str,
    name: &str,
    domain_json: &str,
    shape_json: &str,
) -> PyResult<String> {
    let domain: PhysicsDomain = serde_json::from_str(domain_json)
        .map_err(|e| PyValueError::new_err(format!("Invalid domain JSON: {}", e)))?;
    let shape: SolutionShape = serde_json::from_str(shape_json)
        .map_err(|e| PyValueError::new_err(format!("Invalid shape JSON: {}", e)))?;

    let morphism = PromptMorphism::seed(id, name, domain, shape);
    serde_json::to_string_pretty(&morphism)
        .map_err(|e| PyValueError::new_err(e.to_string()))
}

/// Score a FitnessVector from JSON. Returns composite score.
#[pyfunction]
pub fn score_fitness(fitness_json: &str) -> PyResult<f64> {
    let fitness: FitnessVector = serde_json::from_str(fitness_json)
        .map_err(|e| PyValueError::new_err(format!("Invalid fitness JSON: {}", e)))?;
    Ok(fitness.composite_score())
}

/// List all trap detector names.
#[pyfunction]
pub fn list_trap_detectors() -> Vec<String> {
    TrapDetector::all()
        .into_iter()
        .map(|t| format!("{:?}", t))
        .collect()
}

/// List epistemic priority ordering (highest first).
#[pyfunction]
pub fn epistemic_priority_order() -> Vec<String> {
    vec![
        "Truth (5)".into(),
        "Testability (4)".into(),
        "InvariantConsistency (3)".into(),
        "Clarity (2)".into(),
        "Fluency (1)".into(),
    ]
}

// ---------------------------------------------------------------------------
// 7. Module registration helper
// ---------------------------------------------------------------------------

/// Register all prompt PyO3 types with the module.
pub fn register(m: &Bound<'_, pyo3::types::PyModule>) -> PyResult<()> {
    // Classes
    m.add_class::<PyPromptMorphism>()?;
    m.add_class::<PyEpistemicSieve>()?;
    m.add_class::<PyFitnessVector>()?;
    m.add_class::<PyCurator>()?;
    m.add_class::<PyPromptForge>()?;
    m.add_class::<PyQuantumMetrics>()?;

    // Functions
    m.add_function(pyo3::wrap_pyfunction!(create_prompt_morphism, m)?)?;
    m.add_function(pyo3::wrap_pyfunction!(score_fitness, m)?)?;
    m.add_function(pyo3::wrap_pyfunction!(list_trap_detectors, m)?)?;
    m.add_function(pyo3::wrap_pyfunction!(epistemic_priority_order, m)?)?;
    m.add_function(pyo3::wrap_pyfunction!(compute_quantum_metrics, m)?)?;
    m.add_function(pyo3::wrap_pyfunction!(observe_trace, m)?)?;

    Ok(())
}

/// Compute quantum metrics (purity, entropy) from a list of embedding vectors.
/// This allows Python to offload the expensive physics math to Rust.
/// Call `.validate()` on the result before use if zero metrics are invalid for your path.
#[pyfunction]
pub fn compute_quantum_metrics(embeddings: Vec<Vec<f64>>) -> PyResult<PyQuantumMetrics> {
    if embeddings.is_empty() {
        return Ok(PyQuantumMetrics { purity: 0.0, entropy: 0.0 });
    }

    // Convert to what DensityMatrix expects
    let dm = DensityMatrix::from_states(&embeddings)
        .ok_or_else(|| PyValueError::new_err("Failed to construct DensityMatrix (dimension mismatch?)"))?;

    Ok(PyQuantumMetrics {
        purity: dm.purity(),
        entropy: dm.von_neumann_entropy(),
    })
}

use super::trace::EpistemicTrace;

/// Observe a full epistemic trace from Python.
///
/// This is the Phase 8 Bridge Function.
/// It receives the "How" of failure/success, not just the "What".
///
/// Current Implementation: Deserializes ensuring valid structure,
/// then logs success (Persistence to follow in Phase 9).
#[pyfunction]
pub fn observe_trace(trace_json: &str) -> PyResult<String> {
    // 1. Validate structure by deserializing into Rust native type
    let trace: EpistemicTrace = serde_json::from_str(trace_json)
        .map_err(|e| PyValueError::new_err(format!("Invalid EpistemicTrace JSON: {}", e)))?;

    // 2. (Future Phase 9) Persist to SBE / Graph Database
    
    // 3. For now, return a summary confirmation
    let round_count = trace.rounds.len();
    let phase_labels: Vec<String> = trace.rounds.iter()
        .map(|r| r.round_label.clone())
        .collect();
    
    Ok(format!(
        "Trace accepted: id={} rounds={} phases={:?}", 
        trace.morphism_id, 
        round_count,
        phase_labels
    ))
}
