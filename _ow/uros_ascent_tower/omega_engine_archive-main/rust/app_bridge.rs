// --- begin source: omega_engine_v0.1.0__omega_core__src__omega_engine__oe_adapters__python_bridge__app_bridge.rs bytes=47272 sha256=88351faa24a1a9ca3e4a7a87a6b813d2456962f3117477784b1da861f15c5571
//! --- yaml
//! title: py_bridge
//! file_name: py_bridge.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/omega_engine/oe_application/py_bridge.rs
//! layer: Runtime
//! layer_question: "On what machine, with what resources?"
//! note: >
//!   GIL management, process lifecycle, and Rust↔Python boundary. Does not
//!   know about math or composition — it knows about processes and serialization.
//!   Dissect internals later into Engine (PyPromptForge) and Pipeline stages.
//! status: Goo
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! content_hash: 6227018db0a3ae97eb3a559a2788ff676c9f9a075c6c51e91012557373690b4c
//! version: 2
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
//! - `PyMaster` — binary accept/reject verdicts
//! - `PyPromptForge` — the full rewrite loop engine
//! - Helper functions for creating morphisms, scoring, etc.
//!
//! ## P4 Bridge hardening (FSP Round 001)
//! - P4.1: `PyQuantumMetrics::validate()` rejects all-zero metrics at boundary.
//! - P4.3 (future): Complex amplitude serialization at boundary — phase preserved;
//!   currently only f64 purity/entropy cross; add Complex64 when Python needs phase.

use pyo3::exceptions::PyValueError;
use pyo3::prelude::*;
use serde::{Deserialize, Serialize};
use std::path::PathBuf;

use crate::omega_engine::omega_engine_curator::Curator;
use crate::omega_engine::omega_engine_fitness::{FitnessObservation, FitnessVector};
use crate::omega_engine::omega_engine_forge::PromptForge;
use crate::omega_engine::omega_engine_genealogy::{MorphismOutcome, PromptGenealogy};
use crate::omega_engine::omega_engine_immune::{AntiMorphism, EscapeStrategy};
use crate::omega_engine::omega_engine_morphism::PromptMorphism;
use crate::omega_engine::omega_engine_physics::{PhysicsDomain, SolutionShape};
use crate::omega_engine::omega_engine_quantum::DensityMatrix;
use crate::omega_engine::omega_engine_sieve::{EpistemicSieve, RoundResult, TrapDetector};
use crate::omega_engine::omega_engine_trace::AntiMorphismConstraint;

use std::sync::{OnceLock, RwLock};

static FORGE_SINGLETON: OnceLock<RwLock<PromptForge>> = OnceLock::new();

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
        format!(
            "QuantumMetrics(purity={:.4}, entropy={:.4})",
            self.purity, self.entropy
        )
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
    fn evolve(&self, new_id: &str, new_name: &str, constraints_json: &str) -> PyResult<Self> {
        let constraints: Vec<AntiMorphismConstraint> = serde_json::from_str(constraints_json)
            .map_err(|e| PyValueError::new_err(format!("Invalid constraints JSON: {}", e)))?;
        Ok(Self {
            inner: self.inner.evolve(new_id, new_name, constraints),
        })
    }

    /// Serialize the full morphism to JSON.
    fn to_json(&self) -> PyResult<String> {
        serde_json::to_string_pretty(&self.inner).map_err(|e| PyValueError::new_err(e.to_string()))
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
        serde_json::to_string(&self.inner.domain).map_err(|e| PyValueError::new_err(e.to_string()))
    }

    /// Survival rate: approval / (approval + rejection). None if no verdicts.
    fn survival_rate(&self) -> Option<f64> {
        self.inner.survival_rate()
    }

    /// Average SBE score across all uses.
    fn mean_sbe_score(&self) -> Option<f64> {
        self.inner.mean_sbe_score()
    }

    /// Number of master approvals.
    #[getter]
    fn survival_count(&self) -> u32 {
        self.inner.survival_count
    }

    /// Number of master rejections.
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
        serde_json::to_string_pretty(&verdict).map_err(|e| PyValueError::new_err(e.to_string()))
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
        serde_json::to_string_pretty(&self.inner).map_err(|e| PyValueError::new_err(e.to_string()))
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
    fn epistemic_value(&self) -> f64 {
        self.inner.epistemic_value
    }
    #[getter]
    fn sbe_yield(&self) -> f64 {
        self.inner.sbe_yield
    }
    #[getter]
    fn quality(&self) -> f64 {
        self.inner.quality
    }
    #[getter]
    fn domain_novelty(&self) -> f64 {
        self.inner.domain_novelty
    }
    #[getter]
    fn pagerank_centrality(&self) -> f64 {
        self.inner.pagerank_centrality
    }
    #[getter]
    fn trap_trigger_rate(&self) -> f64 {
        self.inner.trap_trigger_rate
    }
    #[getter]
    fn conceptual_loop_count(&self) -> u32 {
        self.inner.conceptual_loop_count
    }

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
// 4. PyMaster — Python-facing master
// ---------------------------------------------------------------------------

/// The harsh acceptance gate exposed to Python.
#[pyclass(name = "Curator")]
pub struct PyCurator {
    inner: Curator,
}

#[pymethods]
impl PyCurator {
    /// Create a master with default thresholds.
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
        serde_json::to_string_pretty(&verdict).map_err(|e| PyValueError::new_err(e.to_string()))
    }

    /// Evaluate Python source code and return a JSON verdict.
    ///
    /// This is the Sovereign Inversion entry point: Python delegates all
    /// mathematical evaluation to Rust. Returns a JSON object with:
    ///   - sbe_score: float
    ///   - domain: str
    ///   - verdict: "accept" | "reject"
    ///   - rationale: str
    ///
    /// Args:
    ///     source: Python source code as string
    ///     lambda_id: Identifier for the lambda being evaluated
    #[pyo3(name = "evaluate_source")]
    fn py_evaluate_source(&self, source: &str, lambda_id: &str) -> PyResult<String> {
        // Build a minimal MorphismOutcome from source analysis
        let code_lines = source
            .lines()
            .filter(|l| {
                let trimmed = l.trim();
                !trimmed.is_empty() && !trimmed.starts_with('#')
            })
            .count();

        let total_lines = source.lines().count();
        let has_functions = source.contains("def ");
        let has_imports = source.contains("import ");

        // Compute a basic SBE score (structure-based evaluation)
        let mut sbe = 0.0f64;
        // Parsability (we assume Python source is valid — Python already parsed it)
        sbe += 0.3;
        // Structure
        if has_functions {
            sbe += 0.15;
        }
        if has_imports {
            sbe += 0.05;
        }
        // Substance
        if code_lines >= 20 {
            sbe += 0.1;
        }
        if code_lines >= 50 {
            sbe += 0.05;
        }
        if code_lines >= 100 {
            sbe += 0.05;
        }
        // Quality indicators
        if source.contains("\"\"\"") || source.contains("'''") {
            sbe += 0.07;
        }
        if !source.contains("except:") {
            sbe += 0.06;
        }
        if source.contains("-> ") {
            sbe += 0.07;
        }

        sbe = sbe.min(1.0);

        let accepted = sbe >= self.inner.sbe_threshold;
        let verdict_str = if accepted { "accept" } else { "reject" };
        let rationale = if accepted {
            format!(
                "SBE {:.4} >= threshold {:.3}",
                sbe, self.inner.sbe_threshold
            )
        } else {
            format!("SBE {:.4} < threshold {:.3}", sbe, self.inner.sbe_threshold)
        };

        let result = serde_json::json!({
            "lambda_id": lambda_id,
            "sbe_score": (sbe * 10000.0).round() / 10000.0,
            "code_lines": code_lines,
            "total_lines": total_lines,
            "verdict": verdict_str,
            "rationale": rationale,
        });

        Ok(result.to_string())
    }

    fn __repr__(&self) -> String {
        format!(
            "Curator(sbe_threshold={:.3}, death_threshold={})",
            self.inner.sbe_threshold, self.inner.death_threshold,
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
pub struct PyPromptForge {}

#[pymethods]
impl PyPromptForge {
    /// Create a new forge.
    ///
    /// Args:
    ///     store_path: Path to the JSONL genealogy store directory
    #[new]
    fn new(store_path: &str) -> Self {
        FORGE_SINGLETON.get_or_init(|| {
            let genealogy = PromptGenealogy::new(PathBuf::from(store_path));
            RwLock::new(PromptForge::new(genealogy))
        });
        Self {}
    }

    /// Add a seed morphism to the forge.
    fn add_seed(&mut self, morphism: &PyPromptMorphism) {
        if let Some(lock) = FORGE_SINGLETON.get() {
            lock.write().unwrap().add_seed(morphism.inner.clone());
        }
    }

    /// Select the best morphism for a domain. Returns JSON or None.
    fn select_morphism(&self, domain_json: &str) -> PyResult<Option<String>> {
        let domain: PhysicsDomain = serde_json::from_str(domain_json)
            .map_err(|e| PyValueError::new_err(format!("Invalid domain JSON: {}", e)))?;

        let lock = FORGE_SINGLETON
            .get()
            .ok_or_else(|| PyValueError::new_err("Forge uninitialized"))?;
        match lock.read().unwrap().select_morphism(&domain) {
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
    /// 3. Run the master
    /// 4. Return one of: Continue, Graduate, Evolve, Kill
    fn observe_outcome(&mut self, morphism_id: &str, outcome_json: &str) -> PyResult<String> {
        let outcome: MorphismOutcome = serde_json::from_str(outcome_json)
            .map_err(|e| PyValueError::new_err(format!("Invalid outcome JSON: {}", e)))?;

        let lock = FORGE_SINGLETON
            .get()
            .ok_or_else(|| PyValueError::new_err("Forge uninitialized"))?;
        let action = lock.write().unwrap().observe_outcome(morphism_id, outcome);
        serde_json::to_string_pretty(&action).map_err(|e| PyValueError::new_err(e.to_string()))
    }

    /// Evolve a morphism to a new generation. Returns the new child ID.
    fn evolve(&mut self, morphism_id: &str, constraints_json: &str) -> PyResult<Option<String>> {
        let constraints: Vec<AntiMorphismConstraint> = serde_json::from_str(constraints_json)
            .map_err(|e| PyValueError::new_err(format!("Invalid constraints JSON: {}", e)))?;
        let lock = FORGE_SINGLETON
            .get()
            .ok_or_else(|| PyValueError::new_err("Forge uninitialized"))?;
        Ok(lock.write().unwrap().evolve(morphism_id, constraints))
    }

    /// Kill a morphism (remove from active pool).
    fn kill(&mut self, morphism_id: &str) {
        if let Some(lock) = FORGE_SINGLETON.get() {
            lock.write().unwrap().kill(morphism_id);
        }
    }

    /// Number of active morphisms.
    #[getter]
    fn active_count(&self) -> usize {
        FORGE_SINGLETON
            .get()
            .map(|l| l.read().unwrap().active_count())
            .unwrap_or(0)
    }

    /// Number of registered skills (hardened logic from master).
    #[getter]
    fn registry_count(&self) -> usize {
        FORGE_SINGLETON
            .get()
            .map(|l| l.read().unwrap().registry.len())
            .unwrap_or(0)
    }

    /// Recompute PageRank across the genealogy.
    fn recompute_rankings(&mut self) {
        if let Some(lock) = FORGE_SINGLETON.get() {
            lock.write().unwrap().recompute_rankings();
        }
    }

    /// Get all active morphism IDs.
    fn active_ids(&self) -> Vec<String> {
        FORGE_SINGLETON
            .get()
            .map(|l| l.read().unwrap().morphisms.keys().cloned().collect())
            .unwrap_or_default()
    }

    /// Get a morphism by ID as JSON. Returns None if not found.
    fn get_morphism_json(&self, morphism_id: &str) -> PyResult<Option<String>> {
        let lock = FORGE_SINGLETON
            .get()
            .ok_or_else(|| PyValueError::new_err("Forge uninitialized"))?;
        match lock.read().unwrap().morphisms.get(morphism_id) {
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
        if let Some(lock) = FORGE_SINGLETON.get() {
            lock.write().unwrap().prepare_quip_measurement(morphism_id);
        }
    }

    /// Render a prompt from the cached QUIP realization, falling back to
    /// canonical_content when no QUIP state exists.
    fn render_prompt(&self, morphism_id: &str) -> Option<String> {
        let lock = FORGE_SINGLETON.get()?;
        lock.read().unwrap().render_prompt(morphism_id)
    }

    fn get_anti_morphism_constraint_prompt(&self, morphism_id: &str) -> String {
        let lock = match FORGE_SINGLETON.get() {
            Some(l) => l,
            None => return String::new(),
        };
        let l = lock.read().unwrap();
        match l.morphisms.get(morphism_id) {
            Some(m) => l.anti_morphism_constraint_prompt_text(m),
            None => String::new(),
        }
    }

    /// Load anti-morphisms from a JSONL file into the forge's immune system.
    ///
    /// Each line should be a JSON object with at minimum:
    ///   - id: str
    ///   - anti_pattern: { imports: [str], functions: [str] }
    ///
    /// The anti-patterns are converted to AntiMorphism entries and registered
    /// with the forge, enabling the immune system to reject future morphisms
    /// that match known failure patterns.
    ///
    /// Args:
    ///     jsonl_path: Path to the anti_morphisms.jsonl file
    #[pyo3(name = "load_anti_morphisms")]
    fn py_load_anti_morphisms(&mut self, jsonl_path: &str) -> PyResult<usize> {
        let path = PathBuf::from(jsonl_path);
        let content = std::fs::read_to_string(&path)
            .map_err(|e| PyValueError::new_err(format!("Cannot read {}: {}", jsonl_path, e)))?;

        let lock = FORGE_SINGLETON
            .get()
            .ok_or_else(|| PyValueError::new_err("Forge uninitialized"))?;
        let mut forge = lock.write().unwrap();

        let mut loaded = 0usize;
        for line in content.lines() {
            let line = line.trim();
            if line.is_empty() {
                continue;
            }

            // Parse the Python-side anti-morphism format
            let record: serde_json::Value = serde_json::from_str(line)
                .map_err(|e| PyValueError::new_err(format!("Invalid JSON line: {}", e)))?;

            let id = record
                .get("id")
                .and_then(|v| v.as_str())
                .unwrap_or("unknown")
                .to_string();

            // Extract forbidden patterns from anti_pattern field
            let anti_pattern = record
                .get("anti_pattern")
                .cloned()
                .unwrap_or(serde_json::Value::Object(serde_json::Map::new()));
            let imports: Vec<String> = anti_pattern
                .get("imports")
                .and_then(|v| v.as_array())
                .map(|arr| {
                    arr.iter()
                        .filter_map(|v| v.as_str().map(String::from))
                        .collect()
                })
                .unwrap_or_default();
            let functions: Vec<String> = anti_pattern
                .get("functions")
                .and_then(|v| v.as_array())
                .map(|arr| {
                    arr.iter()
                        .filter_map(|v| v.as_str().map(String::from))
                        .collect()
                })
                .unwrap_or_default();

            // Build forbidden patterns set from imports + functions
            let mut forbidden: std::collections::HashSet<String> = std::collections::HashSet::new();
            for imp in &imports {
                forbidden.insert(format!("import {}", imp));
            }
            for func in &functions {
                forbidden.insert(format!("def {}", func));
            }

            if forbidden.is_empty() {
                continue;
            }

            let derived_from = record
                .get("source_domain")
                .and_then(|v| v.as_str())
                .unwrap_or("compost_miner")
                .to_string();
            let attractor_label = record
                .get("failure_category")
                .and_then(|v| v.as_str())
                .unwrap_or("unknown")
                .to_string();

            let mut anti_morphism = AntiMorphism::new(
                id.clone(),
                derived_from,
                vec![],
                attractor_label,
                EscapeStrategy::ConstraintInjection,
                0.0, // current_time — will be updated on first activation
            );
            anti_morphism.forbidden_patterns = forbidden;

            forge.register_anti_morphism(anti_morphism);
            loaded += 1;
        }

        Ok(loaded)
    }

    fn __repr__(&self) -> String {
        let count = FORGE_SINGLETON
            .get()
            .map(|l| l.read().unwrap().active_count())
            .unwrap_or(0);
        format!("PromptForge(active={})", count)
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
    serde_json::to_string_pretty(&morphism).map_err(|e| PyValueError::new_err(e.to_string()))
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

/// The Cohomology Bound Evaluator. Simulates the checking of H1 and H2 norms.
#[pyclass(name = "CechCohomologyCheck")]
#[derive(Clone, Serialize)]
pub struct PyCechCohomologyCheck {
    #[pyo3(get)]
    pub h1_tear: u32,
    #[pyo3(get)]
    pub h2_hallucination: u32,
    #[pyo3(get)]
    pub l1_norm: u32,
    #[pyo3(get)]
    pub is_valid: bool,
}

#[pymethods]
impl PyCechCohomologyCheck {
    fn __repr__(&self) -> String {
        format!(
            "CechCohomologyCheck(H1={}, H2={}, L1={}, valid={})",
            self.h1_tear, self.h2_hallucination, self.l1_norm, self.is_valid
        )
    }

    /// Evaluates the topological boundaries of a given text structure (e.g. Lean 4 theorem).
    /// H1 > 0 means Semantic Detachment / Memory Leak
    /// H2 > 0 means Missing Proof Bound / Hallucination
    /// L1 Norm == 0 means valid.
    #[staticmethod]
    fn evaluate_topology(lean_4_text: &str) -> PyResult<Self> {
        let mut h1 = 0;
        let mut h2 = 0;

        // Simulate reading H1 tear (Semantic Leak)
        if lean_4_text.contains("admit") || lean_4_text.is_empty() {
            h1 += 1;
        }

        // Simulate reading H2 bound missing (Structural Hallucination)
        if lean_4_text.contains("sorry") {
            h2 += 1;
        }

        let l1 = h1 + h2;

        Ok(Self {
            h1_tear: h1,
            h2_hallucination: h2,
            l1_norm: l1,
            is_valid: l1 == 0,
        })
    }
}

// ---------------------------------------------------------------------------
// STORY-301-006: Reasoning Graph PyO3 bridge
// ---------------------------------------------------------------------------

/// Score a ReasoningGraph via Rust L1 obstruction (CoboundaryNorm).
///
/// Accepts a JSON string produced by Python `ReasoningGraph.to_dict()` + json.dumps().
/// Deserializes into the Rust `ReasoningGraph`, calls `score_all_nodes()`, and
/// returns the scored graph as a JSON string.
///
/// This offloads the expensive L1 scoring from the Python heuristic to the
/// exact Rust implementation using `CoboundaryNorm::compute_l1_rigidity()`.
#[pyfunction]
pub fn score_reasoning_graph(graph_json: &str) -> PyResult<String> {
    use crate::omega_engine::reasoning_graph::ReasoningGraph;

    let mut graph = ReasoningGraph::from_json(graph_json)
        .map_err(|e| PyValueError::new_err(format!("Failed to parse reasoning graph: {}", e)))?;

    graph.score_all_nodes();

    Ok(graph.to_json())
}

/// Register all prompt PyO3 types with the module.
pub fn register(m: &Bound<'_, pyo3::types::PyModule>) -> PyResult<()> {
    // Classes
    m.add_class::<PyPromptMorphism>()?;
    m.add_class::<PyEpistemicSieve>()?;
    m.add_class::<PyFitnessVector>()?;
    m.add_class::<PyCurator>()?;
    m.add_class::<PyPromptForge>()?;
    m.add_class::<PyQuantumMetrics>()?;
    m.add_class::<PyCechCohomologyCheck>()?;

    // Functions
    m.add_function(pyo3::wrap_pyfunction!(create_prompt_morphism, m)?)?;
    m.add_function(pyo3::wrap_pyfunction!(score_fitness, m)?)?;
    m.add_function(pyo3::wrap_pyfunction!(list_trap_detectors, m)?)?;
    m.add_function(pyo3::wrap_pyfunction!(epistemic_priority_order, m)?)?;
    m.add_function(pyo3::wrap_pyfunction!(compute_quantum_metrics, m)?)?;
    m.add_function(pyo3::wrap_pyfunction!(observe_trace, m)?)?;
    m.add_function(pyo3::wrap_pyfunction!(analyze_epistemic_trace, m)?)?;
    m.add_function(pyo3::wrap_pyfunction!(score_reasoning_graph, m)?)?;

    Ok(())
}

/// Compute quantum metrics (purity, entropy) from a list of embedding vectors.
/// This allows Python to offload the expensive physics math to Rust.
/// Call `.validate()` on the result before use if zero metrics are invalid for your path.
#[pyfunction]
pub fn compute_quantum_metrics(embeddings: Vec<Vec<f64>>) -> PyResult<PyQuantumMetrics> {
    if embeddings.is_empty() {
        return Ok(PyQuantumMetrics {
            purity: 0.0,
            entropy: 0.0,
        });
    }

    // DoS guard: prevent excessive memory allocation
    if embeddings.len() > 4096 {
        return Err(PyValueError::new_err(format!(
            "Too many embeddings: {} exceeds maximum of 4096",
            embeddings.len()
        )));
    }
    if embeddings.iter().any(|e| e.len() > 4096) {
        return Err(PyValueError::new_err(
            "Embedding dimension exceeds maximum of 4096",
        ));
    }

    // Convert to what DensityMatrix expects
    let dm = DensityMatrix::from_states(&embeddings).ok_or_else(|| {
        PyValueError::new_err("Failed to construct DensityMatrix (dimension mismatch?)")
    })?;

    Ok(PyQuantumMetrics {
        purity: dm.purity(),
        entropy: dm.entropy_bits(), // Python API returns bits for backward compat
    })
}

use crate::omega_engine::omega_engine_trace::EpistemicTrace;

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
    let phase_labels: Vec<String> = trace.rounds.iter().map(|r| r.round_label.clone()).collect();

    Ok(format!(
        "Trace accepted: id={} rounds={} phases={:?}",
        trace.morphism_id, round_count, phase_labels
    ))
}

/// Analyze an epistemic trace to extract semantic curvature and entropy.
/// Returns a JSON string containing {"curvature": f64, "entropy": f64}.
#[pyfunction]
pub fn analyze_epistemic_trace(trace_json: &str) -> PyResult<String> {
    use crate::ascent::engine::reasoning::topological_reasoning_map::TopologicalReasoningMap;

    let trace: EpistemicTrace = serde_json::from_str(trace_json)
        .map_err(|e| PyValueError::new_err(format!("Invalid EpistemicTrace JSON: {}", e)))?;

    let map = TopologicalReasoningMap::from_trace(&trace);
    let curvature = map.semantic_curvature();
    let entropy = map.semantic_entropy();

    let result = serde_json::json!({
        "curvature": curvature,
        "entropy": entropy
    });

    Ok(result.to_string())
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_compute_quantum_metrics_dos_guard_too_many() {
        let embeddings: Vec<Vec<f64>> = (0..4097).map(|_| vec![1.0, 0.0]).collect();
        let result = compute_quantum_metrics(embeddings);
        assert!(result.is_err());
    }

    #[test]
    fn test_compute_quantum_metrics_dos_guard_dim_too_large() {
        let embeddings = vec![vec![1.0; 4097]];
        let result = compute_quantum_metrics(embeddings);
        assert!(result.is_err());
    }

    #[test]
    fn test_compute_quantum_metrics_at_boundary() {
        let embeddings = vec![vec![1.0, 0.0], vec![0.0, 1.0]];
        let result = compute_quantum_metrics(embeddings);
        assert!(result.is_ok());
    }

    #[test]
    fn test_compute_quantum_metrics_empty_returns_zero() {
        let result = compute_quantum_metrics(vec![]);
        let metrics = result.unwrap();
        assert_eq!(metrics.purity, 0.0);
        assert_eq!(metrics.entropy, 0.0);
    }

    #[test]
    fn test_list_trap_detectors_nonempty() {
        let detectors = list_trap_detectors();
        assert!(
            !detectors.is_empty(),
            "TrapDetector::all() must return at least one detector"
        );
    }

    #[test]
    fn test_epistemic_priority_order_five_levels() {
        let order = epistemic_priority_order();
        assert_eq!(order.len(), 5, "Must have exactly 5 epistemic levels");
        assert!(
            order[0].contains("Truth"),
            "First (highest) priority must be Truth"
        );
        assert!(
            order[4].contains("Fluency"),
            "Last (lowest) priority must be Fluency"
        );
    }

    #[test]
    fn test_score_fitness_invalid_json_returns_err() {
        let result = score_fitness("not-valid-json");
        assert!(result.is_err(), "Invalid JSON must return Err");
    }

    #[test]
    fn test_score_fitness_empty_object() {
        // An empty object is valid JSON but may fail fitness deserialization
        let result = score_fitness("{}");
        // We only assert it doesn't panic — Ok or Err both acceptable
        let _ = result;
    }

    #[test]
    fn test_score_fitness_valid_default() {
        let fitness = FitnessVector::default();
        let json = serde_json::to_string(&fitness).unwrap();
        let result = score_fitness(&json);
        assert!(result.is_ok());
        let score = result.unwrap();
        // Default fitness should produce a finite, non-negative score
        assert!(score.is_finite());
        assert!(score >= 0.0);
    }

    #[test]
    fn test_score_fitness_high_quality() {
        let fitness = FitnessVector {
            epistemic_value: 0.9,
            quality: 0.9,
            sbe_yield: 0.9,
            ..Default::default()
        };
        let json = serde_json::to_string(&fitness).unwrap();
        let score = score_fitness(&json).unwrap();
        assert!(
            score > 0.0,
            "High-quality fitness should have positive composite score"
        );
    }

    #[test]
    fn test_compute_quantum_metrics_single_state_is_pure() {
        // A single state should give purity = 1.0
        let embeddings = vec![vec![1.0, 0.0]];
        let result = compute_quantum_metrics(embeddings);
        assert!(result.is_ok());
        let metrics = result.unwrap();
        assert!(
            (metrics.purity - 1.0).abs() < 1e-6,
            "Single state should be pure, got purity={}",
            metrics.purity
        );
    }

    #[test]
    fn test_compute_quantum_metrics_mixed_state() {
        // Two orthogonal states should give purity < 1.0
        let embeddings = vec![vec![1.0, 0.0], vec![0.0, 1.0]];
        let result = compute_quantum_metrics(embeddings);
        assert!(result.is_ok());
        let metrics = result.unwrap();
        assert!(
            metrics.purity < 1.0,
            "Mixed state should have purity < 1.0, got {}",
            metrics.purity
        );
        assert!(
            metrics.entropy > 0.0,
            "Mixed state should have entropy > 0, got {}",
            metrics.entropy
        );
    }

    #[test]
    fn test_compute_quantum_metrics_multiple_normalized_states() {
        // Use properly normalized states (unit vectors)
        let sqrt2_inv = 1.0 / 2.0_f64.sqrt();
        let embeddings = vec![
            vec![1.0, 0.0],             // |0>
            vec![0.0, 1.0],             // |1>
            vec![sqrt2_inv, sqrt2_inv], // |+>
        ];
        let result = compute_quantum_metrics(embeddings);
        assert!(result.is_ok(), "Normalized states should succeed");
        let metrics = result.unwrap();
        assert!(metrics.purity.is_finite());
        assert!(metrics.entropy.is_finite());
        assert!(metrics.purity > 0.0, "Should have non-zero purity");
    }

    #[test]
    fn test_list_trap_detectors_contains_known_traps() {
        let detectors = list_trap_detectors();
        // Check for specific known traps
        let has_conceptual_loop = detectors
            .iter()
            .any(|d| d.contains("ConceptualAttractorLoop"));
        let has_textbook = detectors.iter().any(|d| d.contains("TextbookRegression"));
        let has_sign = detectors.iter().any(|d| d.contains("SignSmoothing"));
        assert!(
            has_conceptual_loop,
            "Should include ConceptualAttractorLoop"
        );
        assert!(has_textbook, "Should include TextbookRegression");
        assert!(has_sign, "Should include SignSmoothing detector");
    }

    #[test]
    fn test_observe_trace_valid_json() {
        use crate::omega_engine::omega_engine_genealogy::MorphismOutcome;
        use crate::omega_engine::omega_engine_sieve::EpistemicVerdict;
        use crate::omega_engine::omega_engine_trace::{
            CategoricalSignatureSnapshot, EpistemicTrace, PromptGeometrySnapshot,
        };

        let trace = EpistemicTrace {
            morphism_id: "test-trace".into(),
            problem_id: "prob-001".into(),
            generation: 0,
            timestamp: "2026-01-01T00:00:00Z".into(),
            geometry: PromptGeometrySnapshot {
                morphism_type: "Verify".into(),
                prompt_class: "Simple".into(),
                entropy: 0.0,
                coherence: 1.0,
                decidability: 1.0,
                cost: 0.0,
                novelty: 0.0,
                intent_clarity: 1.0,
                hostility: 0.0,
            },
            signature: CategoricalSignatureSnapshot {
                domain: "test".into(),
                operation: "verify".into(),
                tier: 0,
                enrichment: None,
            },
            outcome: MorphismOutcome {
                morphism_id: "test-trace".into(),
                problem_id: "prob-001".into(),
                geometry_vector: None,
                sbe_score: 1.0,
                verdict: EpistemicVerdict::Falsified {
                    reason: "test".into(),
                    primary_trap: None,
                    known_dead_ends: vec![],
                    uncertainty_statement: "none".into(),
                },
                alerts: vec![],
                rounds_used: 0,
                human_validated: false,
                timestamp: "2026-01-01T00:00:00Z".into(),
                epistemic_cost: 0.0,
                purity: 1.0,
                fidelity: 1.0,
                hilbert_bridge: None,
            },
            cognitive_state: None,
            canonical_content: None,
            rounds: vec![],
            raw_phases: vec![],
            ensemble_dynamics: None,
            failure_patterns: vec![],
            poison_phrases: vec![],
            abstraction_drift_score: 0.0,
            semantic_fingerprint: None,
        };

        let json = serde_json::to_string(&trace).unwrap();
        let result = observe_trace(&json);
        assert!(result.is_ok());
        let msg = result.unwrap();
        assert!(
            msg.contains("test-trace"),
            "Result should contain morphism_id"
        );
        assert!(msg.contains("rounds=0"), "Result should show 0 rounds");
    }

    #[test]
    fn test_observe_trace_invalid_json() {
        let result = observe_trace("not valid json");
        assert!(result.is_err(), "Invalid JSON should return error");
    }

    #[test]
    fn test_py_quantum_metrics_construction() {
        let metrics = PyQuantumMetrics {
            purity: 0.85,
            entropy: 0.42,
        };
        assert!((metrics.purity - 0.85).abs() < 1e-10);
        assert!((metrics.entropy - 0.42).abs() < 1e-10);
    }

    #[test]
    fn test_py_quantum_metrics_serialization_roundtrip() {
        let metrics = PyQuantumMetrics {
            purity: 0.75,
            entropy: 1.5,
        };
        let json = serde_json::to_string(&metrics).unwrap();
        let restored: PyQuantumMetrics = serde_json::from_str(&json).unwrap();
        assert!((restored.purity - 0.75).abs() < 1e-10);
        assert!((restored.entropy - 1.5).abs() < 1e-10);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__omega_engine__oe_adapters__python_bridge__app_bridge.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__adapters__python__app_bridge.rs bytes=34561 sha256=dd38933f1d472a944a2458c7b08fcda0f34b983e04fb39354206ebba6e6666fe
use pyo3::exceptions::PyValueError;
use pyo3::prelude::*;
use serde::{Deserialize, Serialize};
use std::path::PathBuf;
use crate::obstruction_engine::omega_engine_curator::Curator;
use crate::obstruction_engine::omega_engine_fitness::{FitnessObservation, FitnessVector};
use crate::obstruction_engine::runtime::forge::PromptForge;
use crate::obstruction_engine::omega_engine_genealogy::{MorphismOutcome, PromptGenealogy};
use crate::obstruction_engine::omega_engine_immune::{AntiMorphism, EscapeStrategy};
use crate::obstruction_engine::runtime::prompt_morphism::PromptMorphism;
use crate::obstruction_engine::adapters::mcts_forge::{PhysicsDomain, SolutionShape};
use crate::obstruction_engine::omega_engine_quantum::DensityMatrix;
use crate::obstruction_engine::omega_engine_sieve::{EpistemicSieve, RoundResult, TrapDetector};
use crate::obstruction_engine::runtime::forge::AntiMorphismConstraint;
use std::sync::{OnceLock, RwLock};
static FORGE_SINGLETON: OnceLock<RwLock<PromptForge>> = OnceLock::new();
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
    fn validate(&self) -> PyResult<()> {
        if self.purity == 0.0 && self.entropy == 0.0 {
            return Err(PyValueError::new_err(
                "All quantum metrics are zero — likely missing data, not valid measurement",
            ));
        }
        Ok(())
    }
    fn __repr__(&self) -> String {
        format!(
            "QuantumMetrics(purity={:.4}, entropy={:.4})",
            self.purity, self.entropy
        )
    }
    #[getter]
    fn is_coherent(&self) -> bool {
        self.purity > 0.8
    }
}
#[pyclass(name = "PromptMorphism")]
#[derive(Clone)]
pub struct PyPromptMorphism {
    inner: PromptMorphism,
}
#[pymethods]
impl PyPromptMorphism {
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
    fn evolve(&self, new_id: &str, new_name: &str, constraints_json: &str) -> PyResult<Self> {
        let constraints: Vec<AntiMorphismConstraint> = serde_json::from_str(constraints_json)
            .map_err(|e| PyValueError::new_err(format!("Invalid constraints JSON: {}", e)))?;
        Ok(Self {
            inner: self.inner.evolve(new_id, new_name, constraints),
        })
    }
    fn to_json(&self) -> PyResult<String> {
        serde_json::to_string_pretty(&self.inner).map_err(|e| PyValueError::new_err(e.to_string()))
    }
    #[getter]
    fn id(&self) -> String {
        self.inner.meta.id.clone()
    }
    #[getter]
    fn name(&self) -> String {
        self.inner.meta.name.clone()
    }
    #[getter]
    fn generation(&self) -> u32 {
        self.inner.generation
    }
    #[getter]
    fn parent_id(&self) -> Option<String> {
        self.inner.parent_id.clone()
    }
    #[getter]
    fn lineage(&self) -> Vec<String> {
        self.inner.lineage.clone()
    }
    #[getter]
    fn domain_json(&self) -> PyResult<String> {
        serde_json::to_string(&self.inner.domain).map_err(|e| PyValueError::new_err(e.to_string()))
    }
    fn survival_rate(&self) -> Option<f64> {
        self.inner.survival_rate()
    }
    fn mean_sbe_score(&self) -> Option<f64> {
        self.inner.mean_sbe_score()
    }
    #[getter]
    fn survival_count(&self) -> u32 {
        self.inner.survival_count
    }
    #[getter]
    fn rejection_count(&self) -> u32 {
        self.inner.rejection_count
    }
    #[getter]
    fn trap_alert_count(&self) -> u32 {
        self.inner.trap_alert_count
    }
    #[getter]
    fn sbe_history(&self) -> Vec<f64> {
        self.inner.sbe_history.clone()
    }
    #[getter]
    fn active_antibodies_json(&self) -> PyResult<String> {
        serde_json::to_string_pretty(&self.inner.active_antibodies)
            .map_err(|e| PyValueError::new_err(e.to_string()))
    }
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
#[pyclass(name = "EpistemicSieve")]
pub struct PyEpistemicSieve {
    inner: EpistemicSieve,
}
#[pymethods]
impl PyEpistemicSieve {
    #[new]
    fn new(domain_json: &str) -> PyResult<Self> {
        let domain: PhysicsDomain = serde_json::from_str(domain_json)
            .map_err(|e| PyValueError::new_err(format!("Invalid domain JSON: {}", e)))?;
        Ok(Self {
            inner: EpistemicSieve::new(&domain),
        })
    }
    fn record_round(&mut self, result_json: &str) -> PyResult<()> {
        let result: RoundResult = serde_json::from_str(result_json)
            .map_err(|e| PyValueError::new_err(format!("Invalid round result JSON: {}", e)))?;
        self.inner.record_round(result);
        Ok(())
    }
    fn must_terminate(&self) -> bool {
        self.inner.must_terminate()
    }
    fn detect_conceptual_loop(&self) -> bool {
        self.inner.detect_conceptual_loop()
    }
    #[getter]
    fn manifold_confidence(&self) -> f64 {
        self.inner.manifold_confidence
    }
    #[getter]
    fn current_round(&self) -> usize {
        self.inner.round_results.len()
    }
    fn verdict_json(&self) -> PyResult<String> {
        let verdict = self.inner.verdict();
        serde_json::to_string_pretty(&verdict).map_err(|e| PyValueError::new_err(e.to_string()))
    }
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
#[pyclass(name = "FitnessVector")]
#[derive(Clone)]
pub struct PyFitnessVector {
    inner: FitnessVector,
}
#[pymethods]
impl PyFitnessVector {
    #[new]
    fn new() -> Self {
        Self {
            inner: FitnessVector::default(),
        }
    }
    #[staticmethod]
    fn from_json(json: &str) -> PyResult<Self> {
        let inner: FitnessVector = serde_json::from_str(json)
            .map_err(|e| PyValueError::new_err(format!("Invalid fitness JSON: {}", e)))?;
        Ok(Self { inner })
    }
    fn to_json(&self) -> PyResult<String> {
        serde_json::to_string_pretty(&self.inner).map_err(|e| PyValueError::new_err(e.to_string()))
    }
    fn composite_score(&self) -> f64 {
        self.inner.composite_score()
    }
    fn is_alive(&self) -> bool {
        self.inner.is_alive()
    }
    fn update(&mut self, observation_json: &str) -> PyResult<()> {
        let obs: FitnessObservation = serde_json::from_str(observation_json)
            .map_err(|e| PyValueError::new_err(format!("Invalid observation JSON: {}", e)))?;
        self.inner.update(&obs);
        Ok(())
    }
    #[getter]
    fn epistemic_value(&self) -> f64 {
        self.inner.epistemic_value
    }
    #[getter]
    fn sbe_yield(&self) -> f64 {
        self.inner.sbe_yield
    }
    #[getter]
    fn quality(&self) -> f64 {
        self.inner.quality
    }
    #[getter]
    fn domain_novelty(&self) -> f64 {
        self.inner.domain_novelty
    }
    #[getter]
    fn pagerank_centrality(&self) -> f64 {
        self.inner.pagerank_centrality
    }
    #[getter]
    fn trap_trigger_rate(&self) -> f64 {
        self.inner.trap_trigger_rate
    }
    #[getter]
    fn conceptual_loop_count(&self) -> u32 {
        self.inner.conceptual_loop_count
    }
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
#[pyclass(name = "Curator")]
pub struct PyCurator {
    inner: Curator,
}
#[pymethods]
impl PyCurator {
    #[new]
    fn new() -> Self {
        Self {
            inner: Curator::default(),
        }
    }
    #[setter]
    fn set_sbe_threshold(&mut self, val: f64) {
        self.inner.sbe_threshold = val;
    }
    #[getter]
    fn sbe_threshold(&self) -> f64 {
        self.inner.sbe_threshold
    }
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
        serde_json::to_string_pretty(&verdict).map_err(|e| PyValueError::new_err(e.to_string()))
    }
    #[pyo3(name = "evaluate_source")]
    fn py_evaluate_source(&self, source: &str, lambda_id: &str) -> PyResult<String> {
        let code_lines = source
            .lines()
            .filter(|l| {
                let trimmed = l.trim();
                !trimmed.is_empty() && !trimmed.starts_with('#')
            })
            .count();
        let total_lines = source.lines().count();
        let has_functions = source.contains("def ");
        let has_imports = source.contains("import ");
        let mut sbe = 0.0f64;
        sbe += 0.3;
        if has_functions {
            sbe += 0.15;
        }
        if has_imports {
            sbe += 0.05;
        }
        if code_lines >= 20 {
            sbe += 0.1;
        }
        if code_lines >= 50 {
            sbe += 0.05;
        }
        if code_lines >= 100 {
            sbe += 0.05;
        }
        if source.contains("\"\"\"") || source.contains("'''") {
            sbe += 0.07;
        }
        if !source.contains("except:") {
            sbe += 0.06;
        }
        if source.contains("-> ") {
            sbe += 0.07;
        }
        sbe = sbe.min(1.0);
        let accepted = sbe >= self.inner.sbe_threshold;
        let verdict_str = if accepted { "accept" } else { "reject" };
        let rationale = if accepted {
            format!(
                "SBE {:.4} >= threshold {:.3}",
                sbe, self.inner.sbe_threshold
            )
        } else {
            format!("SBE {:.4} < threshold {:.3}", sbe, self.inner.sbe_threshold)
        };
        let result = serde_json::json!({
            "lambda_id": lambda_id,
            "sbe_score": (sbe * 10000.0).round() / 10000.0,
            "code_lines": code_lines,
            "total_lines": total_lines,
            "verdict": verdict_str,
            "rationale": rationale,
        });
        Ok(result.to_string())
    }
    fn __repr__(&self) -> String {
        format!(
            "Curator(sbe_threshold={:.3}, death_threshold={})",
            self.inner.sbe_threshold, self.inner.death_threshold,
        )
    }
}
#[pyclass(name = "PromptForge")]
pub struct PyPromptForge {}
#[pymethods]
impl PyPromptForge {
    #[new]
    fn new(store_path: &str) -> Self {
        FORGE_SINGLETON.get_or_init(|| {
            let genealogy = PromptGenealogy::new(PathBuf::from(store_path));
            RwLock::new(PromptForge::new(genealogy))
        });
        Self {}
    }
    fn add_seed(&mut self, morphism: &PyPromptMorphism) {
        if let Some(lock) = FORGE_SINGLETON.get() {
            lock.write().unwrap().add_seed(morphism.inner.clone());
        }
    }
    fn select_morphism(&self, domain_json: &str) -> PyResult<Option<String>> {
        let domain: PhysicsDomain = serde_json::from_str(domain_json)
            .map_err(|e| PyValueError::new_err(format!("Invalid domain JSON: {}", e)))?;
        let lock = FORGE_SINGLETON
            .get()
            .ok_or_else(|| PyValueError::new_err("Forge uninitialized"))?;
        match lock.read().unwrap().select_morphism(&domain) {
            Some(m) => {
                let json = serde_json::to_string_pretty(m)
                    .map_err(|e| PyValueError::new_err(e.to_string()))?;
                Ok(Some(json))
            }
            None => Ok(None),
        }
    }
    fn observe_outcome(&mut self, morphism_id: &str, outcome_json: &str) -> PyResult<String> {
        let outcome: MorphismOutcome = serde_json::from_str(outcome_json)
            .map_err(|e| PyValueError::new_err(format!("Invalid outcome JSON: {}", e)))?;
        let lock = FORGE_SINGLETON
            .get()
            .ok_or_else(|| PyValueError::new_err("Forge uninitialized"))?;
        let action = lock.write().unwrap().observe_outcome(morphism_id, outcome);
        serde_json::to_string_pretty(&action).map_err(|e| PyValueError::new_err(e.to_string()))
    }
    fn evolve(&mut self, morphism_id: &str, constraints_json: &str) -> PyResult<Option<String>> {
        let constraints: Vec<AntiMorphismConstraint> = serde_json::from_str(constraints_json)
            .map_err(|e| PyValueError::new_err(format!("Invalid constraints JSON: {}", e)))?;
        let lock = FORGE_SINGLETON
            .get()
            .ok_or_else(|| PyValueError::new_err("Forge uninitialized"))?;
        Ok(lock.write().unwrap().evolve(morphism_id, constraints))
    }
    fn kill(&mut self, morphism_id: &str) {
        if let Some(lock) = FORGE_SINGLETON.get() {
            lock.write().unwrap().kill(morphism_id);
        }
    }
    #[getter]
    fn active_count(&self) -> usize {
        FORGE_SINGLETON
            .get()
            .map(|l| l.read().unwrap().active_count())
            .unwrap_or(0)
    }
    #[getter]
    fn registry_count(&self) -> usize {
        0
    }
    fn recompute_rankings(&mut self) {
        if let Some(lock) = FORGE_SINGLETON.get() {
            lock.write().unwrap().recompute_rankings();
        }
    }
    fn active_ids(&self) -> Vec<String> {
        FORGE_SINGLETON
            .get()
            .map(|l| l.read().unwrap().morphisms.keys().cloned().collect())
            .unwrap_or_default()
    }
    fn get_morphism_json(&self, morphism_id: &str) -> PyResult<Option<String>> {
        let lock = FORGE_SINGLETON
            .get()
            .ok_or_else(|| PyValueError::new_err("Forge uninitialized"))?;
        match lock.read().unwrap().morphisms.get(morphism_id) {
            Some(m) => {
                let json = serde_json::to_string_pretty(m)
                    .map_err(|e| PyValueError::new_err(e.to_string()))?;
                Ok(Some(json))
            }
            None => Ok(None),
        }
    }
    fn prepare_quip_measurement(&mut self, morphism_id: &str) {
        if let Some(lock) = FORGE_SINGLETON.get() {
            lock.write().unwrap().prepare_quip_measurement(morphism_id);
        }
    }
    fn render_prompt(&self, morphism_id: &str) -> Option<String> {
        let lock = FORGE_SINGLETON.get()?;
        lock.read().unwrap().render_prompt(morphism_id)
    }
    fn get_anti_morphism_constraint_prompt(&self, morphism_id: &str) -> String {
        let lock = match FORGE_SINGLETON.get() {
            Some(l) => l,
            None => return String::new(),
        };
        let l = lock.read().unwrap();
        match l.morphisms.get(morphism_id) {
            Some(m) => l.anti_morphism_constraint_prompt_text(m),
            None => String::new(),
        }
    }
    #[pyo3(name = "load_anti_morphisms")]
    fn py_load_anti_morphisms(&mut self, jsonl_path: &str) -> PyResult<usize> {
        let path = PathBuf::from(jsonl_path);
        let content = std::fs::read_to_string(&path)
            .map_err(|e| PyValueError::new_err(format!("Cannot read {}: {}", jsonl_path, e)))?;
        let lock = FORGE_SINGLETON
            .get()
            .ok_or_else(|| PyValueError::new_err("Forge uninitialized"))?;
        let mut forge = lock.write().unwrap();
        let mut loaded = 0usize;
        for line in content.lines() {
            let line = line.trim();
            if line.is_empty() {
                continue;
            }
            let record: serde_json::Value = serde_json::from_str(line)
                .map_err(|e| PyValueError::new_err(format!("Invalid JSON line: {}", e)))?;
            let id = record
                .get("id")
                .and_then(|v| v.as_str())
                .unwrap_or("unknown")
                .to_string();
            let anti_pattern = record
                .get("anti_pattern")
                .cloned()
                .unwrap_or(serde_json::Value::Object(serde_json::Map::new()));
            let imports: Vec<String> = anti_pattern
                .get("imports")
                .and_then(|v| v.as_array())
                .map(|arr| {
                    arr.iter()
                        .filter_map(|v| v.as_str().map(String::from))
                        .collect()
                })
                .unwrap_or_default();
            let functions: Vec<String> = anti_pattern
                .get("functions")
                .and_then(|v| v.as_array())
                .map(|arr| {
                    arr.iter()
                        .filter_map(|v| v.as_str().map(String::from))
                        .collect()
                })
                .unwrap_or_default();
            let mut forbidden: std::collections::HashSet<String> = std::collections::HashSet::new();
            for imp in &imports {
                forbidden.insert(format!("import {}", imp));
            }
            for func in &functions {
                forbidden.insert(format!("def {}", func));
            }
            if forbidden.is_empty() {
                continue;
            }
            let derived_from = record
                .get("source_domain")
                .and_then(|v| v.as_str())
                .unwrap_or("compost_miner")
                .to_string();
            let attractor_label = record
                .get("failure_category")
                .and_then(|v| v.as_str())
                .unwrap_or("unknown")
                .to_string();
            let mut anti_morphism = AntiMorphism::new(
                id.clone(),
                derived_from,
                vec![],
                attractor_label,
                EscapeStrategy::ConstraintInjection,
                0.0,
            );
            anti_morphism.forbidden_patterns = forbidden;
            forge.register_anti_morphism(anti_morphism);
            loaded += 1;
        }
        Ok(loaded)
    }
    fn __repr__(&self) -> String {
        let count = FORGE_SINGLETON
            .get()
            .map(|l| l.read().unwrap().active_count())
            .unwrap_or(0);
        format!("PromptForge(active={})", count)
    }
}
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
    serde_json::to_string_pretty(&morphism).map_err(|e| PyValueError::new_err(e.to_string()))
}
#[pyfunction]
pub fn score_fitness(fitness_json: &str) -> PyResult<f64> {
    let fitness: FitnessVector = serde_json::from_str(fitness_json)
        .map_err(|e| PyValueError::new_err(format!("Invalid fitness JSON: {}", e)))?;
    Ok(fitness.composite_score())
}
#[pyfunction]
pub fn list_trap_detectors() -> Vec<String> {
    TrapDetector::all()
        .into_iter()
        .map(|t| format!("{:?}", t))
        .collect()
}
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
#[pyclass(name = "CechCohomologyCheck")]
#[derive(Clone, Serialize)]
pub struct PyCechCohomologyCheck {
    #[pyo3(get)]
    pub h1_tear: u32,
    #[pyo3(get)]
    pub h2_hallucination: u32,
    #[pyo3(get)]
    pub l1_norm: u32,
    #[pyo3(get)]
    pub is_valid: bool,
}
#[pymethods]
impl PyCechCohomologyCheck {
    fn __repr__(&self) -> String {
        format!(
            "CechCohomologyCheck(H1={}, H2={}, L1={}, valid={})",
            self.h1_tear, self.h2_hallucination, self.l1_norm, self.is_valid
        )
    }
    #[staticmethod]
    fn evaluate_topology(lean_4_text: &str) -> PyResult<Self> {
        let mut h1 = 0;
        let mut h2 = 0;
        if lean_4_text.contains("admit") || lean_4_text.is_empty() {
            h1 += 1;
        }
        if lean_4_text.contains("sorry") {
            h2 += 1;
        }
        let l1 = h1 + h2;
        Ok(Self {
            h1_tear: h1,
            h2_hallucination: h2,
            l1_norm: l1,
            is_valid: l1 == 0,
        })
    }
}
#[pyfunction]
pub fn score_reasoning_graph(graph_json: &str) -> PyResult<String> {
    use crate::obstruction_engine::reasoning_graph::ReasoningGraph;
    let mut graph = ReasoningGraph::from_json(graph_json)
        .map_err(|e| PyValueError::new_err(format!("Failed to parse reasoning graph: {}", e)))?;
    graph.score_all_nodes();
    Ok(graph.to_json())
}
pub fn register(m: &Bound<'_, pyo3::types::PyModule>) -> PyResult<()> {
    m.add_class::<PyPromptMorphism>()?;
    m.add_class::<PyEpistemicSieve>()?;
    m.add_class::<PyFitnessVector>()?;
    m.add_class::<PyCurator>()?;
    m.add_class::<PyPromptForge>()?;
    m.add_class::<PyQuantumMetrics>()?;
    m.add_class::<PyCechCohomologyCheck>()?;
    m.add_function(pyo3::wrap_pyfunction!(create_prompt_morphism, m)?)?;
    m.add_function(pyo3::wrap_pyfunction!(score_fitness, m)?)?;
    m.add_function(pyo3::wrap_pyfunction!(list_trap_detectors, m)?)?;
    m.add_function(pyo3::wrap_pyfunction!(epistemic_priority_order, m)?)?;
    m.add_function(pyo3::wrap_pyfunction!(compute_quantum_metrics, m)?)?;
    m.add_function(pyo3::wrap_pyfunction!(observe_trace, m)?)?;
    m.add_function(pyo3::wrap_pyfunction!(analyze_epistemic_trace, m)?)?;
    m.add_function(pyo3::wrap_pyfunction!(score_reasoning_graph, m)?)?;
    Ok(())
}
#[pyfunction]
pub fn compute_quantum_metrics(embeddings: Vec<Vec<f64>>) -> PyResult<PyQuantumMetrics> {
    if embeddings.is_empty() {
        return Ok(PyQuantumMetrics {
            purity: 0.0,
            entropy: 0.0,
        });
    }
    if embeddings.len() > 4096 {
        return Err(PyValueError::new_err(format!(
            "Too many embeddings: {} exceeds maximum of 4096",
            embeddings.len()
        )));
    }
    if embeddings.iter().any(|e| e.len() > 4096) {
        return Err(PyValueError::new_err(
            "Embedding dimension exceeds maximum of 4096",
        ));
    }
    let dm = DensityMatrix::from_states(&embeddings).ok_or_else(|| {
        PyValueError::new_err("Failed to construct DensityMatrix (dimension mismatch?)")
    })?;
    Ok(PyQuantumMetrics {
        purity: dm.purity(),
        entropy: dm.entropy_bits(),
    })
}
use crate::obstruction_engine::runtime::forge::EpistemicTrace;
#[pyfunction]
pub fn observe_trace(trace_json: &str) -> PyResult<String> {
    let trace: EpistemicTrace = serde_json::from_str(trace_json)
        .map_err(|e| PyValueError::new_err(format!("Invalid EpistemicTrace JSON: {}", e)))?;
    let round_count = trace.rounds.len();
    let phase_labels: Vec<String> = trace.rounds.iter().map(|r| r.round_label.clone()).collect();
    Ok(format!(
        "Trace accepted: id={} rounds={} phases={:?}",
        trace.morphism_id, round_count, phase_labels
    ))
}
#[pyfunction]
pub fn analyze_epistemic_trace(trace_json: &str) -> PyResult<String> {
    use crate::obstruction_engine::policies::topological_reasoning_map::TopologicalReasoningMap;
    let trace: EpistemicTrace = serde_json::from_str(trace_json)
        .map_err(|e| PyValueError::new_err(format!("Invalid EpistemicTrace JSON: {}", e)))?;
    let map = TopologicalReasoningMap::from_trace(&trace);
    let curvature = map.semantic_curvature();
    let entropy = map.semantic_entropy();
    let result = serde_json::json!({
        "curvature": curvature,
        "entropy": entropy
    });
    Ok(result.to_string())
}
#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn test_compute_quantum_metrics_dos_guard_too_many() {
        let embeddings: Vec<Vec<f64>> = (0..4097).map(|_| vec![1.0, 0.0]).collect();
        let result = compute_quantum_metrics(embeddings);
        assert!(result.is_err());
    }
    #[test]
    fn test_compute_quantum_metrics_dos_guard_dim_too_large() {
        let embeddings = vec![vec![1.0; 4097]];
        let result = compute_quantum_metrics(embeddings);
        assert!(result.is_err());
    }
    #[test]
    fn test_compute_quantum_metrics_at_boundary() {
        let embeddings = vec![vec![1.0, 0.0], vec![0.0, 1.0]];
        let result = compute_quantum_metrics(embeddings);
        assert!(result.is_ok());
    }
    #[test]
    fn test_compute_quantum_metrics_empty_returns_zero() {
        let result = compute_quantum_metrics(vec![]);
        let metrics = result.unwrap();
        assert_eq!(metrics.purity, 0.0);
        assert_eq!(metrics.entropy, 0.0);
    }
    #[test]
    fn test_list_trap_detectors_nonempty() {
        let detectors = list_trap_detectors();
        assert!(
            !detectors.is_empty(),
            "TrapDetector::all() must return at least one detector"
        );
    }
    #[test]
    fn test_epistemic_priority_order_five_levels() {
        let order = epistemic_priority_order();
        assert_eq!(order.len(), 5, "Must have exactly 5 epistemic levels");
        assert!(
            order[0].contains("Truth"),
            "First (highest) priority must be Truth"
        );
        assert!(
            order[4].contains("Fluency"),
            "Last (lowest) priority must be Fluency"
        );
    }
    #[test]
    fn test_score_fitness_invalid_json_returns_err() {
        let result = score_fitness("not-valid-json");
        assert!(result.is_err(), "Invalid JSON must return Err");
    }
    #[test]
    fn test_score_fitness_empty_object() {
        let result = score_fitness("{}");
        let _ = result;
    }
    #[test]
    fn test_score_fitness_valid_default() {
        let fitness = FitnessVector::default();
        let json = serde_json::to_string(&fitness).unwrap();
        let result = score_fitness(&json);
        assert!(result.is_ok());
        let score = result.unwrap();
        assert!(score.is_finite());
        assert!(score >= 0.0);
    }
    #[test]
    fn test_score_fitness_high_quality() {
        let fitness = FitnessVector {
            epistemic_value: 0.9,
            quality: 0.9,
            sbe_yield: 0.9,
            ..Default::default()
        };
        let json = serde_json::to_string(&fitness).unwrap();
        let score = score_fitness(&json).unwrap();
        assert!(
            score > 0.0,
            "High-quality fitness should have positive composite score"
        );
    }
    #[test]
    fn test_compute_quantum_metrics_single_state_is_pure() {
        let embeddings = vec![vec![1.0, 0.0]];
        let result = compute_quantum_metrics(embeddings);
        assert!(result.is_ok());
        let metrics = result.unwrap();
        assert!(
            (metrics.purity - 1.0).abs() < 1e-6,
            "Single state should be pure, got purity={}",
            metrics.purity
        );
    }
    #[test]
    fn test_compute_quantum_metrics_mixed_state() {
        let embeddings = vec![vec![1.0, 0.0], vec![0.0, 1.0]];
        let result = compute_quantum_metrics(embeddings);
        assert!(result.is_ok());
        let metrics = result.unwrap();
        assert!(
            metrics.purity < 1.0,
            "Mixed state should have purity < 1.0, got {}",
            metrics.purity
        );
        assert!(
            metrics.entropy > 0.0,
            "Mixed state should have entropy > 0, got {}",
            metrics.entropy
        );
    }
    #[test]
    fn test_compute_quantum_metrics_multiple_normalized_states() {
        let sqrt2_inv = 1.0 / 2.0_f64.sqrt();
        let embeddings = vec![
            vec![1.0, 0.0],
            vec![0.0, 1.0],
            vec![sqrt2_inv, sqrt2_inv],
        ];
        let result = compute_quantum_metrics(embeddings);
        assert!(result.is_ok(), "Normalized states should succeed");
        let metrics = result.unwrap();
        assert!(metrics.purity.is_finite());
        assert!(metrics.entropy.is_finite());
        assert!(metrics.purity > 0.0, "Should have non-zero purity");
    }
    #[test]
    fn test_list_trap_detectors_contains_known_traps() {
        let detectors = list_trap_detectors();
        let has_conceptual_loop = detectors
            .iter()
            .any(|d| d.contains("ConceptualAttractorLoop"));
        let has_textbook = detectors.iter().any(|d| d.contains("TextbookRegression"));
        let has_sign = detectors.iter().any(|d| d.contains("SignSmoothing"));
        assert!(
            has_conceptual_loop,
            "Should include ConceptualAttractorLoop"
        );
        assert!(has_textbook, "Should include TextbookRegression");
        assert!(has_sign, "Should include SignSmoothing detector");
    }
    #[test]
    fn test_observe_trace_valid_json() {
        use crate::obstruction_engine::omega_engine_genealogy::MorphismOutcome;
        use crate::obstruction_engine::omega_engine_sieve::EpistemicVerdict;
        use crate::obstruction_engine::runtime::forge::{
            CategoricalSignatureSnapshot, EpistemicTrace, PromptGeometrySnapshot,
        };
        let trace = EpistemicTrace {
            morphism_id: "test-trace".into(),
            problem_id: "prob-001".into(),
            generation: 0,
            timestamp: "2026-01-01T00:00:00Z".into(),
            geometry: PromptGeometrySnapshot {
                morphism_type: "Verify".into(),
                prompt_class: "Simple".into(),
                entropy: 0.0,
                coherence: 1.0,
                decidability: 1.0,
                cost: 0.0,
                novelty: 0.0,
                intent_clarity: 1.0,
                hostility: 0.0,
            },
            signature: CategoricalSignatureSnapshot {
                domain: "test".into(),
                operation: "verify".into(),
                tier: 0,
                enrichment: None,
            },
            outcome: MorphismOutcome {
                morphism_id: "test-trace".into(),
                problem_id: "prob-001".into(),
                geometry_vector: None,
                sbe_score: 1.0,
                verdict: EpistemicVerdict::Falsified {
                    reason: "test".into(),
                    primary_trap: None,
                    known_dead_ends: vec![],
                    uncertainty_statement: "none".into(),
                },
                alerts: vec![],
                rounds_used: 0,
                human_validated: false,
                timestamp: "2026-01-01T00:00:00Z".into(),
                epistemic_cost: 0.0,
                purity: 1.0,
                fidelity: 1.0,
                hilbert_bridge: None,
            },
            cognitive_state: None,
            canonical_content: None,
            rounds: vec![],
            raw_phases: vec![],
            ensemble_dynamics: None,
            failure_patterns: vec![],
            poison_phrases: vec![],
            abstraction_drift_score: 0.0,
            semantic_fingerprint: None,
        };
        let json = serde_json::to_string(&trace).unwrap();
        let result = observe_trace(&json);
        assert!(result.is_ok());
        let msg = result.unwrap();
        assert!(
            msg.contains("test-trace"),
            "Result should contain morphism_id"
        );
        assert!(msg.contains("rounds=0"), "Result should show 0 rounds");
    }
    #[test]
    fn test_observe_trace_invalid_json() {
        let result = observe_trace("not valid json");
        assert!(result.is_err(), "Invalid JSON should return error");
    }
    #[test]
    fn test_py_quantum_metrics_construction() {
        let metrics = PyQuantumMetrics {
            purity: 0.85,
            entropy: 0.42,
        };
        assert!((metrics.purity - 0.85).abs() < 1e-10);
        assert!((metrics.entropy - 0.42).abs() < 1e-10);
    }
    #[test]
    fn test_py_quantum_metrics_serialization_roundtrip() {
        let metrics = PyQuantumMetrics {
            purity: 0.75,
            entropy: 1.5,
        };
        let json = serde_json::to_string(&metrics).unwrap();
        let restored: PyQuantumMetrics = serde_json::from_str(&json).unwrap();
        assert!((restored.purity - 0.75).abs() < 1e-10);
        assert!((restored.entropy - 1.5).abs() < 1e-10);
    }
}
// --- end source: omega_engine_v0.1.0__obstruction_engine__adapters__python__app_bridge.rs
