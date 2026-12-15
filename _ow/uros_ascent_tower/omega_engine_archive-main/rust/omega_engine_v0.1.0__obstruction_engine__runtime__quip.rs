//! # Runtime QUIP Facade
//!
//! Stable runtime-facing API for QUIP density-matrix construction, PIIS immune
//! guard execution, and pharmacy observation mining.
//!
//! Consumers (pipeline, Kaggle runner, external callers) use `RuntimeQuipSession`
//! instead of reaching into `engine::quip` internals.

use std::path::PathBuf;

use crate::obstruction_engine::engines::complex_quantum_density_engine::ComplexQuantumDensityEngine;
use crate::obstruction_engine::generators::immune_projector::ImmuneEngine;
use crate::obstruction_engine::observables::quip::evaluation_trajectory::QuipSignal;
use crate::obstruction_engine::runtime::immune_system::ImmuneTrace;
use crate::obstruction_engine::runtime::pharmacy_records::{
    append_jsonl, DensityDelta, FailureClass, GeometrySignature, NodeFailureMotifObservation,
    PromptCompostObservation, QuipMetricsSnapshot, RuntimeMotifMatchRef,
};
use crate::obstruction_engine::types::quip::quantum_types::ComplexDensityMatrix;

// ─── Config ──────────────────────────────────────────────────────────────────

/// Configuration for a runtime QUIP session.
#[derive(Debug, Clone)]
pub struct RuntimeQuipConfig {
    pub enabled: bool,
    pub dimension: usize,
    pub lindblad_steps: usize,
    pub domain_tag: Option<String>,
    /// Root directory for pharmacy persistence.
    /// Defaults to `.intelligence/.pharmacy` relative to obstruction_engine.
    pub pharmacy_root: PathBuf,
}

impl Default for RuntimeQuipConfig {
    fn default() -> Self {
        Self {
            enabled: true,
            dimension: 29,
            lindblad_steps: 100,
            domain_tag: None,
            pharmacy_root: PathBuf::from(
                r"C:\Users\a343o\source\repos\anomalon\anomalon_kernel\omega_core\src\obstruction_engine\.intelligence\.pharmacy",
            ),
        }
    }
}

impl RuntimeQuipConfig {
    pub fn with_domain(mut self, domain: &str) -> Self {
        self.domain_tag = Some(domain.to_string());
        self
    }

    pub fn with_pharmacy_root(mut self, root: &str) -> Self {
        self.pharmacy_root = PathBuf::from(root);
        self
    }

    pub fn with_dimension(mut self, dim: usize) -> Self {
        self.dimension = dim;
        self
    }
}

// ─── Result ──────────────────────────────────────────────────────────────────

/// Complete result of a runtime QUIP session.
#[derive(Debug, Clone)]
pub struct RuntimeQuipResult {
    /// Compact geometry snapshot of the prompt graph.
    pub geometry: GeometrySignature,
    /// Density-matrix scalar metrics.
    pub metrics: QuipMetricsSnapshot,
    /// PIIS phase verdict string.
    pub phase: String,
    /// Full immune trace (anomalies, antibody events, trajectory health).
    pub immune_trace: Option<ImmuneTrace>,
    /// Motif matches from promoted pharmacy artifacts.
    pub motif_matches: Vec<RuntimeMotifMatchRef>,
    /// Pharmacy write artifacts produced during this session.
    pub pharmacy_artifacts: RuntimeQuipArtifacts,
    /// The exact Trace Distance descent geometry extracted from QUIP's boundaries.
    pub quip_signal: Option<QuipSignal>,
    /// The raw density matrix (when computed).
    pub density_matrix: Option<ComplexDensityMatrix>,
}

/// References to pharmacy files written during a session.
#[derive(Debug, Clone, Default)]
pub struct RuntimeQuipArtifacts {
    pub compost_written: bool,
    pub mines_written: bool,
}

// ─── Session ─────────────────────────────────────────────────────────────────

/// A QUIP session owns the ImmuneEngine and orchestrates the full
/// geometry → density → trajectory → pharmacy pipeline.
pub struct RuntimeQuipSession {
    config: RuntimeQuipConfig,
    immune_engine: ImmuneEngine,
}

impl RuntimeQuipSession {
    /// Create a new session from config. Initializes ImmuneEngine against
    /// the pharmacy library path.
    pub fn from_config(config: RuntimeQuipConfig) -> Result<Self, String> {
        let library_path = config.pharmacy_root.join(".library");
        let immune_engine = ImmuneEngine::new(library_path)
            .map_err(|e| format!("Failed to initialize ImmuneEngine: {e}"))?;
        Ok(Self {
            config,
            immune_engine,
        })
    }

    /// Run the full QUIP pipeline on an edge field derived from prompt geometry.
    ///
    /// - `run_id`: unique identifier for this pipeline run
    /// - `prompt_id`: prompt fingerprint
    /// - `edge_field`: the edge-field vector from Hodge decomposition
    /// - `phi`: the computed Φ (harmonic residual)
    /// - `verdict_str`: "Diamond", "Coal", "Goo", or "Void"
    /// - `node_count`: number of nodes in the prompt graph
    pub fn run(
        &mut self,
        run_id: &str,
        prompt_id: &str,
        edge_field: &[f64],
        phi: f64,
        verdict_str: &str,
        node_count: usize,
    ) -> RuntimeQuipResult {
        let timestamp = chrono::Utc::now().to_rfc3339();

        // ── Geometry Signature ───────────────────────────────────────────
        let geometry = GeometrySignature {
            node_count,
            edge_count: edge_field.len(),
            phi,
            verdict: verdict_str.to_string(),
        };

        // ── Density Matrix Construction ──────────────────────────────────
        let dm = if !edge_field.is_empty() {
            self.immune_engine.begin_session(run_id);
            let dm_result = self.immune_engine.process_step(
                edge_field,
                None,
                self.config.domain_tag.as_deref(),
            );
            dm_result
        } else {
            None
        };

        // ── Metrics Extraction ───────────────────────────────────────────
        let quip_signal = self.immune_engine.trajectory.current_signal();

        let metrics = if let Some(ref density) = dm {
            QuipMetricsSnapshot {
                purity: quip_signal.as_ref().map(|s| s.purity),
                entropy: quip_signal.as_ref().map(|s| s.entropy),
                l1_coherence: Some(ComplexQuantumDensityEngine::l1_coherence_complex(density)),
                fidelity: Some(1.0),
                spectral_gap: None, // computed on demand
                dimension: density.rho.nrows(),
            }
        } else {
            QuipMetricsSnapshot {
                purity: None,
                entropy: None,
                l1_coherence: None,
                fidelity: None,
                spectral_gap: None,
                dimension: 0,
            }
        };

        // ── Immune Trace Finalization ────────────────────────────────────
        let immune_trace = self.immune_engine.end_session();

        let phase = if let Some(ref trace) = immune_trace {
            if !trace.anomalies.is_empty() {
                format!("PIIS GUARD ACTIVATED ({} anomalies)", trace.anomalies.len())
            } else {
                "PIIS DIAMOND".to_string()
            }
        } else {
            "PIIS NO_SESSION".to_string()
        };

        // ── Pharmacy Mining (append-only writes) ─────────────────────────
        let mut artifacts = RuntimeQuipArtifacts::default();

        let is_non_diamond = verdict_str != "Diamond";
        let has_anomalies = immune_trace
            .as_ref()
            .map_or(false, |t| !t.anomalies.is_empty());

        // Write compost observation for non-Diamond runs
        if is_non_diamond || has_anomalies {
            let failure_class = if has_anomalies {
                let count = immune_trace.as_ref().unwrap().anomalies.len();
                FailureClass::ImmuneAnomaly {
                    anomaly_count: count,
                }
            } else {
                match verdict_str {
                    "Goo" => FailureClass::Stagnation,
                    "Void" => FailureClass::IllFormed,
                    _ => FailureClass::UnresolvedObstruction,
                }
            };

            let observation = PromptCompostObservation {
                run_id: run_id.to_string(),
                prompt_id: prompt_id.to_string(),
                timestamp_utc: timestamp.clone(),
                domain_tag: self.config.domain_tag.clone(),
                geometry_signature: geometry.clone(),
                quip_metrics: metrics.clone(),
                failure_class,
                source_subsystem: "runtime_quip".to_string(),
            };

            let compost_path = self
                .config
                .pharmacy_root
                .join(".compost")
                .join("observations.jsonl");
            if let Err(e) = append_jsonl(&compost_path, &observation) {
                eprintln!("Pharmacy compost write failed: {e}");
            } else {
                artifacts.compost_written = true;
            }
        }

        // Write motif observations for each anomaly
        if let Some(ref trace) = immune_trace {
            for anomaly in &trace.anomalies {
                let motif = NodeFailureMotifObservation {
                    run_id: run_id.to_string(),
                    prompt_id: prompt_id.to_string(),
                    timestamp_utc: timestamp.clone(),
                    step_idx: anomaly.step_idx,
                    anomaly_kind: anomaly.anomaly_type.clone(),
                    node_labels: vec![],
                    density_delta: DensityDelta {
                        entropy_delta: anomaly.entropy_delta,
                        purity_delta: anomaly.purity_delta,
                        coherence_delta: None,
                    },
                    source_subsystem: "runtime_quip".to_string(),
                };

                let mines_path = self
                    .config
                    .pharmacy_root
                    .join(".mines")
                    .join("motifs.jsonl");
                if let Err(e) = append_jsonl(&mines_path, &motif) {
                    eprintln!("Pharmacy mines write failed: {e}");
                } else {
                    artifacts.mines_written = true;
                }
            }
        }

        RuntimeQuipResult {
            geometry,
            metrics,
            phase,
            immune_trace,
            motif_matches: vec![],
            pharmacy_artifacts: artifacts,
            quip_signal,
            density_matrix: dm,
        }
    }
}
