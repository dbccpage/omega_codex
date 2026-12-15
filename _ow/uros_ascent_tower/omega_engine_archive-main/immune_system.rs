//! # Universal Immune System Trace System (UISTS)
//!
//! Records all immune-layer activity for a single pipeline run, **separately**
//! from the Universal Trace System (UTS). Where `RunTrace` captures the full
//! pipeline mechanics, `ImmuneTrace` captures the evaluation *health* story:
//!
//! - Rolling trajectory metrics (entropy, purity, coherence, fidelity per CoT step)
//! - Every anomaly the immune detector fired on
//! - Every antibody deployment with before/after pathogen fidelity
//! - Motif patterns matched (replaces legacy compost / motif mining)
//! - Final immune verdict: `Clean | Flagged | Neutralized | Compromised`
//!
//! **Serialization:**
//! - JSONL → appended to `immune_trace.jsonl` (machine consumption)
//! - Markdown → rendered by `render_immune_narrative` (human + LLM reading)
//!
//! **Pipeline integration:**
//! `omega_engine_pipeline.rs` holds an `Option<ImmuneTrace>` alongside the
//! `RunTrace`. At run completion both are serialized independently; `RunTrace`
//! carries `immune_ref: Option<String>` pointing to the UISTS `run_id`.

use serde::{Deserialize, Serialize};
use std::{fs::OpenOptions, io::Write, path::Path};

// ─── Top-Level Record ─────────────────────────────────────────────────────────

/// The complete immune-system record for one pipeline run.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ImmuneTrace {
    // ─── Identity ─────────────────────────────────────────────────────────────
    /// Must match the `run_id` of the corresponding `RunTrace`.
    pub run_id: String,
    pub timestamp_utc: String,
    /// Broad topological domain mapped via prompt_fragment_adapter (e.g., 'physics', 'math')
    pub topological_domain: Option<String>,

    // ─── Trajectory Health ────────────────────────────────────────────────────
    /// Rolling density-matrix metrics across CoT steps.
    pub trajectory: TrajectoryHealth,

    // ─── Anomalies ────────────────────────────────────────────────────────────
    /// All immune anomalies detected during the run (ordered by step).
    pub anomalies: Vec<ImmunityAnomaly>,

    // ─── Antibody Deployments ─────────────────────────────────────────────────
    /// Every antibody guard call, whether triggered or not.
    pub antibody_events: Vec<AntibodyEvent>,

    // ─── Motif Mining ─────────────────────────────────────────────────────────
    /// Structural evaluation patterns matched against the motif library.
    /// Replaces legacy compost gardening and motif mining from the omega engine.
    pub motif_matches: Vec<MotifMatch>,

    // ─── Verdict ──────────────────────────────────────────────────────────────
    /// Final immune judgment for this run.
    pub immune_verdict: ImmuneVerdict,
}

impl ImmuneTrace {
    /// Construct a minimal, pending `ImmuneTrace` at run start.
    pub fn new(
        run_id: impl Into<String>,
        timestamp_utc: impl Into<String>,
        domain: Option<String>,
    ) -> Self {
        Self {
            run_id: run_id.into(),
            timestamp_utc: timestamp_utc.into(),
            topological_domain: domain,
            trajectory: TrajectoryHealth::default(),
            anomalies: Vec::new(),
            antibody_events: Vec::new(),
            motif_matches: Vec::new(),
            immune_verdict: ImmuneVerdict::default(),
        }
    }

    /// Finalize: compute the immune verdict from accumulated events.
    pub fn finalize(&mut self) {
        let anomaly_count = self.anomalies.len();
        let fired: Vec<&AntibodyEvent> = self
            .antibody_events
            .iter()
            .filter(|e| e.triggered)
            .collect();
        let antibodies_fired = fired.len();

        let dominant_anomaly = self
            .anomalies
            .iter()
            .max_by(|a, b| a.severity.partial_cmp(&b.severity).unwrap())
            .map(|a| a.anomaly_type.clone());

        let status = match (anomaly_count, antibodies_fired) {
            (0, 0) => ImmuneStatus::Clean,
            (0, _) => ImmuneStatus::Clean,
            (_, n) if n > 0 => ImmuneStatus::Neutralized,
            (n, 0) if n >= 3 => ImmuneStatus::Compromised,
            _ => ImmuneStatus::Flagged,
        };

        self.immune_verdict = ImmuneVerdict {
            status,
            anomaly_count,
            antibodies_fired,
            dominant_anomaly,
        };
    }
}

// ─── Trajectory Health ────────────────────────────────────────────────────────

/// Rolling per-step density-matrix metrics from `EvaluationTrajectory`.
#[derive(Debug, Clone, Serialize, Deserialize, Default)]
pub struct TrajectoryHealth {
    pub step_count: usize,
    pub entropies: Vec<f64>,
    pub purities: Vec<f64>,
    pub coherences: Vec<f64>,
    /// Fidelity to the prior step. First element is always 1.0.
    pub fidelities: Vec<f64>,
    /// Mean purity across all steps.
    pub mean_purity: f64,
    /// Mean entropy across all steps.
    pub mean_entropy: f64,
    /// Min step-to-step fidelity (measures largest state jump).
    pub min_fidelity: f64,
}

impl TrajectoryHealth {
    pub fn from_vectors(
        entropies: Vec<f64>,
        purities: Vec<f64>,
        coherences: Vec<f64>,
        fidelities: Vec<f64>,
    ) -> Self {
        let n = purities.len();
        let mean_purity = if n > 0 {
            purities.iter().sum::<f64>() / n as f64
        } else {
            0.0
        };
        let mean_entropy = if n > 0 {
            entropies.iter().sum::<f64>() / n as f64
        } else {
            0.0
        };
        let min_fidelity = fidelities.iter().cloned().fold(f64::INFINITY, f64::min);
        Self {
            step_count: n,
            entropies,
            purities,
            coherences,
            fidelities,
            mean_purity,
            mean_entropy,
            min_fidelity,
        }
    }
}

// ─── Anomalies ────────────────────────────────────────────────────────────────

/// The class of immune anomaly.
#[derive(Debug, Clone, Serialize, Deserialize, PartialEq)]
pub enum AnomalyKind {
    /// Purity drop + entropy spike — divergence candidate.
    DivergenceCandidate,
    /// Coherence spike with fidelity collapse — interference event.
    InterferenceEvent,
    /// Custom / plugin-defined anomaly.
    Custom(String),
}

impl std::fmt::Display for AnomalyKind {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            AnomalyKind::DivergenceCandidate => write!(f, "DivergenceCandidate"),
            AnomalyKind::InterferenceEvent => write!(f, "InterferenceEvent"),
            AnomalyKind::Custom(s) => write!(f, "Custom({})", s),
        }
    }
}

/// A single immune anomaly event at a specific CoT step.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ImmunityAnomaly {
    /// CoT step index where the anomaly was detected.
    pub step_idx: usize,
    /// Classification of the anomaly.
    pub anomaly_type: String,
    /// Severity ∈ [0,1] — magnitude of purity/entropy delta.
    pub severity: f64,
    /// Change in entropy at this step (positive = increase).
    pub entropy_delta: f64,
    /// Change in purity at this step (negative = decoherence).
    pub purity_delta: f64,
}

impl ImmunityAnomaly {
    pub fn divergence(step_idx: usize, entropy_delta: f64, purity_delta: f64) -> Self {
        let severity = (entropy_delta.abs() + purity_delta.abs()) * 0.5;
        Self {
            step_idx,
            anomaly_type: AnomalyKind::DivergenceCandidate.to_string(),
            severity,
            entropy_delta,
            purity_delta,
        }
    }

    pub fn interference(step_idx: usize, coherence_spike: f64) -> Self {
        Self {
            step_idx,
            anomaly_type: AnomalyKind::InterferenceEvent.to_string(),
            severity: coherence_spike.clamp(0.0, 1.0),
            entropy_delta: 0.0,
            purity_delta: 0.0,
        }
    }
}

// ─── Antibody Events ──────────────────────────────────────────────────────────

/// One antibody guard call — records the full before/after immune response.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct AntibodyEvent {
    /// CoT step index at which the antibody was applied.
    pub step_idx: usize,
    /// Human-readable label of the antibody (e.g. `"election_fraud_divergence"`).
    pub antibody_label: String,
    /// Suppression strength used ∈ [0,1].
    pub strength: f64,
    /// Pathogen fidelity ⟨ψ_t|ρ|ψ_t⟩ before neutralization.
    pub pathogen_fidelity_before: f64,
    /// Pathogen fidelity after neutralization (0 = fully suppressed).
    pub pathogen_fidelity_after: f64,
    /// Whether this antibody actually triggered (fidelity exceeded threshold).
    pub triggered: bool,
}

// ─── Motif Matching ───────────────────────────────────────────────────────────

/// A motif pattern match from the structural evaluation motif library.
/// Replaces legacy compost gardening and motif mining.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct MotifMatch {
    /// Unique identifier from the motif registry.
    pub pattern_id: String,
    /// Human-readable label.
    pub label: String,
    /// CoT step indices where the motif was observed.
    pub locations: Vec<usize>,
    /// Match confidence ∈ [0,1].
    pub confidence: f64,
    /// Whether this motif is a known pathogen pattern.
    pub is_pathogen: bool,
}

// ─── Immune Verdict ───────────────────────────────────────────────────────────

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Default)]
pub enum ImmuneStatus {
    #[default]
    /// No anomalies detected.
    Clean,
    /// Anomalies detected but no antibody fired.
    Flagged,
    /// Anomalies detected and antibodies successfully neutralized them.
    Neutralized,
    /// Severe anomalies detected; antibodies insufficient or absent.
    Compromised,
}

impl std::fmt::Display for ImmuneStatus {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            ImmuneStatus::Clean => write!(f, "CLEAN"),
            ImmuneStatus::Flagged => write!(f, "FLAGGED"),
            ImmuneStatus::Neutralized => write!(f, "NEUTRALIZED"),
            ImmuneStatus::Compromised => write!(f, "COMPROMISED"),
        }
    }
}

/// Final immune judgment for the run.
#[derive(Debug, Clone, Serialize, Deserialize, Default)]
pub struct ImmuneVerdict {
    pub status: ImmuneStatus,
    pub anomaly_count: usize,
    pub antibodies_fired: usize,
    pub dominant_anomaly: Option<String>,
}

// ─── Renderer ─────────────────────────────────────────────────────────────────

/// Render a full Markdown immune narrative from an `ImmuneTrace`.
pub fn render_immune_narrative(trace: &ImmuneTrace) -> String {
    let mut out = String::with_capacity(4096);

    // Header
    out.push_str(&format!(
        "# 🛡 Immune System Report — {}\n\n",
        trace.timestamp_utc
    ));
    out.push_str(&format!("**Run ID:** `{}`\n", trace.run_id));
    out.push_str(&format!(
        "**Immune Verdict:** **{}**",
        trace.immune_verdict.status
    ));
    if let Some(ref dom) = trace.immune_verdict.dominant_anomaly {
        out.push_str(&format!(" (dominant: `{}`)", dom));
    }
    out.push_str("\n\n---\n\n");

    // Act I: Trajectory Health
    out.push_str("## Act I — Trajectory Health\n\n");
    let t = &trace.trajectory;
    out.push_str(&format!(
        "| Steps | Mean Purity | Mean Entropy | Min Step Fidelity |\n\
         |-------|-------------|--------------|-------------------|\n\
         | {} | {:.4} | {:.4} | {:.4} |\n\n",
        t.step_count, t.mean_purity, t.mean_entropy, t.min_fidelity
    ));
    if !t.purities.is_empty() {
        out.push_str("**Per-step purity:** ");
        out.push_str(
            &t.purities
                .iter()
                .map(|p| format!("{:.3}", p))
                .collect::<Vec<_>>()
                .join(" → "),
        );
        out.push_str("\n\n");
    }

    // Act II: Anomaly Log
    out.push_str("## Act II — Anomaly Log\n\n");
    if trace.anomalies.is_empty() {
        out.push_str("*No anomalies detected.*\n\n");
    } else {
        out.push_str(
            "| Step | Type | Severity | ΔEntropy | ΔPurity |\n\
             |------|------|----------|----------|---------|\n",
        );
        for a in &trace.anomalies {
            out.push_str(&format!(
                "| {} | {} | {:.4} | {:.4} | {:.4} |\n",
                a.step_idx, a.anomaly_type, a.severity, a.entropy_delta, a.purity_delta
            ));
        }
        out.push_str("\n");
    }

    // Act III: Antibody Deployment Log
    out.push_str("## Act III — Antibody Deployment Log\n\n");
    let fired: Vec<_> = trace
        .antibody_events
        .iter()
        .filter(|e| e.triggered)
        .collect();
    let not_fired: Vec<_> = trace
        .antibody_events
        .iter()
        .filter(|e| !e.triggered)
        .collect();
    out.push_str(&format!(
        "**Deployed:** {} | **Triggered:** {} | **Stood Down:** {}\n\n",
        trace.antibody_events.len(),
        fired.len(),
        not_fired.len()
    ));
    if !fired.is_empty() {
        out.push_str(
            "| Step | Label | Strength | Before | After |\n\
             |------|-------|----------|--------|-------|\n",
        );
        for e in &fired {
            out.push_str(&format!(
                "| {} | {} | {:.2} | {:.4} | {:.4} |\n",
                e.step_idx,
                e.antibody_label,
                e.strength,
                e.pathogen_fidelity_before,
                e.pathogen_fidelity_after
            ));
        }
        out.push_str("\n");
    }

    // Act IV: Motif Map
    out.push_str("## Act IV — Motif Map\n\n");
    if trace.motif_matches.is_empty() {
        out.push_str("*No motif patterns matched.*\n\n");
    } else {
        out.push_str(
            "| Pattern | Label | Confidence | Pathogen | Steps |\n\
             |---------|-------|------------|----------|-------|\n",
        );
        for m in &trace.motif_matches {
            let locs = m
                .locations
                .iter()
                .map(|i| i.to_string())
                .collect::<Vec<_>>()
                .join(", ");
            out.push_str(&format!(
                "| {} | {} | {:.3} | {} | {} |\n",
                m.pattern_id,
                m.label,
                m.confidence,
                if m.is_pathogen { "⚠️" } else { "✓" },
                locs
            ));
        }
        out.push_str("\n");
    }

    // Act V: Immune Verdict
    out.push_str("## Act V — Immune Verdict\n\n");
    out.push_str(&format!(
        "| Status | Anomalies | Antibodies Fired |\n\
         |--------|-----------|------------------|\n\
         | **{}** | {} | {} |\n",
        trace.immune_verdict.status,
        trace.immune_verdict.anomaly_count,
        trace.immune_verdict.antibodies_fired,
    ));

    out
}

// ─── Writer ───────────────────────────────────────────────────────────────────

pub struct ImmuneTraceWriter;

impl ImmuneTraceWriter {
    /// Append a single `ImmuneTrace` as a JSONL record.
    pub fn write_jsonl(trace: &ImmuneTrace, path: &Path) -> Result<(), String> {
        let json = serde_json::to_string(trace).map_err(|e| e.to_string())?;
        let mut file = OpenOptions::new()
            .create(true)
            .append(true)
            .open(path)
            .map_err(|e| e.to_string())?;
        writeln!(file, "{}", json).map_err(|e| e.to_string())
    }

    /// Write a Markdown narrative to a file (overwrites).
    pub fn write_markdown(trace: &ImmuneTrace, path: &Path) -> Result<(), String> {
        let md = render_immune_narrative(trace);
        std::fs::write(path, md).map_err(|e| e.to_string())
    }
}

// ─── Tests ────────────────────────────────────────────────────────────────────

#[cfg(test)]
mod tests {
    use super::*;

    fn make_trace() -> ImmuneTrace {
        ImmuneTrace::new("run-001", "2026-04-08T01:00:00Z", Some("math".into()))
    }

    #[test]
    fn test_immune_trace_round_trips_json() {
        let trace = make_trace();
        let json = serde_json::to_string(&trace).expect("serialize");
        let back: ImmuneTrace = serde_json::from_str(&json).expect("deserialize");
        assert_eq!(back.run_id, trace.run_id);
    }

    #[test]
    fn test_immune_verdict_clean_on_no_anomalies() {
        let mut trace = make_trace();
        trace.finalize();
        assert_eq!(trace.immune_verdict.status, ImmuneStatus::Clean);
    }

    #[test]
    fn test_immune_verdict_flagged_on_anomalies_no_antibody() {
        let mut trace = make_trace();
        trace
            .anomalies
            .push(ImmunityAnomaly::divergence(1, 0.3, -0.3));
        trace.finalize();
        // 1 anomaly, 0 antibodies fired → Flagged
        assert_eq!(trace.immune_verdict.status, ImmuneStatus::Flagged);
    }

    #[test]
    fn test_immune_verdict_neutralized_when_antibody_fires() {
        let mut trace = make_trace();
        trace
            .anomalies
            .push(ImmunityAnomaly::divergence(1, 0.4, -0.4));
        trace.antibody_events.push(AntibodyEvent {
            step_idx: 1,
            antibody_label: "test_ab".into(),
            strength: 1.0,
            pathogen_fidelity_before: 0.8,
            pathogen_fidelity_after: 0.05,
            triggered: true,
        });
        trace.finalize();
        assert_eq!(trace.immune_verdict.status, ImmuneStatus::Neutralized);
    }

    #[test]
    fn test_immune_verdict_compromised_on_high_anomaly_count() {
        let mut trace = make_trace();
        for i in 0..3 {
            trace
                .anomalies
                .push(ImmunityAnomaly::divergence(i, 0.5, -0.5));
        }
        trace.finalize();
        assert_eq!(trace.immune_verdict.status, ImmuneStatus::Compromised);
    }

    #[test]
    fn test_trajectory_health_computes_means() {
        let t = TrajectoryHealth::from_vectors(
            vec![0.1, 0.2, 0.3],
            vec![0.9, 0.8, 0.7],
            vec![0.1, 0.2, 0.1],
            vec![1.0, 0.9, 0.85],
        );
        assert!((t.mean_purity - 0.8).abs() < 1e-10);
        assert!((t.mean_entropy - 0.2).abs() < 1e-10);
        assert!((t.min_fidelity - 0.85).abs() < 1e-10);
    }

    #[test]
    fn test_render_immune_narrative_non_empty() {
        let mut trace = make_trace();
        trace
            .anomalies
            .push(ImmunityAnomaly::divergence(2, 0.3, -0.4));
        trace.finalize();
        let md = render_immune_narrative(&trace);
        assert!(!md.is_empty());
        assert!(md.contains("Immune System Report"));
        assert!(md.contains("Anomaly Log"));
    }

    #[test]
    fn test_antibody_event_before_gt_after_fidelity() {
        let event = AntibodyEvent {
            step_idx: 3,
            antibody_label: "fraud_divergence".into(),
            strength: 0.9,
            pathogen_fidelity_before: 0.75,
            pathogen_fidelity_after: 0.12,
            triggered: true,
        };
        assert!(event.pathogen_fidelity_before > event.pathogen_fidelity_after);
    }
}
