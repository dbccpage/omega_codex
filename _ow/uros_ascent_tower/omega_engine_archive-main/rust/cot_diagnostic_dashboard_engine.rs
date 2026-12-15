//! Density Trajectory Diagnostics — Ξ-channel trajectory logging
//! and structured event detection for chain-of-thought reasoning.
//!
//! Tracks HS overlap, entropy, coherence, and purity across reasoning steps.
//! Detects structured reasoning events (coherence compression, prompt drift,
//! entropy spikes) for downstream faculty-policy routing.
//!
//! ARCHITECTURAL BOUNDARY:
//!   This engine feeds Ξ (routing / diagnostics) ONLY.
//!   It does NOT replace Φ₁ (acceptance) or Γ₂ (obstruction residual).
//!   Its outputs are for trace ranking, branch routing, anomaly logging,
//!   and faculty-policy selection — NOT direct accept/reject.
//!
//! ALGEBRAIC STATUS:
//!   - Density matrices meaningfully represent reasoning states (MODELING ASSUMPTION)
//!   - Entropy/coherence/purity correlate with trace quality (MODELING ASSUMPTION)
//!   - HS overlap approximates useful continuity/fidelity (MODELING ASSUMPTION)
//!   - We represent reasoning-step embeddings as density-like positive
//!     semidefinite states and apply quantum-information-inspired diagnostics.
//!     This is NOT a claim that reasoning is literally quantum.

use crate::obstruction_engine::engines::quantum_density_engine::QuantumDensityEngine;
use crate::obstruction_engine::types::quip::quantum_types::DensityMatrix;

// ============================================================================
// Core types
// ============================================================================

/// Density-derived metrics for a single reasoning step.
///
/// All entropy and coherence values are provided in both raw and
/// dimension-normalized forms. Use normalized values for cross-trace
/// comparison; raw values for single-trace analysis.
#[derive(Debug, Clone)]
pub struct ReasoningStepMetrics {
    pub step: usize,
    /// Hilbert-Schmidt overlap with previous step (NOT Uhlmann fidelity).
    pub hs_overlap_to_prev: f64,
    /// Hilbert-Schmidt overlap with initial prompt state.
    pub hs_overlap_to_prompt: f64,
    /// Raw von Neumann entropy S(ρ). Range: [0, log(dim)].
    pub entropy: f64,
    /// Dimension-normalized entropy: S(ρ) / log(dim). Range: [0, 1].
    pub entropy_norm: f64,
    /// Raw ℓ¹ off-diagonal coherence. Scales with dimension.
    pub coherence: f64,
    /// Dimension-normalized coherence: C_l1 / (dim - 1). Range: [0, 1].
    pub coherence_norm: f64,
    /// Purity Tr(ρ²). Range: [1/dim, 1].
    pub purity: f64,
    /// Change in normalized entropy from previous step.
    pub delta_entropy_norm: f64,
    /// Embedding dimension (for downstream normalization).
    pub dim: usize,
}

// Preserve backward-compatible field access via deprecated aliases
impl ReasoningStepMetrics {
    /// Backward-compatible alias for `hs_overlap_to_prev`.
    #[deprecated(note = "Use hs_overlap_to_prev (not Uhlmann fidelity)")]
    pub fn fidelity_to_prev(&self) -> f64 {
        self.hs_overlap_to_prev
    }
    /// Backward-compatible alias for `hs_overlap_to_prompt`.
    #[deprecated(note = "Use hs_overlap_to_prompt (not Uhlmann fidelity)")]
    pub fn fidelity_to_prompt(&self) -> f64 {
        self.hs_overlap_to_prompt
    }
    /// Backward-compatible alias for `delta_entropy_norm`.
    #[deprecated(note = "Use delta_entropy_norm (dimension-normalized)")]
    pub fn delta_entropy(&self) -> f64 {
        self.delta_entropy_norm
    }
}

// ============================================================================
// Structured reasoning events (replaces bare Vec<usize>)
// ============================================================================

/// Kinds of reasoning events detected along a trajectory.
///
/// These are heuristic labels — they detect threshold-based patterns,
/// not algebraically proven properties of the reasoning trace.
#[derive(Debug, Clone, PartialEq)]
pub enum ReasoningEventKind {
    /// HS overlap to prompt dropped below floor.
    PromptDrift,
    /// Normalized entropy exceeded ceiling.
    EntropySpike,
    /// ↑coherence + ↓entropy: possible focus/compression.
    /// NOTE: This may also indicate premature narrowing, mode fixation,
    /// or overconfident hallucination. Do not interpret as hard "insight".
    CoherenceCompression,
    /// Coherence collapsed below threshold.
    CoherenceCollapse,
    /// Purity dropped below threshold.
    PurityCollapse,
    /// Abrupt transition: HS overlap to prev dropped below floor.
    AbruptTransition,
}

/// A detected reasoning event with step index and kind.
#[derive(Debug, Clone, PartialEq)]
pub struct ReasoningEvent {
    pub step: usize,
    pub kind: ReasoningEventKind,
    /// Magnitude of the event (context-dependent scalar).
    pub magnitude: f64,
}

// ============================================================================
// Dashboard
// ============================================================================

/// Diagnostic dashboard that accumulates reasoning step metrics
/// and provides structured event detection over the trajectory.
///
/// Feeds Ξ-channel only. Does NOT make accept/reject decisions.
#[derive(Debug, Clone)]
pub struct CoTDiagnosticDashboard {
    pub metrics: Vec<ReasoningStepMetrics>,
}

impl CoTDiagnosticDashboard {
    pub fn new() -> Self {
        Self {
            metrics: Vec::new(),
        }
    }

    /// Log a reasoning step. Computes all density-derived metrics relative to
    /// the previous step and the initial prompt state.
    ///
    /// Entropy and coherence are normalized by dimension to remove
    /// embedding-size bias across traces.
    pub fn log_step(
        &mut self,
        current: &DensityMatrix,
        prev: Option<&DensityMatrix>,
        prompt: &DensityMatrix,
    ) {
        let dim = current.rho.nrows();
        let log_dim = if dim > 1 { (dim as f64).ln() } else { 1.0 };

        let entropy = QuantumDensityEngine::von_neumann_entropy(current);
        let entropy_norm = entropy / log_dim;

        let coherence = QuantumDensityEngine::l1_coherence(current);
        let coherence_norm = if dim > 1 {
            coherence / ((dim - 1) as f64)
        } else {
            0.0
        };

        let purity = QuantumDensityEngine::purity(current);

        // HS overlap (not Uhlmann fidelity) for speed during trajectory logging
        let hs_overlap_to_prompt = QuantumDensityEngine::hs_fidelity(current, prompt);

        let (hs_overlap_to_prev, delta_entropy_norm) = if let Some(p) = prev {
            let overlap = QuantumDensityEngine::hs_fidelity(current, p);
            let prev_entropy = QuantumDensityEngine::von_neumann_entropy(p);
            let prev_entropy_norm = prev_entropy / log_dim;
            (overlap, entropy_norm - prev_entropy_norm)
        } else {
            (1.0, 0.0)
        };

        self.metrics.push(ReasoningStepMetrics {
            step: self.metrics.len(),
            hs_overlap_to_prev,
            hs_overlap_to_prompt,
            entropy,
            entropy_norm,
            coherence,
            coherence_norm,
            purity,
            delta_entropy_norm,
            dim,
        });
    }

    /// Detect coherence compression events: sudden ↑ coherence + ↓ entropy.
    ///
    /// NOTE: This may also indicate premature narrowing or mode fixation.
    /// Downstream consumers must interpret in context — do not treat as
    /// confirmed "insight".
    pub fn detect_coherence_compression(
        &self,
        coherence_threshold: f64,
        entropy_drop: f64,
    ) -> Vec<ReasoningEvent> {
        if self.metrics.len() < 2 {
            return Vec::new();
        }

        self.metrics
            .windows(2)
            .enumerate()
            .filter_map(|(i, window)| {
                let prev = &window[0];
                let curr = &window[1];
                let drop = prev.entropy_norm - curr.entropy_norm;
                if curr.coherence_norm > coherence_threshold
                    && curr.entropy_norm < prev.entropy_norm
                    && drop > entropy_drop
                {
                    Some(ReasoningEvent {
                        step: i + 1,
                        kind: ReasoningEventKind::CoherenceCompression,
                        magnitude: drop,
                    })
                } else {
                    None
                }
            })
            .collect()
    }

    /// Backward-compatible wrapper for detect_coherence_compression.
    /// Returns step indices only.
    pub fn detect_insights(&self, coherence_threshold: f64, entropy_drop: f64) -> Vec<usize> {
        self.detect_coherence_compression(coherence_threshold, entropy_drop)
            .into_iter()
            .map(|e| e.step)
            .collect()
    }

    /// Detect all structured reasoning events in the trajectory.
    ///
    /// Parameters control thresholds for each event kind.
    pub fn detect_events(
        &self,
        prompt_drift_floor: f64,
        entropy_ceiling: f64,
        coherence_collapse_floor: f64,
        purity_collapse_floor: f64,
        abrupt_transition_floor: f64,
    ) -> Vec<ReasoningEvent> {
        let mut events = Vec::new();

        for m in &self.metrics {
            if m.hs_overlap_to_prompt < prompt_drift_floor {
                events.push(ReasoningEvent {
                    step: m.step,
                    kind: ReasoningEventKind::PromptDrift,
                    magnitude: prompt_drift_floor - m.hs_overlap_to_prompt,
                });
            }
            if m.entropy_norm > entropy_ceiling {
                events.push(ReasoningEvent {
                    step: m.step,
                    kind: ReasoningEventKind::EntropySpike,
                    magnitude: m.entropy_norm - entropy_ceiling,
                });
            }
            if m.coherence_norm < coherence_collapse_floor {
                events.push(ReasoningEvent {
                    step: m.step,
                    kind: ReasoningEventKind::CoherenceCollapse,
                    magnitude: coherence_collapse_floor - m.coherence_norm,
                });
            }
            if m.purity < purity_collapse_floor {
                events.push(ReasoningEvent {
                    step: m.step,
                    kind: ReasoningEventKind::PurityCollapse,
                    magnitude: purity_collapse_floor - m.purity,
                });
            }
            if m.hs_overlap_to_prev < abrupt_transition_floor {
                events.push(ReasoningEvent {
                    step: m.step,
                    kind: ReasoningEventKind::AbruptTransition,
                    magnitude: abrupt_transition_floor - m.hs_overlap_to_prev,
                });
            }
        }

        events
    }

    /// Detect anomalous reasoning steps.
    /// Backward-compatible: returns step indices where prompt drift or entropy spike occurred.
    pub fn detect_anomalies(&self, fidelity_floor: f64, entropy_ceiling: f64) -> Vec<usize> {
        self.metrics
            .iter()
            .filter(|m| m.hs_overlap_to_prompt < fidelity_floor || m.entropy > entropy_ceiling)
            .map(|m| m.step)
            .collect()
    }

    /// Compute a summary anomaly score for the entire trajectory.
    /// Higher = more anomalous. Range: [0, 1].
    ///
    /// Uses dimension-normalized entropy and coherence to remove
    /// embedding-size bias.
    pub fn trajectory_anomaly_score(&self) -> f64 {
        if self.metrics.is_empty() {
            return 0.0;
        }

        let n = self.metrics.len() as f64;

        // Average HS overlap decay to prompt
        let avg_overlap: f64 = self
            .metrics
            .iter()
            .map(|m| m.hs_overlap_to_prompt)
            .sum::<f64>()
            / n;

        // Max normalized entropy spike
        let max_entropy_norm = self
            .metrics
            .iter()
            .map(|m| m.entropy_norm)
            .fold(0.0_f64, f64::max);

        // Average normalized coherence (higher = healthier)
        let avg_coherence_norm: f64 =
            self.metrics.iter().map(|m| m.coherence_norm).sum::<f64>() / n;

        // Anomaly = low overlap + high entropy + low coherence
        let score = (1.0 - avg_overlap) * 0.4
            + max_entropy_norm.min(1.0) * 0.4
            + (1.0 - avg_coherence_norm.min(1.0)) * 0.2;
        score.clamp(0.0, 1.0)
    }

    /// Number of logged steps.
    pub fn len(&self) -> usize {
        self.metrics.len()
    }

    /// Whether the dashboard has any logged steps.
    pub fn is_empty(&self) -> bool {
        self.metrics.is_empty()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn make_pure_dm(idx: usize, dim: usize) -> DensityMatrix {
        let mut state = vec![0.0; dim];
        state[idx] = 1.0;
        QuantumDensityEngine::from_states(&[state]).unwrap()
    }

    #[test]
    fn test_dashboard_logs_steps() {
        let mut dash = CoTDiagnosticDashboard::new();
        let prompt = make_pure_dm(0, 4);
        let step1 = make_pure_dm(0, 4);
        let step2 = make_pure_dm(1, 4);

        dash.log_step(&step1, None, &prompt);
        dash.log_step(&step2, Some(&step1), &prompt);

        assert_eq!(dash.len(), 2);
        // Step 2 should show lower HS overlap to prompt since it's orthogonal
        assert!(dash.metrics[1].hs_overlap_to_prompt < dash.metrics[0].hs_overlap_to_prompt);
    }

    #[test]
    fn test_anomaly_detection_on_orthogonal_drift() {
        let mut dash = CoTDiagnosticDashboard::new();
        let prompt = make_pure_dm(0, 4);
        let good_step = make_pure_dm(0, 4);
        let bad_step = QuantumDensityEngine::maximally_mixed(4); // high entropy

        dash.log_step(&good_step, None, &prompt);
        dash.log_step(&bad_step, Some(&good_step), &prompt);

        let anomalies = dash.detect_anomalies(0.5, 1.0);
        assert!(
            !anomalies.is_empty(),
            "Should detect the mixed state as anomalous"
        );
    }

    #[test]
    fn test_trajectory_anomaly_score_bounded() {
        let mut dash = CoTDiagnosticDashboard::new();
        let prompt = make_pure_dm(0, 4);
        dash.log_step(&prompt, None, &prompt);
        let score = dash.trajectory_anomaly_score();
        assert!(score >= 0.0 && score <= 1.0);
    }

    #[test]
    fn test_normalized_entropy_is_dimension_invariant() {
        let mut dash = CoTDiagnosticDashboard::new();
        let prompt = make_pure_dm(0, 4);
        let step = make_pure_dm(0, 4);
        dash.log_step(&step, None, &prompt);

        // Pure state: entropy should be 0 regardless of dimension
        assert!(dash.metrics[0].entropy_norm.abs() < 1e-6);
        assert!(dash.metrics[0].dim == 4);
    }

    #[test]
    fn test_structured_events_detect_prompt_drift() {
        let mut dash = CoTDiagnosticDashboard::new();
        let prompt = make_pure_dm(0, 4);
        let good_step = make_pure_dm(0, 4);
        let drifted = make_pure_dm(1, 4);

        dash.log_step(&good_step, None, &prompt);
        dash.log_step(&drifted, Some(&good_step), &prompt);

        let events = dash.detect_events(0.5, 0.9, 0.0, 0.0, 0.0);
        let drift_events: Vec<_> = events
            .iter()
            .filter(|e| e.kind == ReasoningEventKind::PromptDrift)
            .collect();
        assert!(!drift_events.is_empty(), "Should detect prompt drift");
    }
}
