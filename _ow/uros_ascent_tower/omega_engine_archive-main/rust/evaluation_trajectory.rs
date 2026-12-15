/// EvaluationTrajectory — tracks density matrix evolution across CoT steps.
///
/// Each CoT step is encoded as a `ComplexDensityMatrix` via phase-aware prompt
/// embedding. The trajectory computes rolling metrics (entropy, purity, coherence,
/// fidelity) and exposes anomaly detectors for divergence and interference events.
///
/// This is a **read-only observer**: it must not influence Φ, lift, or verdict logic.
/// It is the last QUIP-native layer before the C₂ boundary.
use crate::obstruction_engine::engines::complex_quantum_density_engine::ComplexQuantumDensityEngine;
use crate::obstruction_engine::runtime::immune_system::ImmunityAnomaly;
use crate::obstruction_engine::types::quip::quantum_types::ComplexDensityMatrix;

/// Sanitize a scalar metric: clamp to `[lo, hi]`, fallback to `fallback` on NaN/Inf.
#[inline]
fn sanitize_scalar(v: f64, lo: f64, hi: f64, fallback: f64) -> f64 {
    if v.is_finite() {
        v.clamp(lo, hi)
    } else {
        fallback
    }
}

// ─── Trajectory Bundle ────────────────────────────────────────────────────────

#[derive(Debug, Clone)]
pub struct EvaluationTrajectory {
    pub steps: Vec<ComplexDensityMatrix>,
    pub entropies: Vec<f64>,
    pub purities: Vec<f64>,
    pub coherences: Vec<f64>,
    /// Fidelity between each step and its predecessor.
    /// `fidelities[0]` is always 1.0 (no prior step).
    pub fidelities: Vec<f64>,
}

impl EvaluationTrajectory {
    pub fn new() -> Self {
        Self {
            steps: Vec::new(),
            entropies: Vec::new(),
            purities: Vec::new(),
            coherences: Vec::new(),
            fidelities: Vec::new(),
        }
    }

    pub fn push_step(&mut self, dm: ComplexDensityMatrix) {
        let entropy = ComplexQuantumDensityEngine::von_neumann_entropy_complex(&dm);
        let purity = ComplexQuantumDensityEngine::purity_complex(&dm);
        let coh = ComplexQuantumDensityEngine::l1_coherence_complex(&dm);

        self.entropies
            .push(sanitize_scalar(entropy, 0.0, f64::MAX, 0.0));
        self.purities.push(sanitize_scalar(purity, 0.0, 1.0, 1.0));
        self.coherences
            .push(sanitize_scalar(coh, 0.0, f64::MAX, 0.0));

        if let Some(prev) = self.steps.last() {
            let fid = ComplexQuantumDensityEngine::diagonal_overlap_fidelity(prev, &dm);
            self.fidelities.push(sanitize_scalar(fid, 0.0, 1.0, 0.0));
        } else {
            self.fidelities.push(1.0);
        }
        self.steps.push(dm);
    }

    // ─── Anomaly Detection ────────────────────────────────────────────────────

    pub fn check_anomalies(&self) -> Vec<ImmunityAnomaly> {
        let mut anomalies = Vec::new();
        if self.purities.len() < 2 {
            return anomalies;
        }
        let i = self.purities.len() - 1;
        let purity_drop = self.purities[i] - self.purities[i - 1]; // negative = drop
        let entropy_rise = self.entropies[i] - self.entropies[i - 1]; // positive = rise

        if purity_drop < -0.01 && entropy_rise > 0.01 {
            anomalies.push(ImmunityAnomaly::divergence(i, entropy_rise, purity_drop));
        }

        anomalies
    }
    /// by more than `threshold` compared to the prior step.
    pub fn detect_divergence_candidates(&self, threshold: f64) -> Vec<usize> {
        (1..self.purities.len())
            .filter(|&i| {
                let purity_drop = self.purities[i - 1] - self.purities[i];
                let entropy_rise = self.entropies[i] - self.entropies[i - 1];
                purity_drop > threshold && entropy_rise > threshold
            })
            .collect()
    }

    /// Interference events: steps where coherence spikes but fidelity to the
    /// prior step collapses (new off-diagonal structure incompatible with prior state).
    pub fn detect_interference_events(&self, coherence_threshold: f64) -> Vec<usize> {
        (1..self.coherences.len())
            .filter(|&i| self.coherences[i] > coherence_threshold && self.fidelities[i] < 1e-3)
            .collect()
    }

    /// Step count.
    pub fn len(&self) -> usize {
        self.steps.len()
    }

    pub fn is_empty(&self) -> bool {
        self.steps.is_empty()
    }

    /// One-line summary for logging.
    pub fn summary(&self) -> String {
        let n = self.steps.len();
        let final_entropy = self.entropies.last().copied().unwrap_or(0.0);
        let final_purity = self.purities.last().copied().unwrap_or(0.0);
        let min_fidelity = self
            .fidelities
            .iter()
            .cloned()
            .fold(f64::INFINITY, f64::min);
        format!(
            "EvaluationTrajectory {{ steps={n}, final_entropy={final_entropy:.4}, \
             final_purity={final_purity:.4}, min_step_fidelity={min_fidelity:.4} }}"
        )
    }

    // ─── Boundary Accessor ────────────────────────────────────────────────────

    /// Clean signal extraction point for the C₂ boundary and Trace Distance descent.
    ///
    /// Returns the combined informational metrics of the most recent density matrix step,
    /// or `None` if no steps have been recorded. This is the **only** signal struct
    /// that should cross from QUIP into the structural analysis / pipeline layer.
    pub fn current_signal(&self) -> Option<QuipSignal> {
        let purity = self.purities.last().copied()?;
        let entropy = self.entropies.last().copied()?;
        let coherence = self.coherences.last().copied()?;
        Some(QuipSignal {
            purity,
            entropy,
            coherence,
        })
    }
}

#[derive(Debug, Clone)]
pub struct QuipSignal {
    pub purity: f64,
    pub entropy: f64,
    pub coherence: f64,
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_dummy() {
        assert!(true);
    }
}
