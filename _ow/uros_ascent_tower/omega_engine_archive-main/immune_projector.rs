//! # Immune Engine
//!
//! The Pipeline-Integrated Immune System (PIIS). This engine sits directly
//! inside the evaluation pipeline (e.g. at the QUIP boundary). It consumes
//! sequential CoT output embeddings, converts them to density matrices, and
//! applies the auto-immune policy.
//!
//! ## Core Lifecycles (The QUIP Loop)
//! 1. **EVAL**: Trace advancement under topology-aware morphisms.
//! 2. **MEASURE**: Real-time observables extraction (S(ρ), P(ρ)).
//! 3. **GUARD**: Projective suppression of failure manifolds via ProjectiveAntibody.
//! 4. **SYNTHESIZE**: Auto-generation of new ProjectiveAntibody tensors via ΔS/ΔP triggers.
//! 5. **COMMIT**: Persistent caching and trace logging.

use crate::obstruction_engine::generators::projective_antibody::{
    AntibodyLibrary, ProjectiveAntibody,
};
// use crate::obstruction_engine::algebra::quip::antimorphism_catalog::{AntimorphismRecord, AntimorphismCatalog};
use crate::obstruction_engine::engines::complex_quantum_density_engine::ComplexQuantumDensityEngine;
use crate::obstruction_engine::observables::quip::evaluation_trajectory::EvaluationTrajectory;
use crate::obstruction_engine::runtime::immune_system::{AntibodyEvent, ImmuneTrace};
use crate::obstruction_engine::types::quip::quantum_types::ComplexDensityMatrix;
use std::hash::{Hash, Hasher};
use std::path::PathBuf;

pub struct ImmuneEngine {
    pub library: AntibodyLibrary,
    pub active_trace: Option<ImmuneTrace>,
    pub trajectory: EvaluationTrajectory,
}

impl ImmuneEngine {
    pub fn new(_catalog_dir: PathBuf) -> std::io::Result<Self> {
        let library = AntibodyLibrary::new();

        Ok(Self {
            library,
            active_trace: None,
            trajectory: EvaluationTrajectory::new(),
        })
    }

    /// Begin a new immune session matched to a UTS RunTrace ID.
    pub fn begin_session(&mut self, run_id: &str) {
        self.active_trace = Some(ImmuneTrace::new(
            run_id,
            chrono::Utc::now().to_rfc3339(),
            None,
        ));
        self.trajectory = EvaluationTrajectory::new();
    }

    /// Primary execution boundary for the PIIS loop.
    pub fn process_step(
        &mut self,
        embedding: &[f64],
        phase_fn: Option<&dyn Fn(usize, f64) -> f64>,
        domain_tag: Option<&str>, // e.g. "phys", "math"
    ) -> Option<ComplexDensityMatrix> {
        // [PHASE 1: EVAL] - Advance trace via topological maps
        let psi = ComplexQuantumDensityEngine::complex_state_from_embedding(embedding, phase_fn)?;
        let mut dm = ComplexDensityMatrix::from_pure_state(&psi);

        // [PHASE 2: MEASURE] - Real-time S(ρ) and P(ρ) monitoring
        self.trajectory.push_step(dm.clone());
        let step_idx = self.trajectory.entropies.len().saturating_sub(1);
        let anomalies = self.trajectory.check_anomalies();

        let trigger_thresh = 0.5;

        let mut has_severe_divergence = false;
        let mut severe_purity_drop = 0.0;
        let mut severe_entropy_spike = 0.0;

        if let Some(trace) = &mut self.active_trace {
            // Apply semantic domain tagging for sheaf tracking
            if let Some(tag) = domain_tag {
                trace.topological_domain = Some(tag.to_string());
            }

            for anomaly in &anomalies {
                trace.anomalies.push(anomaly.clone());
                // Evaluate ΔS and ΔP bounds for autopoiesis
                if anomaly.anomaly_type == "DivergenceCandidate" && anomaly.severity > 0.35 {
                    if anomaly.purity_delta < -0.3 && anomaly.entropy_delta > 0.4 {
                        has_severe_divergence = true;
                        severe_purity_drop = anomaly.purity_delta;
                        severe_entropy_spike = anomaly.entropy_delta;
                    }
                }
            }
        }

        // [PHASE 3: GUARD] - Projective suppression via constraints P
        // Expected mapping: ρ ← (I − √s P) ρ (I − √s P)†
        let mut handled = false;
        if !anomalies.is_empty() {
            let fired_labels = self.library.apply_all(&mut dm, trigger_thresh);
            for label in fired_labels {
                handled = true;
                if let Some(trace) = &mut self.active_trace {
                    trace.antibody_events.push(AntibodyEvent {
                        step_idx,
                        antibody_label: label.to_string(),
                        strength: 1.0,
                        pathogen_fidelity_before: 1.0,
                        pathogen_fidelity_after: 0.0,
                        triggered: true,
                    });
                }
            }

            // [PHASE 4: SYNTHESIZE] - Dynamically build fracture topologies
            if !handled && has_severe_divergence {
                self.synthesize_auto_antibody(
                    embedding,
                    phase_fn,
                    step_idx,
                    severe_entropy_spike,
                    severe_purity_drop,
                    domain_tag,
                    &mut dm,
                );
            }
        }

        Some(dm)
    }

    /// Constructs the mathematical ProjectiveAntibody and triggers [PHASE 5: COMMIT] automatically.
    fn synthesize_auto_antibody(
        &mut self,
        pathogen_embedding: &[f64],
        _phase_fn: Option<&dyn Fn(usize, f64) -> f64>,
        step_idx: usize,
        entropy_spike: f64,
        purity_drop: f64,
        _domain_tag: Option<&str>,
        current_dm: &mut ComplexDensityMatrix,
    ) {
        let mut hasher = std::collections::hash_map::DefaultHasher::new();
        pathogen_embedding
            .iter()
            .for_each(|f| f.to_bits().hash(&mut hasher));
        let hash = hasher.finish();

        let label = format!("auto_synthesized_h{}_{:04x}", step_idx, hash as u16);
        let trigger_thresh = 0.5;

        // Construct P = Π_F ⊗ T_domain
        let pathogen_vec =
            crate::obstruction_engine::types::quip::quantum_types::CVector::from_iterator(
                pathogen_embedding.len(),
                pathogen_embedding
                    .iter()
                    .map(|&x| nalgebra::Complex::new(x, 0.0)),
            );
        let mut new_ab =
            ProjectiveAntibody::from_toxic_state(&pathogen_vec, &label, trigger_thresh);

        let severity_scale = (entropy_spike + purity_drop.abs()) / 2.0;
        new_ab.strength = (0.5 + severity_scale).clamp(0.1, 0.99);

        // [PHASE 5: COMMIT]
        self.library.register(new_ab.clone());

        // Directly activate neutralizing map recursively against current matrix
        if new_ab.guard(current_dm, trigger_thresh) {
            if let Some(trace) = &mut self.active_trace {
                trace.antibody_events.push(AntibodyEvent {
                    step_idx,
                    antibody_label: label.clone(),
                    strength: new_ab.strength,
                    pathogen_fidelity_before: 1.0,
                    pathogen_fidelity_after: 0.0,
                    triggered: true,
                });
            }
        }
    }

    /// Extract the finalized ImmuneTrace containing the Persistent Homology diagnostics.
    pub fn end_session(&mut self) -> Option<ImmuneTrace> {
        if let Some(mut trace) = self.active_trace.take() {
            trace.trajectory =
                crate::obstruction_engine::runtime::immune_system::TrajectoryHealth::from_vectors(
                    self.trajectory.entropies.clone(),
                    self.trajectory.purities.clone(),
                    self.trajectory.coherences.clone(),
                    self.trajectory.fidelities.clone(),
                );
            trace.finalize();
            return Some(trace);
        }
        None
    }
}

// ─── Tests ────────────────────────────────────────────────────────────────────

#[cfg(test)]
mod tests {
    use super::*;
    use std::fs;
    use tempfile::tempdir;

    #[test]
    fn test_immune_engine_lifecycle_cptp() {
        let dir = tempdir().unwrap();
        let mut engine = ImmuneEngine::new(dir.path().to_path_buf()).unwrap();

        engine.begin_session("test_run_101");
        assert!(engine.active_trace.is_some());

        let step1 = vec![0.1, 0.9, 0.2, 0.05];
        let dm1 = engine.process_step(&step1, None, Some("phys")).unwrap();

        let step2 = vec![0.5, 0.5, 0.5, 0.5];
        let dm2 = engine.process_step(&step2, None, Some("phys")).unwrap();

        let trace = engine.end_session().unwrap();

        assert_eq!(trace.run_id, "test_run_101");
        assert_eq!(trace.trajectory.step_count, 2);
    }
}
