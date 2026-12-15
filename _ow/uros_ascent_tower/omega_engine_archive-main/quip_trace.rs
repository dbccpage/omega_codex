// Stubbed to replace missing engine::quip::prompt_geometry module
#[derive(Debug, Clone, Default)]
pub struct PromptGeometry {
    pub prompt_class: String,
    pub morphism_type: String,
    pub entropy: f64,
    pub coherence: f64,
    pub decidability: f64,
    pub hostility: f64,
    pub fingerprint: String,
}
impl PromptGeometry {
    pub fn status(&self) -> &'static str {
        "stubbed"
    }
}
pub fn perceive(_text: &str) -> PromptGeometry {
    PromptGeometry::default()
}
use crate::obstruction_engine::engines::complex_quantum_density_engine::ComplexQuantumDensityEngine;
use crate::obstruction_engine::observables::sbe::sbe_trace::SbeTrace;
use crate::obstruction_engine::runtime::trace::{PerceptionSnapshot, RunTrace, SbeSnapshot};
use crate::obstruction_engine::types::quantum_types::ComplexDensityMatrix;
use nalgebra::SymmetricEigen;

/// Trace component for Hella (Prompt Geometry)
pub struct HellaTrace {
    pub geometry: PromptGeometry,
}

impl HellaTrace {
    pub fn new(geometry: PromptGeometry) -> Self {
        Self { geometry }
    }

    pub fn render_markdown(&self) -> String {
        let status = self.geometry.status();
        format!(
            "### Perceived Prompt Geometry\n\
            | Metric | Value |\n\
            |--------|-------|\n\
            | Class | `{}` |\n\
            | Morphism | `{}` |\n\
            | Entropy | {:.4} |\n\
            | Coherence | {:.4} |\n\
            | Decidability | {:.4} |\n\
            | Hostility | {:.4} |\n\
            | Status | `{}` |\n",
            self.geometry.prompt_class,
            self.geometry.morphism_type,
            self.geometry.entropy,
            self.geometry.coherence,
            self.geometry.decidability,
            self.geometry.hostility,
            status
        )
    }
}

/// Trace component for the QUIP engine. Each engine emits its own unique trace,
/// serving as a section that glues to the global pipeline presheaf.
pub struct QuipTrace {
    pub dimension: usize,
    pub total_trace: f64,
    pub purity: f64,
    pub primary_secondary_dominance: f64,
    pub eigenvalues: Vec<f64>,
}

impl QuipTrace {
    /// Generate a trace report from a valid CPTP Density Matrix representation.
    pub fn new(dm: &ComplexDensityMatrix) -> Self {
        let block = dm.to_real_block();
        let sym_eigen = SymmetricEigen::new(block);

        let mut eigenvalues: Vec<f64> = sym_eigen.eigenvalues.iter().copied().collect();
        eigenvalues.sort_by(|a, b| b.partial_cmp(a).unwrap_or(std::cmp::Ordering::Equal));

        // Complex Density Matrix embedded as a real block matrix duplicates eigenvalues; take every other one.
        let unique_eigenvalues: Vec<f64> = eigenvalues.into_iter().step_by(2).collect();

        let total: f64 = unique_eigenvalues.iter().sum();
        let purity = ComplexQuantumDensityEngine::purity_complex(dm);

        let dominance = if unique_eigenvalues.len() >= 2 && total > 0.0 {
            (unique_eigenvalues[0] + unique_eigenvalues[1]) / total * 100.0
        } else {
            0.0
        };

        QuipTrace {
            dimension: dm.dim(),
            total_trace: total,
            purity,
            primary_secondary_dominance: dominance,
            eigenvalues: unique_eigenvalues,
        }
    }

    /// Render the structural trace log locally for this specific engine slice.
    pub fn render_markdown(&self) -> String {
        let mut out = String::new();
        let dim = self.dimension;

        out.push_str(&format!(
            "### QUIP Density Matrix Eigenvalues ({}-Dimensional)\n",
            dim
        ));
        out.push_str("| Index | Eigenvalue | Type / Dominance |\n");
        out.push_str("|-------|------------|------------------|\n");

        let total = self.total_trace;

        if total == 0.0 {
            return out; // Prevent division by zero mathematically.
        }

        for (i, &eig) in self.eigenvalues.iter().enumerate() {
            let percentage = (eig / total) * 100.0;

            let dominance = if i == 0 {
                "Primary (Dominant)"
            } else if i == 1 {
                "Secondary"
            } else if eig.abs() < 1e-6 {
                "Decorator (Noise/Nil)"
            } else {
                "Mixed state tail"
            };

            out.push_str(&format!(
                "| {:02} | {:.8} | {} ({:.2}%) |\n",
                i + 1,
                eig,
                dominance,
                percentage
            ));
        }

        out.push_str("\n");
        out.push_str(&format!(
            "**Total Trace (Probability Mass):** {:.8}\n",
            total
        ));
        out.push_str(&format!(
            "**Matrix Purity $Tr(\\rho^2)$:** {:.8}\n",
            self.purity
        ));
        out.push_str(&format!(
            "**Primary/Secondary Total Dominance:** {:.2}%\n",
            self.primary_secondary_dominance
        ));

        out
    }
}

pub fn generate_pipeline_trace(
    run_id: String,
    test_name: String,
    prompt: &str,
    print_narrative: bool,
) -> RunTrace {
    // 1. Create a 28-dimensional embedding from the trace string
    let mut quip_embed = vec![0.0f64; 28];
    for (i, b) in prompt.bytes().enumerate() {
        quip_embed[i % 28] += (b as f64) / 255.0;
    }

    // Normalize mapping to represent probabilities/amplitudes safely
    let sum_quip: f64 = quip_embed.iter().sum();
    if sum_quip > 0.0 {
        for v in quip_embed.iter_mut() {
            *v /= sum_quip;
        }
    }

    // 2. Generate the Pure State and Density Matrix (PIIS QUIP)
    let psi = ComplexQuantumDensityEngine::complex_state_from_embedding(&quip_embed, None)
        .expect("Failed to create complex pure state");

    let dm = ComplexDensityMatrix::from_pure_state(&psi);

    // 3. Perceive prompt geometry using Hella engine
    let geometry = perceive(prompt);
    let hella_trace = HellaTrace::new(geometry.clone());
    let rendered_hella = hella_trace.render_markdown();

    // 4. Create a 364-dimensional embedding for SBE using identical quip logic
    let mut sbe_embed = vec![0.0f64; 364];
    for (i, b) in prompt.bytes().enumerate() {
        sbe_embed[i % 364] += (b as f64) / 255.0;
    }

    let sum_sbe: f64 = sbe_embed.iter().sum();
    if sum_sbe > 0.0 {
        for v in sbe_embed.iter_mut() {
            *v /= sum_sbe;
        }
    }

    let sbe_psi = ComplexQuantumDensityEngine::complex_state_from_embedding(&sbe_embed, None)
        .expect("Failed to create complex pure state for SBE");
    let sbe_dm = ComplexDensityMatrix::from_pure_state(&sbe_psi);

    // 5. Generate SbeTrace with the 364D matrix
    let sbe_trace_obj = SbeTrace::new(&sbe_dm.rho);
    let rendered_sbe = sbe_trace_obj.render_markdown();

    // 6. Generate Trace Component via the formal QuipTrace construct
    let quip_trace = QuipTrace::new(&dm);
    let rendered_quip = quip_trace.render_markdown();

    // 7. Directly print standard narrative (simulating stdout stream)
    if print_narrative {
        println!(
            "{}\n\n{}\n\n{}",
            rendered_hella, rendered_sbe, rendered_quip
        );
    }

    // 8. Build and Return Architectural Trace Objects
    let sbe_snap = SbeSnapshot {
        checkpoint: "sbe_and_quip".to_string(),
        purity: sbe_trace_obj.purity,
        entropy_bits: sbe_trace_obj.entropy_bits,
        l1_coherence: sbe_trace_obj.l1_coherence,
        nonzero_eigenvalues: sbe_trace_obj
            .eigenvalues
            .iter()
            .filter(|x| x.abs() > 1e-6)
            .count(),
        total_eigenvalues: sbe_trace_obj.eigenvalues.len(),
        eigenvalue_spectrum: sbe_trace_obj.eigenvalues.clone(),
        top_coherences: vec![],
    };

    let perc_snap = PerceptionSnapshot {
        prompt_class: geometry.prompt_class.to_string(),
        morphism_type: geometry.morphism_type.to_string(),
        entropy: geometry.entropy,
        coherence: geometry.coherence,
        decidability: geometry.decidability,
        hostility: geometry.hostility,
    };

    RunTrace::new(
        run_id,
        format!(
            "{}",
            std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .unwrap()
                .as_secs()
        ),
        test_name,
        "QuipTestingModel".to_string(),
        geometry.fingerprint,
        prompt.len(),
        prompt.to_string(),
    )
    .with_perception(perc_snap)
    .with_quip_sbe(sbe_snap)
}

/// Generate a pipeline trace with per-CoT-step SBE density matrices and PIIS immune tracking.
///
/// Each reasoning step gets its own 364-dim density matrix. The ImmuneEngine runs
/// its 5-phase lifecycle (EVAL → MEASURE → GUARD → SYNTHESIZE → COMMIT) on every step.
/// Returns `(RunTrace, ImmuneTrace)` — both must be serialized by the caller.
pub fn generate_cot_pipeline_trace(
    run_id: String,
    test_name: String,
    prompt: &str,
    cot_steps: &[String],
    print_narrative: bool,
) -> (
    RunTrace,
    crate::obstruction_engine::runtime::immune_system::ImmuneTrace,
) {
    use crate::obstruction_engine::generators::immune_projector::ImmuneEngine;
    use crate::obstruction_engine::runtime::immune_system::ImmuneTrace;

    // 1. Build the base prompt-level trace (reuse existing logic)
    let geometry = perceive(prompt);

    let mut sbe_embed = vec![0.0f64; 364];
    prompt.bytes().enumerate().for_each(|(i, b)| {
        sbe_embed[i % 364] += (b as f64) / 255.0;
    });
    let sum_sbe: f64 = sbe_embed.iter().sum();
    if sum_sbe > 0.0 {
        sbe_embed.iter_mut().for_each(|v| *v /= sum_sbe);
    }
    let sbe_psi = ComplexQuantumDensityEngine::complex_state_from_embedding(&sbe_embed, None)
        .expect("Failed to create complex pure state for SBE");
    let sbe_dm = ComplexDensityMatrix::from_pure_state(&sbe_psi);
    let sbe_trace_obj = SbeTrace::new(&sbe_dm.rho);

    let forge_snap = SbeSnapshot {
        checkpoint: "forge_prompt".to_string(),
        purity: sbe_trace_obj.purity,
        entropy_bits: sbe_trace_obj.entropy_bits,
        l1_coherence: sbe_trace_obj.l1_coherence,
        nonzero_eigenvalues: sbe_trace_obj
            .eigenvalues
            .iter()
            .filter(|x| x.abs() > 1e-6)
            .count(),
        total_eigenvalues: sbe_trace_obj.eigenvalues.len(),
        eigenvalue_spectrum: sbe_trace_obj.eigenvalues.clone(),
        top_coherences: vec![],
    };

    // 2. Initialize PIIS
    let mut immune_engine = ImmuneEngine::new(std::path::PathBuf::from("."))
        .expect("Failed to initialize ImmuneEngine");
    immune_engine.begin_session(&run_id);

    // 3. Process each CoT step: SBE + PIIS
    let step_snapshots: Vec<SbeSnapshot> = cot_steps
        .iter()
        .enumerate()
        .map(|(idx, step_text)| {
            // Build 364-dim embedding for this step
            let mut step_embed = vec![0.0f64; 364];
            step_text.bytes().enumerate().for_each(|(i, b)| {
                step_embed[i % 364] += (b as f64) / 255.0;
            });
            let step_sum: f64 = step_embed.iter().sum();
            if step_sum > 0.0 {
                step_embed.iter_mut().for_each(|v| *v /= step_sum);
            }

            // Feed through PIIS (processes the embedding into density matrix internally)
            let _dm_result = immune_engine.process_step(&step_embed, None, Some("cot"));

            // Build SBE trace for this step
            let step_psi =
                ComplexQuantumDensityEngine::complex_state_from_embedding(&step_embed, None)
                    .expect("Failed to create step pure state");
            let step_dm = ComplexDensityMatrix::from_pure_state(&step_psi);
            let step_sbe = SbeTrace::new(&step_dm.rho);

            if print_narrative {
                println!("--- CoT Step {} SBE ---", idx);
                println!("{}", step_sbe.render_markdown());
            }

            SbeSnapshot {
                checkpoint: format!("cot_step_{}", idx),
                purity: step_sbe.purity,
                entropy_bits: step_sbe.entropy_bits,
                l1_coherence: step_sbe.l1_coherence,
                nonzero_eigenvalues: step_sbe
                    .eigenvalues
                    .iter()
                    .filter(|x| x.abs() > 1e-6)
                    .count(),
                total_eigenvalues: step_sbe.eigenvalues.len(),
                eigenvalue_spectrum: step_sbe.eigenvalues,
                top_coherences: vec![],
            }
        })
        .collect();

    // 4. Finalize immune session
    let immune_trace = immune_engine
        .end_session()
        .unwrap_or_else(|| ImmuneTrace::new(&run_id, chrono::Utc::now().to_rfc3339(), None));

    // 5. Build perception snapshot
    let perc_snap = PerceptionSnapshot {
        prompt_class: geometry.prompt_class.to_string(),
        morphism_type: geometry.morphism_type.to_string(),
        entropy: geometry.entropy,
        coherence: geometry.coherence,
        decidability: geometry.decidability,
        hostility: geometry.hostility,
    };

    // 6. Assemble RunTrace
    let mut run_trace = RunTrace::new(
        run_id.clone(),
        format!(
            "{}",
            std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .unwrap()
                .as_secs()
        ),
        test_name,
        "QuipTestingModel".to_string(),
        geometry.fingerprint,
        prompt.len(),
        prompt.to_string(),
    );
    run_trace.perception = perc_snap;
    run_trace.forge_sbe = Some(forge_snap);
    run_trace.step_sbe_snapshots = step_snapshots;
    run_trace.immune_ref = Some(run_id);
    run_trace.immune_status = Some(immune_trace.immune_verdict.status.to_string());
    run_trace.immune_anomaly_count = Some(immune_trace.immune_verdict.anomaly_count);
    run_trace.immune_antibodies_fired = Some(immune_trace.immune_verdict.antibodies_fired);

    (run_trace, immune_trace)
}
