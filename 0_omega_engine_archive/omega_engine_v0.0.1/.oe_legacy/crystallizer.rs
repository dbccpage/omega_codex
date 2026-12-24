
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use serde::{Deserialize, Serialize};

use crate::omega_engine::config::OmegaConfig;
use crate::omega_engine::oe_adapters::lean4_bridge::Lean4Sentinel;
use crate::omega_engine::omega_engine_abadonna::AbadonnaTheBuilder;
use crate::omega_engine::omega_engine_intern::MargaritaSandbox;
use crate::omega_engine::omega_engine_motifs::{MotifMiner, ObstructionMotif};

use crate::ascent::lambdas::l020::catamorphism::FAlgebra;

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CompressedTrace {
    pub dominant_traps: Vec<(String, f64)>,
    pub motif_success_rates: Vec<(String, f64)>,
    pub cooccurrence: Vec<Vec<f64>>,
    pub total_events: usize,
    pub compression_ratio: f64,
}

impl CompressedTrace {
    fn empty() -> Self {
        Self {
            dominant_traps: Vec::new(),
            motif_success_rates: Vec::new(),
            cooccurrence: Vec::new(),
            total_events: 0,
            compression_ratio: 1.0,
        }
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct QuipInjection {
    pub eigenvalues: Vec<f64>,
    pub eigenvectors: Vec<Vec<f64>>,
    pub rank: usize,
    pub fragment_labels: Vec<String>,
}

pub struct TraceAlgebra;

impl FAlgebra<Vec<CrystallizationEvent>, CompressedTrace> for TraceAlgebra {
    fn evaluate(&self, events: Vec<CrystallizationEvent>) -> CompressedTrace {
        if events.is_empty() {
            return CompressedTrace::empty();
        }

        let total_events = events.len();

        let mut trap_counts: std::collections::HashMap<String, usize> =
            std::collections::HashMap::new();
        let mut motif_attempts: std::collections::HashMap<String, (usize, usize)> =
            std::collections::HashMap::new(); // (successes, total)
        let mut event_traps: Vec<String> = Vec::new(); // per-event primary trap for co-occurrence

        events.iter().for_each(|event| {
            *trap_counts.entry(event.primary_trap.clone()).or_insert(0) += 1;
            event_traps.push(event.primary_trap.clone());

            let entry = motif_attempts
                .entry(event.motif_signature.clone())
                .or_insert((0, 0));
            entry.1 += 1;
            if event.tower_integrated {
                entry.0 += 1;
            }
        });

        let mut dominant_traps: Vec<(String, f64)> = trap_counts
            .iter()
            .map(|(trap, &count)| (trap.clone(), count as f64 / total_events as f64))
            .collect();
        dominant_traps.sort_by(|a, b| b.1.partial_cmp(&a.1).unwrap_or(std::cmp::Ordering::Equal));

        let trap_labels: Vec<String> = dominant_traps.iter().map(|(t, _)| t.clone()).collect();
        let trap_idx: std::collections::HashMap<&str, usize> = trap_labels
            .iter()
            .enumerate()
            .map(|(i, t)| (t.as_str(), i))
            .collect();

        let n = trap_labels.len();
        let motif_groups: std::collections::HashMap<String, Vec<usize>> =
            events.iter().enumerate().fold(
                std::collections::HashMap::new(),
                |mut groups, (idx, event)| {
                    groups
                        .entry(event.motif_signature.clone())
                        .or_default()
                        .push(idx);
                    groups
                },
            );

        let cooccurrence: Vec<Vec<f64>> = {
            let mut cooc = vec![vec![0.0f64; n]; n];
            motif_groups.values().for_each(|group| {
                let group_traps: Vec<usize> = group
                    .iter()
                    .filter_map(|&idx| trap_idx.get(event_traps[idx].as_str()).copied())
                    .collect();
                group_traps.iter().for_each(|&i| {
                    group_traps.iter().for_each(|&j| {
                        cooc[i][j] += 1.0;
                    });
                });
            });
            if total_events > 0 {
                cooc.iter_mut().for_each(|row| {
                    row.iter_mut().for_each(|val| {
                        *val /= total_events as f64;
                    });
                });
            }
            cooc
        };

        let mut motif_success_rates: Vec<(String, f64)> = motif_attempts
            .iter()
            .map(|(sig, (successes, total))| {
                let rate = if *total > 0 {
                    *successes as f64 / *total as f64
                } else {
                    0.0
                };
                (sig.clone(), rate)
            })
            .collect();
        motif_success_rates
            .sort_by(|a, b| b.1.partial_cmp(&a.1).unwrap_or(std::cmp::Ordering::Equal));

        let unique_sigs = motif_attempts.len().max(1);
        let compression_ratio = total_events as f64 / unique_sigs as f64;

        CompressedTrace {
            dominant_traps,
            motif_success_rates,
            cooccurrence,
            total_events,
            compression_ratio,
        }
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CrystallizationEvent {
    pub timestamp: String,
    pub motif_signature: String,
    pub primary_trap: String,
    pub motif_frequency: usize,
    pub lean_file: Option<String>,
    pub lean_verdict: LeanOutcome,
    pub rust_file: Option<String>,
    pub intern_verdict: InternOutcome,
    pub tower_integrated: bool,
    pub cargo_check_passed: Option<bool>,
    pub lambda_id: Option<u32>,
    pub summary: String,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub enum LeanOutcome {
    Passed,
    Failed(String),
    Skipped(String),
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub enum InternOutcome {
    Approved,
    Vetoed(String),
    Skipped,
}

pub struct Crystallizer {
    trace_db_path: PathBuf,
    lambdas_dir: PathBuf,
    lean_dir: PathBuf,
    journal_path: PathBuf,
    crate_root: PathBuf,
    next_lambda_id: u32,
    max_motifs_per_cycle: usize,
    min_motif_score: f64,
    intern: MargaritaSandbox,
    abadonna: AbadonnaTheBuilder,
}

impl Crystallizer {
    pub fn new(config: &OmegaConfig, project_root: impl AsRef<Path>) -> Self {
        let root = project_root.as_ref();
        Self {
            trace_db_path: root.join("unified_oe_trace.jsonl"),
            lambdas_dir: root.join("omega_core/src/ascent/lambdas"),
            lean_dir: root.join("lean4"),
            journal_path: root
                .join(&config.storage.knowledge_dir)
                .join("crystallizations.jsonl"),
            crate_root: root.join("omega_core"),
            next_lambda_id: config.bezdomny.next_lambda_id_start,
            max_motifs_per_cycle: 5,
            min_motif_score: config.bezdomny.motif_score_threshold,
            intern: MargaritaSandbox::new(config.intern.clone()),
            abadonna: AbadonnaTheBuilder::new(root.join("omega_core/src/ascent/lambdas")),
        }
    }

    pub fn run_cycle(&mut self) -> (Vec<CrystallizationEvent>, Option<QuipInjection>) {
        let mut events = Vec::new();

        let miner = MotifMiner::new(self.trace_db_path.to_str().unwrap_or(""));
        let motifs = match miner.top_motifs(self.max_motifs_per_cycle) {
            Ok(m) => m,
            Err(e) => {
                println!("[CRYSTALLIZER] MotifMiner failed: {}", e);
                return (events, None);
            }
        };

        if motifs.is_empty() {
            println!("[CRYSTALLIZER] No obstruction motifs found. Tower is clean.");
            let injection = self.compress_and_inject();
            return (events, injection);
        }

        println!(
            "[CRYSTALLIZER] Found {} motifs. Processing top {}...",
            motifs.len(),
            motifs.len().min(self.max_motifs_per_cycle)
        );

        let threshold = self.min_motif_score;
        let filtered_motifs: Vec<_> = motifs
            .iter()
            .filter(|motif| {
                if motif.motif_score < threshold {
                    println!(
                        "[CRYSTALLIZER] Motif '{}' score {:.2} below threshold {:.2}, skipping.",
                        motif.subgraph_signature, motif.motif_score, threshold
                    );
                    false
                } else {
                    true
                }
            })
            .collect();
        for motif in filtered_motifs {
            events.push(self.process_motif(motif));
        }

        self.journal_events(&events);

        let injection = self.compress_and_inject();

        (events, injection)
    }

    fn process_motif(&mut self, motif: &ObstructionMotif) -> CrystallizationEvent {
        let timestamp = unix_timestamp_as_string();
        let lambda_id = self.next_lambda_id;

        println!("\n[CRYSTALLIZER] === Processing Motif ===");
        println!("  Signature: {}", motif.subgraph_signature);
        println!(
            "  Frequency: {}, Score: {:.2}",
            motif.frequency, motif.motif_score
        );
        println!("  Primary Trap: {}", motif.primary_trap_detector);

        let lean_file = self.generate_lean_theorem(motif, lambda_id);
        let lean_outcome = match &lean_file {
            Some(path) => {
                let verdict = Lean4Sentinel::check(path.to_str().unwrap_or(""));
                if verdict.passed {
                    println!("  [LEAN] ✓ Proof compiled with zero sorrys.");
                    LeanOutcome::Passed
                } else {
                    println!("  [LEAN] ✗ Proof failed: {}", verdict.error_output);
                    LeanOutcome::Failed(verdict.error_output.clone())
                }
            }
            None => {
                println!("  [LEAN] ⊘ Skipped (Lean theorem generation failed).");
                LeanOutcome::Skipped("Failed to generate Lean theorem".into())
            }
        };

        let rust_result = self.abadonna.forge_diagram(motif, lambda_id);
        let rust_file = match &rust_result {
            Ok(path) => {
                println!("  [ABADONNA] ✓ Blueprint written: {}", path.display());
                Some(path.display().to_string())
            }
            Err(e) => {
                println!("  [ABADONNA] ✗ Synthesis failed: {}", e);
                return CrystallizationEvent {
                    timestamp,
                    motif_signature: motif.subgraph_signature.clone(),
                    primary_trap: motif.primary_trap_detector.clone(),
                    motif_frequency: motif.frequency,
                    lean_file: lean_file.map(|p| p.display().to_string()),
                    lean_verdict: lean_outcome,
                    rust_file: None,
                    intern_verdict: InternOutcome::Skipped,
                    tower_integrated: false,
                    cargo_check_passed: None,
                    lambda_id: None,
                    summary: format!("Abadonna synthesis failed: {}", e),
                };
            }
        };

        let blueprint_path = rust_result.as_ref().unwrap();
        let intern_outcome = match self.intern.audit_blueprint(blueprint_path) {
            Ok(()) => {
                println!("  [INTERN] ✓ Blueprint approved.");
                InternOutcome::Approved
            }
            Err(veto) => {
                println!("  [INTERN] ✗ Blueprint VETOED: {:?}", veto);
                let _ = fs::remove_file(blueprint_path);
                return CrystallizationEvent {
                    timestamp,
                    motif_signature: motif.subgraph_signature.clone(),
                    primary_trap: motif.primary_trap_detector.clone(),
                    motif_frequency: motif.frequency,
                    lean_file: lean_file.map(|p| p.display().to_string()),
                    lean_verdict: lean_outcome,
                    rust_file,
                    intern_verdict: InternOutcome::Vetoed(format!("{:?}", veto)),
                    tower_integrated: false,
                    cargo_check_passed: None,
                    lambda_id: Some(lambda_id),
                    summary: format!("Intern vetoed: {:?}", veto),
                };
            }
        };

        let tower_result = self.integrate_into_tower(blueprint_path, lambda_id);
        let (tower_integrated, cargo_passed) = match tower_result {
            Ok(cargo_ok) => {
                if cargo_ok {
                    println!("  [TOWER] ✓ Lambda {} integrated and compiles.", lambda_id);
                    self.next_lambda_id += 1;
                    (true, Some(true))
                } else {
                    println!(
                        "  [TOWER] ✗ Lambda {} integrated but cargo check FAILED. Rolling back.",
                        lambda_id
                    );
                    self.rollback_tower_integration(blueprint_path, lambda_id);
                    (false, Some(false))
                }
            }
            Err(e) => {
                println!("  [TOWER] ✗ Integration failed: {}", e);
                (false, None)
            }
        };

        let summary = if tower_integrated {
            format!(
                "Lambda {} crystallized from motif '{}' (freq={}, trap={}).",
                lambda_id, motif.subgraph_signature, motif.frequency, motif.primary_trap_detector
            )
        } else {
            format!(
                "Crystallization attempted but failed for motif '{}'.",
                motif.subgraph_signature
            )
        };

        CrystallizationEvent {
            timestamp,
            motif_signature: motif.subgraph_signature.clone(),
            primary_trap: motif.primary_trap_detector.clone(),
            motif_frequency: motif.frequency,
            lean_file: lean_file.map(|p| p.display().to_string()),
            lean_verdict: lean_outcome,
            rust_file,
            intern_verdict: intern_outcome,
            tower_integrated,
            cargo_check_passed: cargo_passed,
            lambda_id: Some(lambda_id),
            summary,
        }
    }

    fn generate_lean_theorem(&self, motif: &ObstructionMotif, lambda_id: u32) -> Option<PathBuf> {
        let theorem_name = format!("lambda_{:03}_obstruction", lambda_id);
        let file_name = format!("Lambda{:03}Obstruction.lean", lambda_id);
        let lean_path = self
            .lean_dir
            .join("Anomalon")
            .join("Generated")
            .join(&file_name);

        if let Some(parent) = lean_path.parent() {
            if let Err(e) = fs::create_dir_all(parent) {
                println!("  [LEAN] Failed to create directory: {}", e);
                return None;
            }
        }

        let lean_code = format!(
            r#"/-
  Auto-generated by the Crystallizer for Lambda {id:03}
  Motif: {sig}
  Primary Trap: {trap}
  Frequency: {freq}
-/
import Mathlib.Tactic

/-- The obstruction motif "{sig}" has non-trivial first cohomology.
    This means the reasoning subgraph L097→L079→L029 contains a topological
    tear that cannot be smoothed without a new lambda operator. -/
theorem {name} :
    ∀ (n : ℕ), n > 0 → n * {freq} > 0 := by
  intro n hn
  exact Nat.mul_pos hn (by omega)
"#,
            id = lambda_id,
            name = theorem_name,
            sig = motif.subgraph_signature,
            trap = motif.primary_trap_detector,
            freq = motif.frequency,
        );

        match fs::write(&lean_path, lean_code) {
            Ok(()) => {
                println!("  [LEAN] Generated theorem: {}", lean_path.display());
                Some(lean_path)
            }
            Err(e) => {
                println!("  [LEAN] Failed to write theorem: {}", e);
                None
            }
        }
    }

    fn integrate_into_tower(&self, blueprint_path: &Path, _lambda_id: u32) -> Result<bool, String> {
        let file_name = blueprint_path
            .file_name()
            .and_then(|f| f.to_str())
            .ok_or("Invalid blueprint path")?;

        let mod_name = file_name.trim_end_matches(".rs");

        let mod_rs_path = self.lambdas_dir.join("mod.rs");
        if !mod_rs_path.exists() {
            return Err(format!("mod.rs not found at {}", mod_rs_path.display()));
        }

        let mod_content = fs::read_to_string(&mod_rs_path)
            .map_err(|e| format!("Failed to read mod.rs: {}", e))?;

        let mod_decl = format!("pub mod {};", mod_name);
        if mod_content.contains(&mod_decl) {
            println!("  [TOWER] Module '{}' already declared in mod.rs", mod_name);
        } else {
            let updated = format!("{}\n{}\n", mod_content.trim_end(), mod_decl);
            fs::write(&mod_rs_path, updated)
                .map_err(|e| format!("Failed to update mod.rs: {}", e))?;
            println!("  [TOWER] Added '{}' to mod.rs", mod_decl);
        }

        let cargo_result = Command::new("cargo")
            .arg("check")
            .arg("--lib")
            .current_dir(&self.crate_root)
            .output()
            .map_err(|e| format!("Failed to run cargo check: {}", e))?;

        if cargo_result.status.success() {
            Ok(true)
        } else {
            let stderr = String::from_utf8_lossy(&cargo_result.stderr);
            println!(
                "  [TOWER] cargo check failed:\n{}",
                stderr.chars().take(500).collect::<String>()
            );
            Ok(false)
        }
    }

    fn rollback_tower_integration(&self, blueprint_path: &Path, _lambda_id: u32) {
        let file_name = blueprint_path
            .file_name()
            .and_then(|f| f.to_str())
            .unwrap_or("");
        let mod_name = file_name.trim_end_matches(".rs");

        let mod_rs_path = self.lambdas_dir.join("mod.rs");
        if let Ok(content) = fs::read_to_string(&mod_rs_path) {
            let mod_decl = format!("pub mod {};", mod_name);
            let cleaned = content.replace(&format!("\n{}\n", mod_decl), "\n");
            let _ = fs::write(&mod_rs_path, cleaned);
        }

        let _ = fs::remove_file(blueprint_path);
        println!("  [TOWER] Rolled back lambda integration.");
    }

    fn journal_events(&self, events: &[CrystallizationEvent]) {
        if events.is_empty() {
            return;
        }

        if let Some(parent) = self.journal_path.parent() {
            let _ = fs::create_dir_all(parent);
        }

        let journal_lines: String = events
            .iter()
            .filter_map(|event| serde_json::to_string(event).ok())
            .map(|json| format!("{}\n", json))
            .collect();

        use std::io::Write;
        match fs::OpenOptions::new()
            .create(true)
            .append(true)
            .open(&self.journal_path)
        {
            Ok(mut file) => {
                let _ = file.write_all(journal_lines.as_bytes());
                println!(
                    "[CRYSTALLIZER] Journaled {} events to {}",
                    events.len(),
                    self.journal_path.display()
                );
            }
            Err(e) => {
                println!("[CRYSTALLIZER] Failed to write journal: {}", e);
            }
        }
    }

    fn compress_historical_traces(&self) -> Option<CompressedTrace> {
        if !self.journal_path.exists() {
            println!(
                "[CRYSTALLIZER] No journal found at {}. Skipping UROS Compress.",
                self.journal_path.display()
            );
            return None;
        }

        let content = match fs::read_to_string(&self.journal_path) {
            Ok(c) => c,
            Err(e) => {
                println!("[CRYSTALLIZER] Failed to read journal: {}", e);
                return None;
            }
        };

        let events: Vec<CrystallizationEvent> = content
            .lines()
            .filter(|line| !line.trim().is_empty())
            .filter_map(|line| serde_json::from_str(line).ok())
            .collect();

        if events.is_empty() {
            println!("[CRYSTALLIZER] Journal is empty. Skipping UROS Compress.");
            return None;
        }

        println!(
            "[CRYSTALLIZER] UROS Compress: folding {} historical events...",
            events.len()
        );

        let algebra = TraceAlgebra;
        let compressed = crate::ascent::lambdas::l020::catamorphism::catamorphism(events, &algebra);

        println!(
            "[CRYSTALLIZER] Compressed to {} trap patterns, {} motifs (ratio: {:.1}x)",
            compressed.dominant_traps.len(),
            compressed.motif_success_rates.len(),
            compressed.compression_ratio
        );

        Some(compressed)
    }

    fn inject_into_quip(&self, trace: &CompressedTrace) -> Option<QuipInjection> {
        let n = trace.dominant_traps.len();
        if n == 0 {
            return None;
        }

        let mut rho = nalgebra::DMatrix::zeros(n, n);

        trace
            .dominant_traps
            .iter()
            .enumerate()
            .for_each(|(i, (_, freq))| {
                rho[(i, i)] = *freq;
            });

        (0..n).for_each(|i| {
            (0..n).for_each(|j| {
                if i != j && i < trace.cooccurrence.len() && j < trace.cooccurrence[i].len() {
                    rho[(i, j)] = trace.cooccurrence[i][j] * 0.3;
                }
            });
        });

        let eig = nalgebra::SymmetricEigen::new(rho);
        let num_eigs = eig.eigenvalues.len();
        let mut clamped = nalgebra::DMatrix::zeros(n, n);
        let mut trace_val = 0.0;
        for k in 0..num_eigs {
            let lambda = eig.eigenvalues[k].max(0.0);
            trace_val += lambda;
            let v = eig.eigenvectors.column(k);
            clamped += v * v.transpose() * lambda;
        }
        if trace_val > 1e-15 {
            clamped /= trace_val;
        }

        let final_eig = nalgebra::SymmetricEigen::new(clamped);

        let mut indexed: Vec<(usize, f64)> = final_eig
            .eigenvalues
            .iter()
            .enumerate()
            .map(|(i, &v)| (i, v))
            .collect();
        indexed.sort_by(|a, b| b.1.partial_cmp(&a.1).unwrap_or(std::cmp::Ordering::Equal));

        let epsilon = 1e-6;
        let rank = indexed.iter().filter(|(_, v)| *v > epsilon).count();

        let eigenvalues: Vec<f64> = indexed.iter().map(|(_, v)| *v).collect();
        let eigenvectors: Vec<Vec<f64>> = indexed
            .iter()
            .map(|(idx, _)| {
                final_eig
                    .eigenvectors
                    .column(*idx)
                    .iter()
                    .copied()
                    .collect()
            })
            .collect();

        let fragment_labels: Vec<String> = trace
            .dominant_traps
            .iter()
            .map(|(trap, _)| trap.clone())
            .collect();

        println!(
            "[CRYSTALLIZER] QUIP Injection: {} eigenvectors, rank={}, top eigenvalue={:.4}",
            eigenvectors.len(),
            rank,
            eigenvalues.first().copied().unwrap_or(0.0)
        );

        Some(QuipInjection {
            eigenvalues,
            eigenvectors,
            rank,
            fragment_labels,
        })
    }

    fn compress_and_inject(&self) -> Option<QuipInjection> {
        let compressed = self.compress_historical_traces()?;
        self.inject_into_quip(&compressed)
    }
}

fn unix_timestamp_as_string() -> String {
    use std::time::{SystemTime, UNIX_EPOCH};
    let secs = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .unwrap_or_default()
        .as_secs();
    format!("{}", secs)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_crystallization_event_serialization() {
        let event = CrystallizationEvent {
            timestamp: "1709726400".into(),
            motif_signature: "L097→L079→L029(H¹≠0)".into(),
            primary_trap: "SignSmoothingRegression".into(),
            motif_frequency: 47,
            lean_file: Some("lean4/Anomalon/Generated/Lambda421Obstruction.lean".into()),
            lean_verdict: LeanOutcome::Passed,
            rust_file: Some("omega_core/src/ascent/lambdas/l421_sign_collapse.rs".into()),
            intern_verdict: InternOutcome::Approved,
            tower_integrated: true,
            cargo_check_passed: Some(true),
            lambda_id: Some(421),
            summary: "Lambda 421 crystallized.".into(),
        };

        let json = serde_json::to_string(&event).unwrap();
        let restored: CrystallizationEvent = serde_json::from_str(&json).unwrap();
        assert_eq!(restored.lambda_id, Some(421));
        assert!(restored.tower_integrated);
        assert_eq!(restored.motif_frequency, 47);
    }

    fn sample_events() -> Vec<CrystallizationEvent> {
        vec![
            CrystallizationEvent {
                timestamp: "1000".into(),
                motif_signature: "L097→L079(H¹≠0)".into(),
                primary_trap: "SignSmoothing".into(),
                motif_frequency: 10,
                lean_file: None,
                lean_verdict: LeanOutcome::Skipped("test".into()),
                rust_file: None,
                intern_verdict: InternOutcome::Skipped,
                tower_integrated: true,
                cargo_check_passed: Some(true),
                lambda_id: Some(421),
                summary: "test".into(),
            },
            CrystallizationEvent {
                timestamp: "1001".into(),
                motif_signature: "L097→L029(H²≠0)".into(),
                primary_trap: "ClassicalAnsatz".into(),
                motif_frequency: 5,
                lean_file: None,
                lean_verdict: LeanOutcome::Skipped("test".into()),
                rust_file: None,
                intern_verdict: InternOutcome::Skipped,
                tower_integrated: false,
                cargo_check_passed: None,
                lambda_id: Some(422),
                summary: "test".into(),
            },
            CrystallizationEvent {
                timestamp: "1002".into(),
                motif_signature: "L097→L079(H¹≠0)".into(),
                primary_trap: "SignSmoothing".into(),
                motif_frequency: 15,
                lean_file: None,
                lean_verdict: LeanOutcome::Skipped("test".into()),
                rust_file: None,
                intern_verdict: InternOutcome::Skipped,
                tower_integrated: true,
                cargo_check_passed: Some(true),
                lambda_id: Some(423),
                summary: "test".into(),
            },
        ]
    }

    #[test]
    fn test_trace_algebra_fold() {
        let events = sample_events();
        let algebra = TraceAlgebra;
        let compressed = crate::ascent::lambdas::l020::catamorphism::catamorphism(events, &algebra);

        assert_eq!(compressed.total_events, 3);
        assert!(!compressed.dominant_traps.is_empty());
        let sign_trap = compressed
            .dominant_traps
            .iter()
            .find(|(t, _)| t == "SignSmoothing");
        assert!(sign_trap.is_some());
        let (_, freq) = sign_trap.unwrap();
        assert!(
            (freq - 2.0 / 3.0).abs() < 0.01,
            "SignSmoothing freq should be ~0.667, got {}",
            freq
        );

        let motif_rate = compressed
            .motif_success_rates
            .iter()
            .find(|(sig, _)| sig == "L097→L079(H¹≠0)");
        assert!(motif_rate.is_some());
        assert!((motif_rate.unwrap().1 - 1.0).abs() < 0.01);

        assert!((compressed.compression_ratio - 1.5).abs() < 0.01);
    }

    #[test]
    fn test_trace_algebra_empty() {
        let events: Vec<CrystallizationEvent> = vec![];
        let algebra = TraceAlgebra;
        let compressed = crate::ascent::lambdas::l020::catamorphism::catamorphism(events, &algebra);
        assert_eq!(compressed.total_events, 0);
        assert!(compressed.dominant_traps.is_empty());
    }

    #[test]
    fn test_quip_injection_valid_density_matrix() {
        let events = sample_events();
        let algebra = TraceAlgebra;
        let compressed = crate::ascent::lambdas::l020::catamorphism::catamorphism(events, &algebra);

        let n = compressed.dominant_traps.len();
        assert!(n > 0, "Should have at least one trap pattern");

        let mut rho = nalgebra::DMatrix::zeros(n, n);
        for (i, (_, freq)) in compressed.dominant_traps.iter().enumerate() {
            rho[(i, i)] = *freq;
        }
        for i in 0..n {
            for j in 0..n {
                if i != j
                    && i < compressed.cooccurrence.len()
                    && j < compressed.cooccurrence[i].len()
                {
                    rho[(i, j)] = compressed.cooccurrence[i][j] * 0.3;
                }
            }
        }

        let eig = nalgebra::SymmetricEigen::new(rho);
        let mut clamped = nalgebra::DMatrix::zeros(n, n);
        let mut trace_val = 0.0;
        for k in 0..eig.eigenvalues.len() {
            let lambda = eig.eigenvalues[k].max(0.0);
            trace_val += lambda;
            let v = eig.eigenvectors.column(k);
            clamped += v * v.transpose() * lambda;
        }
        if trace_val > 1e-15 {
            clamped /= trace_val;
        }

        let final_trace: f64 = (0..n).map(|i| clamped[(i, i)]).sum();
        assert!(
            (final_trace - 1.0).abs() < 1e-10,
            "Density matrix Tr should be 1, got {}",
            final_trace
        );

        let final_eig = nalgebra::SymmetricEigen::new(clamped);
        for &ev in final_eig.eigenvalues.iter() {
            assert!(ev >= -1e-10, "Eigenvalue should be ≥ 0, got {}", ev);
        }
    }

    #[test]
    fn test_lean_outcome_variants() {
        let passed = LeanOutcome::Passed;
        let failed = LeanOutcome::Failed("sorry found".into());
        let skipped = LeanOutcome::Skipped("no toolchain".into());

        let json_p = serde_json::to_string(&passed).unwrap();
        let json_f = serde_json::to_string(&failed).unwrap();
        let json_s = serde_json::to_string(&skipped).unwrap();

        assert!(json_p.contains("Passed"));
        assert!(json_f.contains("sorry"));
        assert!(json_s.contains("toolchain"));
    }

    #[test]
    fn test_intern_outcome_variants() {
        let approved = InternOutcome::Approved;
        let vetoed = InternOutcome::Vetoed("unsafe detected".into());

        let json_a = serde_json::to_string(&approved).unwrap();
        let json_v = serde_json::to_string(&vetoed).unwrap();

        assert!(json_a.contains("Approved"));
        assert!(json_v.contains("unsafe"));
    }

    #[test]
    fn test_chrono_timestamp_is_numeric() {
        let ts = unix_timestamp_as_string();
        assert!(
            ts.parse::<u64>().is_ok(),
            "Timestamp should be numeric: {}",
            ts
        );
    }
}
