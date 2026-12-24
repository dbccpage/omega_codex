//! --- yaml
//! title: omega_engine_uns
//! file_name: narrative_service.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/ascent/lambdas/l108/narrative_service.rs
//! status: Coal
//! invariance_level: Tier 9
//! logic_system: Narrative Formalization
//! substrate: Rust
//! lambda: L108
//! tower_address: ascent.lambdas.l108.narrative_service
//! content_hash: ce55987e68ac08a3cb52eca5d5b1ff76452a2e55630580fe18b7e4cb35fc198d
//! version: 2
//! ---
//! # Universal Narrative Service (UNS) - Rust Native Markdown Renderer
//!
//! The complete narrative of an Omega Machine cycle, rendered as a markdown document.
//!
//! ## Act Structure (15 Acts)
//!
//! - **Act 0**:  Hella's Hygiene Report (front door gate)
//! - **Act I**:  The Catalyst & Perception (prompt geometry)
//! - **Act II**: QUIP Report (density matrix)
//! - **Act III**: Forge Mini-SBE Report (reasoning graph, immune system, entropy gate)
//! - **Act IV**: Begemot - The Retinue Debate
//! - **Act V**:  Koroviev's Critique
//! - **Act VI**: Woland (Woland) - The Epistemic Sieve
//! - **Act VII**: Master - The Final Verdict
//! - **Act VIII**: SBE Report (post-execution density matrix)
//! - **Act IX**: Margarita's Report (sandbox evaluation)
//! - **Act X**: Intern's Report (failure pattern accumulation)
//! - **Act XI**: Bezdomny's Report (journal summaries)
//! - **Act XII**: Abadonna's Crystallization
//! - **Act XIII**: Pontius Pilate - Kernel Health & Tower Integrity
//! - **Act XIV**: Energy Auditor - Thermodynamic Solvency (end-of-cycle)

use crate::omega_engine::oe_infrastructure::motif_mining::{
    mine_motifs_internal, MotifMiningResult,
};
use crate::omega_engine::omega_engine_energy_auditor::EnergyAuditResult;
use crate::omega_engine::omega_engine_hella::CleaningReport;
use crate::omega_engine::omega_engine_omphalos::{OmphalosEngine, TowerAuditResult};
use crate::omega_engine::omega_engine_trace::EpistemicTrace;
use std::fs;
use std::path::{Path, PathBuf};
use std::time::{SystemTime, UNIX_EPOCH};

// ============================================================================
// NarrativePayload - bundles all optional data for the full narrative
// ============================================================================

/// All the optional data sources for a complete Universal Narrative.
/// Each field corresponds to the output of one engine in the Omega Machine cycle.
#[derive(Default)]
pub struct NarrativePayload<'a> {
    /// Act 0: Hella's front-door hygiene report
    pub hella_report: Option<&'a CleaningReport>,

    /// Act I: The original prompt text and Rust's perceived version
    pub original_prompt: Option<&'a str>,
    pub rust_perceived_prompt: Option<&'a str>,

    /// Act IV-VI: Round-by-round agent outputs (Begemot, Koroviev, Woland)
    pub monkey_output: Option<&'a str>,
    pub jester_output: Option<&'a str>,
    pub sentinel_output: Option<&'a str>,

    /// Act VII: Master verdict (rendered as string for now)
    pub curator_verdict: Option<&'a str>,

    /// Act IX: Margarita sandbox result
    pub margarita_report: Option<&'a str>,

    /// Act X: Intern's Report (pipeline audit, motif mining, proposed rules)
    pub intern_report: Option<&'a InternReport>,

    /// Act XI: Bezdomny's journal deltas
    pub bezdomny_report: Option<&'a BezdomnyJournalSummary>,

    /// Act XII: Abadonna crystallization path
    pub abadonna_output: Option<&'a str>,

    /// Act XIII: Pontius Pilate tower audit
    pub pontius_pilate_report: Option<&'a TowerAuditResult>,

    /// Act XIV: Energy Auditor thermodynamic solvency
    pub energy_report: Option<&'a EnergyAuditResult>,
}

/// Summary of Bezdomny's JSONL journals for Act XI.
#[derive(Debug, Clone, Default)]
pub struct BezdomnyJournalSummary {
    pub curator_journal_original_count: usize,
    pub curator_journal_new_count: usize,
    pub curator_journal_new_entries: Vec<String>,

    pub hardened_cache_original_count: usize,
    pub hardened_cache_new_count: usize,
    pub hardened_cache_new_entries: Vec<String>,

    pub prompt_fitness_original_count: usize,
    pub prompt_fitness_new_count: usize,
    pub prompt_fitness_new_entries: Vec<String>,
}

// ============================================================================
// InternReport — rich data for Act X
// ============================================================================

/// Record count for a single pipeline JSONL file.
#[derive(Debug, Clone, Default)]
pub struct PipelineFileAudit {
    pub label: String,
    pub filename: String,
    pub record_count: usize,
}

/// A single motif row with frequency, score, and antibody status.
#[derive(Debug, Clone)]
pub struct MotifRow {
    pub name: String,
    pub count: usize,
    pub score: f64,
    pub status: MotifStatus,
}

/// Antibody lifecycle status for a motif.
#[derive(Debug, Clone, PartialEq)]
pub enum MotifStatus {
    /// Frequency >= 3: antibody has been synthesized
    AntibodyActive,
    /// Frequency == 2: one more occurrence triggers synthesis
    NearSynthesis,
    /// Frequency == 1: watching
    Monitoring,
}

impl MotifStatus {
    fn label(&self) -> &'static str {
        match self {
            Self::AntibodyActive => "ANTIBODY ACTIVE",
            Self::NearSynthesis => "1 more -> synthesis",
            Self::Monitoring => "monitoring",
        }
    }
}

/// Proposed rule from recurring failure patterns.
#[derive(Debug, Clone)]
pub struct ProposedInternRule {
    pub motif: String,
    pub frequency: usize,
    pub proposal: String,
}

/// The Intern's Report: pipeline audit, motif mining, proposed rules.
#[derive(Debug, Clone, Default)]
pub struct InternReport {
    /// Integrity check results (pass/total)
    pub integrity_checks_passed: usize,
    pub integrity_checks_total: usize,
    pub integrity_notes: Vec<String>,

    /// Data Pipeline Audit: record counts per JSONL file
    pub pipeline_files: Vec<PipelineFileAudit>,
    /// Compost directory entry count
    pub compost_count: usize,
    /// Antibody directory entry count
    pub antibody_count: usize,

    /// Total traces scanned by motif mining
    pub total_traces: usize,
    /// Total traces with at least one failure mode
    pub total_failures: usize,
    /// Top motifs with frequency, score, antibody status
    pub motifs: Vec<MotifRow>,

    /// Proposed rules from high-frequency patterns
    pub proposed_rules: Vec<ProposedInternRule>,

    /// Raw motif mining result (for downstream use)
    pub raw_mining: Option<MotifMiningResult>,
}

/// Count non-empty lines in a JSONL file.
fn count_jsonl_records(path: &Path) -> usize {
    match fs::read_to_string(path) {
        Ok(content) => content.lines().filter(|l| !l.trim().is_empty()).count(),
        Err(_) => 0,
    }
}

/// Count files matching a glob pattern in a directory.
fn count_dir_entries(dir: &Path, extension: &str) -> usize {
    match fs::read_dir(dir) {
        Ok(entries) => entries
            .filter_map(|e| e.ok())
            .filter(|e| {
                e.path()
                    .extension()
                    .map(|ext| ext == extension)
                    .unwrap_or(false)
            })
            .count(),
        Err(_) => 0,
    }
}

impl InternReport {
    /// Build the Intern's Report from the filesystem.
    ///
    /// `courage_dir` is the root of the courage workspace (contains `.intelligence/`).
    /// `verdict_str` is the current run's verdict (e.g. "COMPOSTED", "PROMOTED").
    /// `run_id` is the current run ID (for compost file matching).
    pub fn build(courage_dir: &Path, verdict_str: &str, run_id: &str) -> Self {
        let mut report = InternReport::default();

        let knowledge_dir = courage_dir.join(".intelligence").join(".knowledge");
        let compost_dir = courage_dir.join(".compost");
        let antibody_dir = courage_dir.join(".intelligence").join(".antibodies");
        let trace_path = knowledge_dir.join("unified_oe_trace.jsonl");

        // ── Integrity Checks ──
        report.integrity_checks_total = 2;

        if trace_path.is_file() {
            report.integrity_checks_passed += 1;
            report.integrity_notes.push("Trace file exists".into());
        } else {
            report.integrity_notes.push("Trace file MISSING".into());
        }

        // Check if the verdict indicates composting (Falsified = COMPOSTED in Python terms)
        let is_composted = verdict_str == "COMPOSTED"
            || verdict_str.starts_with("Falsified");
        if is_composted {
            let has_compost = compost_dir.is_dir()
                && fs::read_dir(&compost_dir)
                    .map(|entries| {
                        entries.filter_map(|e| e.ok()).any(|e| {
                            e.file_name()
                                .to_string_lossy()
                                .starts_with(&format!("solve_{}", &run_id[..run_id.len().min(8)]))
                        })
                    })
                    .unwrap_or(false);
            if has_compost {
                report.integrity_checks_passed += 1;
                report.integrity_notes.push("Compost file exists".into());
            } else {
                report.integrity_notes.push("Compost file MISSING".into());
            }
        } else {
            report.integrity_checks_passed += 1;
            report
                .integrity_notes
                .push("No compost expected (verdict is not Falsified/COMPOSTED)".into());
        }

        // ── Data Pipeline Audit ──
        let pipeline_defs = [
            ("Traces", "unified_oe_trace.jsonl"),
            ("Journals", "master_journal.jsonl"),
            ("Fitness", "prompt_fitness.jsonl"),
            ("Genealogy", "prompt_genealogy.jsonl"),
        ];
        for (label, filename) in &pipeline_defs {
            let fpath = knowledge_dir.join(filename);
            report.pipeline_files.push(PipelineFileAudit {
                label: label.to_string(),
                filename: filename.to_string(),
                record_count: count_jsonl_records(&fpath),
            });
        }

        report.compost_count = count_dir_entries(&compost_dir, "json");
        report.antibody_count = count_dir_entries(&antibody_dir, "json");

        // ── Motif Mining ──
        if trace_path.is_file() {
            let mining = mine_motifs_internal(&trace_path);
            report.total_traces = mining.trace_count;
            report.total_failures = mining.fail_count;

            // Sort motifs by frequency (descending), take top 15
            let mut sorted: Vec<_> = mining.motif_counts.iter().collect();
            sorted.sort_by(|a, b| b.1.cmp(a.1));

            for (name, &count) in sorted.iter().take(15) {
                let score = count as f64 / mining.trace_count.max(1) as f64;
                let status = if count >= 3 {
                    MotifStatus::AntibodyActive
                } else if count == 2 {
                    MotifStatus::NearSynthesis
                } else {
                    MotifStatus::Monitoring
                };
                report.motifs.push(MotifRow {
                    name: name.to_string(),
                    count,
                    score,
                    status,
                });
            }

            // ── Proposed Rules ──
            for motif_row in &report.motifs {
                if motif_row.status == MotifStatus::AntibodyActive {
                    report.proposed_rules.push(ProposedInternRule {
                        motif: motif_row.name.clone(),
                        frequency: motif_row.count,
                        proposal: format!(
                            "RULE: Synthesize mutation antibody for `{}`. \
                             Observed {}x across {} traces (score {:.3}). \
                             Prompt should auto-evolve to suppress this failure mode.",
                            motif_row.name, motif_row.count, report.total_traces, motif_row.score
                        ),
                    });
                }
            }

            report.raw_mining = Some(mining);
        }

        report
    }
}

// ============================================================================
// UniversalNarrativeRenderer
// ============================================================================

pub struct UniversalNarrativeRenderer {
    pub output_dir: PathBuf,
    /// Root of the courage workspace (contains `.intelligence/`, `.compost/`).
    /// When set, the Intern's Report is automatically built from the filesystem.
    pub courage_dir: Option<PathBuf>,
}

impl UniversalNarrativeRenderer {
    pub fn new(output_dir: impl Into<PathBuf>) -> Self {
        Self {
            output_dir: output_dir.into(),
            courage_dir: None,
        }
    }

    /// Create a renderer that also knows the courage workspace root, enabling
    /// the Intern's Report (Act X) to auto-populate from the filesystem.
    pub fn with_courage_dir(
        output_dir: impl Into<PathBuf>,
        courage_dir: impl Into<PathBuf>,
    ) -> Self {
        Self {
            output_dir: output_dir.into(),
            courage_dir: Some(courage_dir.into()),
        }
    }

    /// Full 14-act render of an Omega Machine cycle.
    pub fn render_full(&self, trace: &EpistemicTrace, payload: &NarrativePayload) {
        let ts = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .unwrap()
            .as_secs();
        let morph_short: String = trace.morphism_id.chars().take(8).collect();
        let filename = format!("uns_{}_{}.md", ts, morph_short);
        let mut md = String::with_capacity(16384);

        md.push_str(&format!("# Universal Narrative - Timestamp: {}\n\n", ts));
        md.push_str(&format!("**Run ID:** `{}`\n", trace.morphism_id));
        md.push_str(&format!("**Problem ID:** `{}`\n", trace.problem_id));
        md.push_str(&format!("**Generation:** {}\n", trace.generation));
        md.push_str(&format!("**Trace Timestamp:** {}\n", trace.timestamp));
        md.push_str(&format!(
            "**Categorical Signature:** domain=`{}`, operation=`{}`, tier={}\n",
            trace.signature.domain, trace.signature.operation, trace.signature.tier
        ));
        if let Some(ref enrichment) = trace.signature.enrichment {
            md.push_str(&format!("**Enrichment:** `{}`\n", enrichment));
        }
        md.push_str("**Status:** COMPILED BY RUST NATIVE ENGINE\n\n");

        // ================================================================
        // ACT 0: HELLA'S HYGIENE REPORT
        // ================================================================
        md.push_str("---\n\n## Act 0: Hella's Hygiene Report\n\n");

        if let Some(report) = payload.hella_report {
            let emoji = if report.is_clean() { "PASS" } else { "WARN" };
            md.push_str(&format!("**Target:** `{}`\n", report.target));
            md.push_str(&format!(
                "**Status:** {} {} issue(s) detected\n\n",
                emoji,
                report.issue_count()
            ));

            if report.issues.is_empty() {
                md.push_str("> [!TIP]\n> The house is clean. Hella approves.\n\n");
            } else {
                md.push_str("| Line | Type | Description |\n|------|------|-------------|\n");
                report.issues.iter().for_each(|issue| {
                    md.push_str(&format!(
                        "| {} | `{}` | {} |\n",
                        issue.line_number, issue.issue_type, issue.description
                    ));
                });
                md.push('\n');
                let unused = report
                    .issues
                    .iter()
                    .filter(|i| i.issue_type == "UnusedImport")
                    .count();
                let yaml_err = report
                    .issues
                    .iter()
                    .filter(|i| i.issue_type == "InvalidYAML")
                    .count();
                if unused > 0 {
                    md.push_str(&format!("> [!WARNING]\n> **{} unused import(s)** detected. Dead code increases thermodynamic debt.\n\n", unused));
                }
                if yaml_err > 0 {
                    md.push_str(&format!("> [!CAUTION]\n> **{} YAML frontmatter error(s)**. Sovereign headers must parse cleanly.\n\n", yaml_err));
                }
            }
        } else {
            md.push_str("> [!NOTE]\n> Hella was not invoked for this run. Hygiene unchecked.\n\n");
        }

        // ================================================================
        // ACT I: THE CATALYST & PERCEPTION
        // ================================================================
        md.push_str("---\n\n## Act I: The Catalyst & Perception\n\n");

        md.push_str("### Original Prompt\n\n");
        if let Some(prompt) = payload.original_prompt {
            md.push_str(&format!("```\n{}\n```\n\n", prompt));
        } else if let Some(ref content) = trace.canonical_content {
            md.push_str(&format!("```\n{}\n```\n\n", content));
        } else {
            md.push_str("*No original prompt captured.*\n\n");
        }

        md.push_str("### Rust's Version of the Original Prompt\n\n");
        if let Some(rp) = payload.rust_perceived_prompt {
            md.push_str(&format!("```\n{}\n```\n\n", rp));
        } else {
            md.push_str("*Rust perception pass not yet wired.*\n\n");
        }

        md.push_str("### Perceived Prompt (Rust `perceive()`)\n\n");
        md.push_str(&format!(
            "- **Morphism Type:** {}\n",
            trace.geometry.morphism_type
        ));
        md.push_str(&format!(
            "- **Prompt Class:** {}\n",
            trace.geometry.prompt_class
        ));
        md.push_str(&format!("- **Entropy:** {:.4}\n", trace.geometry.entropy));
        md.push_str(&format!(
            "- **Coherence:** {:.4}\n",
            trace.geometry.coherence
        ));
        md.push_str(&format!(
            "- **Decidability:** {:.4}\n",
            trace.geometry.decidability
        ));
        md.push_str(&format!("- **Cost:** {:.4}\n", trace.geometry.cost));
        md.push_str(&format!("- **Novelty:** {:.4}\n", trace.geometry.novelty));
        md.push_str(&format!(
            "- **Intent Clarity:** {:.4}\n",
            trace.geometry.intent_clarity
        ));
        md.push_str(&format!(
            "- **Hostility:** {:.4}\n\n",
            trace.geometry.hostility
        ));

        // ================================================================
        // ACT II: QUIP REPORT
        // ================================================================
        md.push_str("---\n\n## Act II: QUIP Report\n\n");
        md.push_str("### QUIP\n\n");

        if let Some(cog_snap) = &trace.cognitive_state {
            if let Some(qs) = &cog_snap.quantum_state {
                md.push_str(&format!(
                    "- **Topological Entropy:** {:.4} bits\n",
                    qs.entropy
                ));
                md.push_str(&format!("- **State Purity:** {:.4}\n", qs.purity));
                md.push_str(&format!(
                    "- **Symmetry Group:** {}\n\n",
                    cog_snap.symmetry_group
                ));

                md.push_str("#### QUIP Density Matrix\n\n```math\n\\begin{bmatrix}\n");
                let rho = &qs.density_matrix().rho;
                let dim = rho.nrows();
                (0..dim).for_each(|r| {
                    let row: Vec<String> =
                        (0..dim).map(|c| format!("{:.3}", rho[(r, c)])).collect();
                    md.push_str(&format!("  {} \\\\\n", row.join(" & ")));
                });
                md.push_str("\\end{bmatrix}\n```\n\n");

                if let Some(svd) = nalgebra::SVD::try_new(rho.clone(), true, true, 1e-7, 100) {
                    let rank = svd.singular_values.iter().filter(|&&v| v > 1e-6).count();
                    let evals: Vec<String> = svd
                        .singular_values
                        .iter()
                        .map(|v| format!("{:.4}", v))
                        .collect();
                    md.push_str(&format!("- **Matrix Rank:** {}\n", rank));
                    md.push_str(&format!(
                        "- **Singular Values:** [{}]\n\n",
                        evals.join(", ")
                    ));
                }
            } else {
                md.push_str("> [!WARNING]\n> Classical State Detected! Density matrix collapsed or not supplied.\n\n");
            }
        } else {
            md.push_str(
                "> [!CAUTION]\n> `QuipState` is empty. The QUIP matrix failed to load.\n\n",
            );
        }

        // ================================================================
        // ACT III: FORGE MINI-SBE REPORT
        // ================================================================
        md.push_str("---\n\n## Act III: Forge Mini-SBE Report\n\n");

        md.push_str(&format!(
            "- **SBE Score:** {:.4}\n",
            trace.outcome.sbe_score
        ));
        md.push_str(&format!(
            "- **Epistemic Cost:** {:.4}\n\n",
            trace.outcome.epistemic_cost
        ));

        // Reasoning Graph from round traces
        if !trace.rounds.is_empty() {
            md.push_str("### Reasoning Graph\n\n");
            trace.rounds.iter().for_each(|round| {
                md.push_str(&format!(
                    "**Round {}** - {} ({})\n",
                    round.round_number, round.phase_label, round.round_label
                ));
                if !round.key_claims.is_empty() {
                    md.push_str("- Key Claims:\n");
                    round
                        .key_claims
                        .iter()
                        .for_each(|claim| md.push_str(&format!("  - {}\n", claim)));
                }
                if !round.assumptions_introduced.is_empty() {
                    md.push_str("- Assumptions Introduced:\n");
                    round
                        .assumptions_introduced
                        .iter()
                        .for_each(|a| md.push_str(&format!("  - {}\n", a)));
                }
                if !round.invariants_proposed.is_empty() {
                    md.push_str("- Invariants Proposed:\n");
                    round
                        .invariants_proposed
                        .iter()
                        .for_each(|inv| md.push_str(&format!("  - {}\n", inv)));
                }
                if !round.tests_suggested.is_empty() {
                    md.push_str("- Tests Suggested:\n");
                    round
                        .tests_suggested
                        .iter()
                        .for_each(|t| md.push_str(&format!("  - {}\n", t)));
                }
                if !round.competing_hypotheses.is_empty() {
                    md.push_str("- Competing Hypotheses:\n");
                    round.competing_hypotheses.iter().for_each(|h| {
                        md.push_str(&format!(
                            "  - {} (divergence: {:.3}, viability: {:.3})\n",
                            h.formulation, h.divergence_score, h.viability_estimate
                        ));
                    });
                    if let Some(idx) = round.dominant_path_index {
                        md.push_str(&format!("  - **Dominant path:** index {}\n", idx));
                    }
                }
                md.push_str(&format!(
                    "- Abstraction Level: {:.2} | Novelty: {:.2} | Constraint Density: {:.2}\n\n",
                    round.abstraction_level, round.novelty_score, round.constraint_density
                ));
            });

            md.push_str("#### Reasoning Graph Topology\n\n");
            md.push_str(&format!("- **Rounds:** {}\n", trace.rounds.len()));
            md.push_str(&format!(
                "- **Abstraction Drift Score:** {:.4}\n\n",
                trace.abstraction_drift_score
            ));

            md.push_str("#### Reasoning Graph Metadata\n\n");
            if let Some(ref fp) = trace.semantic_fingerprint {
                md.push_str(&format!(
                    "- **Attractor Signatures:** {}\n",
                    fp.attractor_signature.join(", ")
                ));
                md.push_str(&format!(
                    "- **Loop Probability:** {:.4}\n",
                    fp.loop_probability
                ));
                md.push_str(&format!(
                    "- **Orthodoxy Regression:** {:.4}\n\n",
                    fp.orthodoxy_regression_score
                ));
            } else {
                md.push_str("*No semantic fingerprint available.*\n\n");
            }
        } else {
            md.push_str("*No round traces recorded.*\n\n");
        }

        // Immune System Antibodies
        md.push_str("### Immune System Antibodies\n\n");
        if !trace.poison_phrases.is_empty() {
            md.push_str("**Poison Phrases Extracted:**\n");
            trace
                .poison_phrases
                .iter()
                .for_each(|pp| md.push_str(&format!("- `{}`\n", pp)));
            md.push('\n');
        } else {
            md.push_str("*No poison phrases extracted this cycle.*\n\n");
        }

        // Mini-SBE Density Matrix (same as QUIP for forge stage)
        md.push_str("### Forge Mini-SBE Density Matrix\n\n");
        md.push_str("*See Act II for the density matrix. Forge-stage rho is identical to the QUIP measurement.*\n\n");

        // Entropy Gate
        md.push_str("### Forge Mini-SBE Entropy Gate\n\n");
        if let Some(cog) = &trace.cognitive_state {
            md.push_str(&format!("- **Entropy:** {:.4} bits\n", cog.entropy));
            md.push_str(&format!("- **Coherence:** {:.4}\n\n", cog.coherence));
        } else {
            md.push_str("*No SBE measurement available.*\n\n");
        }

        // Ensemble Dynamics (Retinue inter-agent statistics)
        if let Some(ref ed) = trace.ensemble_dynamics {
            md.push_str("### Ensemble Dynamics\n\n");
            md.push_str("| Metric | Value |\n|--------|-------|\n");
            md.push_str(&format!(
                "| Monkey Divergence Score | {:.4} |\n",
                ed.monkey_divergence_score
            ));
            md.push_str(&format!(
                "| Jester Critique Density | {:.4} |\n",
                ed.jester_critique_density
            ));
            md.push_str(&format!(
                "| Sentinel Rejection Flags | {} |\n",
                ed.sentinel_rejection_flags
            ));
            md.push_str(&format!(
                "| Convergence Round | {} |\n\n",
                ed.convergence_round
                    .map(|r| r.to_string())
                    .unwrap_or_else(|| "N/A".into())
            ));
        }

        // Outcome Metrics (purity, fidelity, verdict detail)
        md.push_str("### Outcome Metrics\n\n");
        md.push_str("| Metric | Value |\n|--------|-------|\n");
        md.push_str(&format!("| SBE Score | {:.4} |\n", trace.outcome.sbe_score));
        md.push_str(&format!(
            "| Epistemic Cost | {:.4} |\n",
            trace.outcome.epistemic_cost
        ));
        md.push_str(&format!("| Purity | {:.4} |\n", trace.outcome.purity));
        md.push_str(&format!("| Fidelity | {:.4} |\n", trace.outcome.fidelity));
        md.push_str(&format!(
            "| Rounds Used | {} |\n",
            trace.outcome.rounds_used
        ));
        md.push_str(&format!(
            "| Human Validated | {} |\n",
            trace.outcome.human_validated
        ));
        md.push_str(&format!("| Verdict | `{:?}` |\n\n", trace.outcome.verdict));

        // ================================================================
        // ACT IV: BEGEMOT - THE RETINUE DEBATE
        // ================================================================
        md.push_str("---\n\n## Act IV: The Retinue Debate\n\n");
        md.push_str("### Monkey #1\n\n");
        if let Some(monkey) = payload.monkey_output {
            md.push_str(&format!("```\n{}\n```\n\n", monkey));
        } else {
            Self::render_phase_output(&mut md, trace, "Monkey");
        }

        // ================================================================
        // ACT V: KOROVIEV'S CRITIQUE
        // ================================================================
        md.push_str("---\n\n## Act V: Jester's Critique\n\n");
        if let Some(jester) = payload.jester_output {
            md.push_str(&format!("```\n{}\n```\n\n", jester));
        } else {
            Self::render_phase_output(&mut md, trace, "Jester");
        }

        // ================================================================
        // ACT VI: WOLAND (WOLAND) - THE EPISTEMIC SIEVE
        // ================================================================
        md.push_str("---\n\n## Act VI: The Epistemic Sieve\n\n");
        md.push_str("### Sentinel (Woland) Validation\n\n");
        if let Some(sentinel) = payload.sentinel_output {
            md.push_str(&format!("```\n{}\n```\n\n", sentinel));
        } else {
            Self::render_phase_output(&mut md, trace, "Sentinel");
        }

        if !trace.outcome.alerts.is_empty() {
            md.push_str("### Trap Alerts Fired\n\n");
            trace.outcome.alerts.iter().for_each(|alert| {
                md.push_str(&format!(
                    "- **{:?}** (Round {}): {}\n",
                    alert.detector, alert.round, alert.evidence
                ));
                if let Some(sub) = &alert.lambda_subgraph {
                    md.push_str(&format!("  - Lambda Subgraph: `{}`\n", sub));
                }
            });
            md.push('\n');
        }

        // ================================================================
        // ACT VII: MASTER - THE FINAL VERDICT
        // ================================================================
        md.push_str("---\n\n## Act VII: The Final Verdict\n\n");
        md.push_str("### Curator's Assessment\n\n");
        if let Some(verdict) = payload.curator_verdict {
            md.push_str(&format!("{}\n\n", verdict));
        } else {
            md.push_str("*Curator verdict not captured in this cycle.*\n\n");
        }

        // ================================================================
        // ACT VIII: SBE REPORT (POST-EXECUTION DENSITY MATRIX)
        // ================================================================
        md.push_str("---\n\n## Act VIII: SBE Report\n\n");
        md.push_str("### Post-Execution SBE Density Matrix\n\n");

        if let Some(cog) = &trace.cognitive_state {
            if let Some(qs) = &cog.quantum_state {
                let rho = &qs.density_matrix().rho;
                let dim = rho.nrows();
                md.push_str("```math\n\\begin{bmatrix}\n");
                (0..dim).for_each(|r| {
                    let row: Vec<String> =
                        (0..dim).map(|c| format!("{:.3}", rho[(r, c)])).collect();
                    md.push_str(&format!("  {} \\\\\n", row.join(" & ")));
                });
                md.push_str("\\end{bmatrix}\n```\n\n");
                md.push_str(&format!("- **Purity:** {:.4}\n", qs.purity));
                md.push_str(&format!("- **Entropy:** {:.4} bits\n\n", qs.entropy));
            } else {
                md.push_str("*Classical state - no density matrix.*\n\n");
            }
        } else {
            md.push_str("*No SBE measurement available.*\n\n");
        }

        // ================================================================
        // ACT IX: MARGARITA'S REPORT
        // ================================================================
        md.push_str("---\n\n## Act IX: Margarita's Report\n\n");
        if let Some(margarita) = payload.margarita_report {
            md.push_str(&format!("{}\n\n", margarita));
        } else {
            md.push_str("*Margarita sandbox was not invoked this cycle.*\n\n");
        }

        // ================================================================
        // ACT X: INTERN'S REPORT - FULL PIPELINE AUDIT & MOTIF MINING
        // ================================================================
        md.push_str("---\n\n## Act X: The Intern's Report\n\n");

        if let Some(intern) = payload.intern_report {
            // ── Integrity Checks ──
            intern.integrity_notes.iter().for_each(|note| {
                let icon = if note.contains("MISSING") {
                    "FAIL"
                } else {
                    "PASS"
                };
                md.push_str(&format!("- {} {}\n", icon, note));
            });
            md.push_str(&format!(
                "\n**Integrity:** {}/{} checks passed\n\n",
                intern.integrity_checks_passed, intern.integrity_checks_total
            ));

            // ── Data Pipeline Audit ──
            md.push_str("### Data Pipeline Audit\n\n");
            md.push_str("| Pipeline | File | Records |\n");
            md.push_str("|----------|------|---------|\n");
            intern.pipeline_files.iter().for_each(|pf| {
                md.push_str(&format!(
                    "| {} | `{}` | {} |\n",
                    pf.label, pf.filename, pf.record_count
                ));
            });
            md.push_str(&format!(
                "| Compost | `.compost/*.json` | {} |\n",
                intern.compost_count
            ));
            md.push_str(&format!(
                "| Antibodies | `.antibodies/*.json` | {} |\n\n",
                intern.antibody_count
            ));

            // ── Failure Pattern Accumulation ──
            md.push_str("### Failure Pattern Accumulation\n\n");

            if intern.total_traces > 0 {
                md.push_str(&format!(
                    "Mined **{}** traces ({} failures) from `unified_oe_trace.jsonl`.\n\n",
                    intern.total_traces, intern.total_failures
                ));
            }

            if !intern.motifs.is_empty() {
                md.push_str("| Motif (Failure Pattern) | Frequency | Score | Status |\n");
                md.push_str("|------------------------|-----------|-------|--------|\n");
                intern.motifs.iter().for_each(|m| {
                    md.push_str(&format!(
                        "| `{}` | {} | {:.3} | {} |\n",
                        m.name,
                        m.count,
                        m.score,
                        m.status.label()
                    ));
                });
                md.push('\n');
            } else if intern.total_traces > 0 {
                md.push_str("*No failure motifs found across traces.*\n\n");
            }

            // ── Proposed Rules ──
            if !intern.proposed_rules.is_empty() {
                md.push_str("### Proposed Rules\n\n");
                intern.proposed_rules.iter().for_each(|rule| {
                    md.push_str(&format!(
                        "- **`{}`** ({}x): {}\n",
                        rule.motif, rule.frequency, rule.proposal
                    ));
                });
                md.push('\n');
            }

            // ── Graph Motif Topology Summary (from raw mining) ──
            if let Some(ref mining) = intern.raw_mining {
                if !mining.graph_motifs.is_empty() {
                    md.push_str("### Graph Motif Topologies\n\n");
                    md.push_str("| Topology Signature | Count | Avg Purity | Topology Type |\n");
                    md.push_str("|--------------------|-------|------------|---------------|\n");
                    let mut sorted_motifs: Vec<_> = mining.graph_motifs.iter().collect();
                    sorted_motifs.sort_by(|a, b| b.1.count.cmp(&a.1.count));
                    sorted_motifs.iter().take(10).for_each(|(sig, gm)| {
                        let avg_pur = if gm.count > 0 {
                            gm.total_purity / gm.count as f64
                        } else {
                            0.0
                        };
                        md.push_str(&format!(
                            "| `{}` | {} | {:.4} | {} |\n",
                            sig, gm.count, avg_pur, gm.topology
                        ));
                    });
                    md.push('\n');
                }
            }
        } else {
            // Fallback: render from trace.failure_patterns (legacy behavior)
            md.push_str("### Failure Pattern Accumulation\n\n");
            if !trace.failure_patterns.is_empty() {
                md.push_str("| # | Failure Pattern |\n|---|----------------|\n");
                trace
                    .failure_patterns
                    .iter()
                    .enumerate()
                    .for_each(|(i, fp)| md.push_str(&format!("| {} | `{:?}` |\n", i + 1, fp)));
                md.push('\n');
            } else {
                md.push_str("*No failure patterns accumulated this cycle.*\n\n");
            }
            md.push_str("> [!NOTE]\n> InternReport was not populated. Run with `InternReport::build()` for full pipeline audit.\n\n");
        }

        // ── Trace-level Failure Patterns (always render, complements motif mining) ──
        if !trace.failure_patterns.is_empty() {
            md.push_str("### Current Cycle Trap Detectors\n\n");
            md.push_str("| # | Trap Detector |\n|---|---------------|\n");
            trace
                .failure_patterns
                .iter()
                .enumerate()
                .for_each(|(i, fp)| md.push_str(&format!("| {} | `{:?}` |\n", i + 1, fp)));
            md.push('\n');
        }

        // ================================================================
        // ACT XI: BEZDOMNY'S REPORT - JOURNAL SUMMARIES
        // ================================================================
        md.push_str("---\n\n## Act XI: Bezdomny's Report\n\n");
        if let Some(g) = payload.bezdomny_report {
            md.push_str("| Journal | Original Count | New Count | Delta |\n");
            md.push_str("|---------|---------------|-----------|-------|\n");
            md.push_str(&format!(
                "| `curator_journal.jsonl` | {} | {} | {} |\n",
                g.curator_journal_original_count,
                g.curator_journal_new_count,
                g.curator_journal_new_count as i64 - g.curator_journal_original_count as i64
            ));
            md.push_str(&format!(
                "| `hardened_prompt_cache.jsonl` | {} | {} | {} |\n",
                g.hardened_cache_original_count,
                g.hardened_cache_new_count,
                g.hardened_cache_new_count as i64 - g.hardened_cache_original_count as i64
            ));
            md.push_str(&format!(
                "| `prompt_fitness.jsonl` | {} | {} | {} |\n\n",
                g.prompt_fitness_original_count,
                g.prompt_fitness_new_count,
                g.prompt_fitness_new_count as i64 - g.prompt_fitness_original_count as i64
            ));

            if !g.curator_journal_new_entries.is_empty() {
                md.push_str("**New Curator Journal Entries:**\n");
                g.curator_journal_new_entries
                    .iter()
                    .for_each(|e| md.push_str(&format!("- {}\n", e)));
                md.push('\n');
            }
            if !g.hardened_cache_new_entries.is_empty() {
                md.push_str("**New Hardened Cache Entries:**\n");
                g.hardened_cache_new_entries
                    .iter()
                    .for_each(|e| md.push_str(&format!("- {}\n", e)));
                md.push('\n');
            }
            if !g.prompt_fitness_new_entries.is_empty() {
                md.push_str("**New Prompt Fitness Entries:**\n");
                g.prompt_fitness_new_entries
                    .iter()
                    .for_each(|e| md.push_str(&format!("- {}\n", e)));
                md.push('\n');
            }
        } else {
            md.push_str("*Bezdomny journal summary not available this cycle.*\n\n");
        }

        // ================================================================
        // ACT XII: ABADONNA'S CRYSTALLIZATION
        // ================================================================
        md.push_str("---\n\n## Act XII: Abadonna's Crystallization\n\n");
        if let Some(abadonna) = payload.abadonna_output {
            md.push_str(&format!("{}\n\n", abadonna));
        } else {
            md.push_str("*Abadonna did not crystallize a new Lambda this cycle.*\n\n");
        }

        // ================================================================
        // ACT XIII: PONTIUS PILATE - KERNEL HEALTH & TOWER INTEGRITY
        // ================================================================
        md.push_str("---\n\n## Act XIII: Pontius Pilate - Kernel Health\n\n");
        md.push_str("*Hunter - Prompter - Builder - Guard*\n\n");

        if let Some(tower) = payload.pontius_pilate_report {
            md.push_str(&OmphalosEngine::render_markdown(tower));
        } else {
            md.push_str("> [!NOTE]\n> Pontius Pilate was not invoked this cycle. Tower integrity unchecked.\n\n");
        }

        // ================================================================
        // ACT XIV: ENERGY AUDITOR - THERMODYNAMIC SOLVENCY
        // ================================================================
        md.push_str("---\n\n## Act XIV: Thermodynamic Solvency\n\n");
        md.push_str("*\"Every line of code must pay for its existence.\"*\n\n");

        if let Some(energy) = payload.energy_report {
            let verdict = if energy.passed {
                "SOLVENT"
            } else {
                "INSOLVENT"
            };
            md.push_str(&format!("**Verdict:** {}\n\n", verdict));

            md.push_str("| Metric | Value |\n|--------|-------|\n");
            md.push_str(&format!(
                "| Utility Ratio | **{:.2}%** ({}/{} LOC) |\n",
                energy.utility_ratio * 100.0,
                energy.useful_loc,
                energy.total_loc
            ));
            md.push_str(&format!(
                "| Energy Density | **{:.4}** |\n",
                energy.energy_density
            ));
            md.push_str(&format!(
                "| Waveform Collapses | {} |\n",
                energy.waveform_metrics.collapse_count
            ));
            md.push_str(&format!(
                "| Waveform Passthroughs | {} |\n",
                energy.waveform_metrics.passthrough_count
            ));
            md.push_str(&format!(
                "| Observation Ratio | {:.2}% |\n\n",
                energy.waveform_metrics.observation_ratio * 100.0
            ));

            if energy.parasite_functions.is_empty() {
                md.push_str("> [!TIP]\n> Zero parasite functions. All code pays its thermodynamic rent.\n\n");
            } else {
                md.push_str(&format!(
                    "### Parasite Functions: {}\n\n",
                    energy.parasite_functions.len()
                ));
                md.push_str("| Function | Line | Category | Reason |\n|----------|------|----------|--------|\n");
                energy.parasite_functions.iter().for_each(|p| {
                    md.push_str(&format!(
                        "| `{}` | {} | {:?} | {} |\n",
                        p.name, p.line_number, p.category, p.reason
                    ));
                });
                md.push_str("\n> [!WARNING]\n> Parasite functions consume cycles without producing useful output.\n\n");
            }

            if !energy.failure_reason.is_empty() {
                md.push_str(&format!(
                    "> [!CAUTION]\n> **Failure:** {}\n\n",
                    energy.failure_reason
                ));
            }
        } else {
            md.push_str("> [!NOTE]\n> Energy Auditor was not invoked. Thermodynamic solvency unchecked.\n\n");
        }

        // ================================================================
        // WRITE TO DISK
        // ================================================================
        if let Err(e) = fs::create_dir_all(&self.output_dir) {
            md.push_str(&format!(
                "> [!WARNING]\n> Failed to create output dir: {}\n\n",
                e
            ));
        }

        let file_path = self.output_dir.join(filename);
        let _ = fs::write(file_path, md);
    }

    // Helper: extract agent output from raw phase logs
    fn render_phase_output(md: &mut String, trace: &EpistemicTrace, agent: &str) {
        let phases: Vec<&crate::omega_engine::omega_engine_trace::PhaseLog> = trace
            .raw_phases
            .iter()
            .filter(|p| p.agent.to_lowercase().contains(&agent.to_lowercase()))
            .collect();

        if phases.is_empty() {
            md.push_str(&format!(
                "*No {} output captured in raw phases.*\n\n",
                agent
            ));
        } else {
            phases.iter().for_each(|phase| {
                md.push_str(&format!(
                    "**{} (Round {}, {}):**\n\n",
                    phase.agent, phase.iteration, phase.phase
                ));
                md.push_str(&format!("{}\n\n", phase.output_summary));
            });
        }
    }

    /// Backward-compatible: render with Hella + Energy Auditor (no payload struct).
    ///
    /// When `self.courage_dir` is set, automatically builds the Intern's Report
    /// from the filesystem so Act X is fully populated.
    pub fn render_trace_with_reports(
        &self,
        trace: &EpistemicTrace,
        hella_report: Option<&CleaningReport>,
        energy_report: Option<&EnergyAuditResult>,
    ) {
        // Auto-build InternReport when courage_dir is configured
        let intern = self.courage_dir.as_ref().map(|cdir| {
            let verdict_str = format!("{:?}", trace.outcome.verdict);
            InternReport::build(cdir, &verdict_str, &trace.morphism_id)
        });
        let payload = NarrativePayload {
            hella_report,
            energy_report,
            intern_report: intern.as_ref(),
            ..Default::default()
        };
        self.render_full(trace, &payload);
    }

    /// Backward-compatible: render with Hella only
    pub fn render_trace_with_hygiene(
        &self,
        trace: &EpistemicTrace,
        hella_report: Option<&CleaningReport>,
    ) {
        self.render_trace_with_reports(trace, hella_report, None);
    }

    /// Legacy render_trace (no optional data)
    pub fn render_trace(&self, trace: &EpistemicTrace) {
        self.render_trace_with_reports(trace, None, None);
    }
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;
    use std::fs;
    use std::path::PathBuf;

    /// Create a unique temp directory for test output.
    fn temp_output_dir(suffix: &str) -> PathBuf {
        let ts = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos();
        std::env::temp_dir().join(format!("uns_test_{}_{}", ts, suffix))
    }

    /// Construct a minimal valid EpistemicTrace via JSON deserialization.
    fn minimal_trace() -> EpistemicTrace {
        serde_json::from_value(serde_json::json!({
            "morphism_id": "test_morph_001",
            "problem_id": "test_problem_001",
            "generation": 1,
            "timestamp": "2026-03-17T00:00:00Z",
            "geometry": {
                "morphism_type": "Compute",
                "prompt_class": "Simple",
                "entropy": 0.5,
                "coherence": 0.8,
                "decidability": 0.9,
                "cost": 0.3,
                "novelty": 0.4
            },
            "signature": {
                "domain": "test_domain",
                "operation": "test_op",
                "tier": 1
            },
            "outcome": {
                "morphism_id": "test_morph_001",
                "problem_id": "test_problem_001",
                "sbe_score": 0.75,
                "verdict": {
                    "Falsified": {
                        "reason": "test falsification",
                        "primary_trap": null,
                        "known_dead_ends": [],
                        "uncertainty_statement": "test uncertainty"
                    }
                },
                "alerts": [],
                "rounds_used": 2,
                "human_validated": false,
                "timestamp": "2026-03-17T00:00:00Z",
                "epistemic_cost": 0.2,
                "purity": 0.9,
                "fidelity": 0.85
            }
        }))
        .expect("Failed to deserialize minimal EpistemicTrace")
    }

    /// Construct an EpistemicTrace with raw_phases for testing render_phase_output.
    fn trace_with_phases() -> EpistemicTrace {
        serde_json::from_value(serde_json::json!({
            "morphism_id": "test_morph_002",
            "problem_id": "test_problem_002",
            "generation": 1,
            "timestamp": "2026-03-17T00:00:00Z",
            "geometry": {
                "morphism_type": "Compute",
                "prompt_class": "Simple",
                "entropy": 0.5,
                "coherence": 0.8,
                "decidability": 0.9,
                "cost": 0.3,
                "novelty": 0.4
            },
            "signature": {
                "domain": "test_domain",
                "operation": "test_op",
                "tier": 1
            },
            "outcome": {
                "morphism_id": "test_morph_002",
                "problem_id": "test_problem_002",
                "sbe_score": 0.75,
                "verdict": {
                    "Falsified": {
                        "reason": "test falsification",
                        "primary_trap": null,
                        "known_dead_ends": [],
                        "uncertainty_statement": "test uncertainty"
                    }
                },
                "alerts": [],
                "rounds_used": 2,
                "human_validated": false,
                "timestamp": "2026-03-17T00:00:00Z",
                "epistemic_cost": 0.2,
                "purity": 0.9,
                "fidelity": 0.85
            },
            "phases": [
                {
                    "iteration": 1,
                    "round_label": "Round 1",
                    "phase": "Draft",
                    "agent": "Monkey",
                    "output_summary": "Monkey generated initial draft"
                },
                {
                    "iteration": 1,
                    "round_label": "Round 1",
                    "phase": "Critique",
                    "agent": "Jester",
                    "output_summary": "Jester critiqued the draft"
                },
                {
                    "iteration": 1,
                    "round_label": "Round 1",
                    "phase": "Validation",
                    "agent": "Sentinel",
                    "output_summary": "Sentinel validated"
                },
                {
                    "iteration": 2,
                    "round_label": "Round 2",
                    "phase": "Critique",
                    "agent": "Jester",
                    "output_summary": "Jester second pass"
                }
            ]
        }))
        .expect("Failed to deserialize trace with phases")
    }

    #[test]
    fn test_narrative_payload_default() {
        let payload = NarrativePayload::default();

        assert!(payload.hella_report.is_none());
        assert!(payload.original_prompt.is_none());
        assert!(payload.rust_perceived_prompt.is_none());
        assert!(payload.monkey_output.is_none());
        assert!(payload.jester_output.is_none());
        assert!(payload.sentinel_output.is_none());
        assert!(payload.curator_verdict.is_none());
        assert!(payload.margarita_report.is_none());
        assert!(payload.intern_report.is_none());
        assert!(payload.bezdomny_report.is_none());
        assert!(payload.abadonna_output.is_none());
        assert!(payload.pontius_pilate_report.is_none());
        assert!(payload.energy_report.is_none());
    }

    #[test]
    fn test_bezdomny_journal_summary_default() {
        let summary = BezdomnyJournalSummary::default();

        assert_eq!(summary.curator_journal_original_count, 0);
        assert_eq!(summary.curator_journal_new_count, 0);
        assert!(summary.curator_journal_new_entries.is_empty());

        assert_eq!(summary.hardened_cache_original_count, 0);
        assert_eq!(summary.hardened_cache_new_count, 0);
        assert!(summary.hardened_cache_new_entries.is_empty());

        assert_eq!(summary.prompt_fitness_original_count, 0);
        assert_eq!(summary.prompt_fitness_new_count, 0);
        assert!(summary.prompt_fitness_new_entries.is_empty());
    }

    #[test]
    fn test_render_trace_creates_file() {
        let output_dir = temp_output_dir("creates_file");
        let renderer = UniversalNarrativeRenderer::new(&output_dir);
        let trace = minimal_trace();

        renderer.render_trace(&trace);

        // Verify directory was created
        assert!(output_dir.exists(), "Output directory should exist");

        // Find the generated file (uns_*.md pattern)
        let entries: Vec<_> = fs::read_dir(&output_dir)
            .expect("Failed to read output dir")
            .filter_map(|e| e.ok())
            .filter(|e| e.path().extension().map(|ext| ext == "md").unwrap_or(false))
            .collect();

        assert_eq!(entries.len(), 1, "Should have created exactly one .md file");

        let file_name = entries[0].file_name();
        let name = file_name.to_string_lossy();
        assert!(
            name.starts_with("uns_"),
            "File name should start with 'uns_'"
        );
        assert!(name.ends_with(".md"), "File name should end with '.md'");

        // Cleanup
        let _ = fs::remove_dir_all(&output_dir);
    }

    #[test]
    fn test_render_trace_content_has_acts() {
        let output_dir = temp_output_dir("content_acts");
        let renderer = UniversalNarrativeRenderer::new(&output_dir);
        let trace = minimal_trace();

        renderer.render_trace(&trace);

        // Read the generated file
        let entries: Vec<_> = fs::read_dir(&output_dir)
            .expect("Failed to read output dir")
            .filter_map(|e| e.ok())
            .collect();

        assert!(!entries.is_empty(), "Should have at least one file");

        let content = fs::read_to_string(entries[0].path()).expect("Failed to read file");

        // Verify act headers are present
        assert!(
            content.contains("Act 0:"),
            "Content should contain Act 0 (Hella)"
        );
        assert!(
            content.contains("Act I:"),
            "Content should contain Act I (Catalyst)"
        );
        assert!(
            content.contains("Act II:"),
            "Content should contain Act II (QUIP)"
        );
        assert!(
            content.contains("Act III:"),
            "Content should contain Act III (Forge)"
        );
        assert!(
            content.contains("Act IV:"),
            "Content should contain Act IV (Retinue)"
        );
        assert!(
            content.contains("Act V:"),
            "Content should contain Act V (Jester)"
        );
        assert!(
            content.contains("Act VI:"),
            "Content should contain Act VI (Sieve)"
        );
        assert!(
            content.contains("Act VII:"),
            "Content should contain Act VII (Verdict)"
        );

        // Verify morphism ID is in content
        assert!(
            content.contains("test_morph_001"),
            "Content should contain morphism ID"
        );

        // Cleanup
        let _ = fs::remove_dir_all(&output_dir);
    }

    #[test]
    fn test_render_phase_output_filters_agent() {
        let trace = trace_with_phases();
        let mut md = String::new();

        // Test Monkey filter
        UniversalNarrativeRenderer::render_phase_output(&mut md, &trace, "Monkey");
        assert!(
            md.contains("Monkey generated initial draft"),
            "Should contain Monkey output"
        );
        assert!(
            !md.contains("Jester critiqued"),
            "Should NOT contain Jester output"
        );

        // Test Jester filter
        let mut md_jester = String::new();
        UniversalNarrativeRenderer::render_phase_output(&mut md_jester, &trace, "Jester");
        assert!(
            md_jester.contains("Jester critiqued"),
            "Should contain Jester first output"
        );
        assert!(
            md_jester.contains("Jester second pass"),
            "Should contain Jester second output"
        );
        assert!(
            !md_jester.contains("Monkey"),
            "Should NOT contain Monkey output"
        );

        // Test Sentinel filter
        let mut md_sentinel = String::new();
        UniversalNarrativeRenderer::render_phase_output(&mut md_sentinel, &trace, "Sentinel");
        assert!(
            md_sentinel.contains("Sentinel validated"),
            "Should contain Sentinel output"
        );

        // Test non-existent agent
        let mut md_none = String::new();
        UniversalNarrativeRenderer::render_phase_output(&mut md_none, &trace, "NonExistent");
        assert!(
            md_none.contains("No NonExistent output"),
            "Should indicate no output for non-existent agent"
        );
    }
}
