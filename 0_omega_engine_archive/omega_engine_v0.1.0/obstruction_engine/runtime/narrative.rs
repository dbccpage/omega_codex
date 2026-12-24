//! # Unified Narrative System (UNS) — Markdown Renderer
//!
//! Renders a `RunTrace` into a rich Markdown narrative following the
//! 7-Act structure defined in `unified_narrative_system.md`.
//!
//! The narrative is the primary research instrument for understanding
//! *why* the engine succeeds or fails. Key features:
//!
//! - Full SBE density matrix display with eigenvalue spectra
//! - Off-diagonal coherence tables (the research gold)
//! - Evaluation graph topology
//! - Failure mode forensics
//! - Pharmacy action log

use crate::obstruction_engine::runtime::trace::{
    EvaluationGraph, ObstructionDiagnostics, RunTrace, SbeSnapshot,
};

/// Render a complete UNS narrative from a RunTrace.
pub fn render_narrative(trace: &RunTrace) -> Result<String, serde_json::Error> {
    let mut out = String::with_capacity(8192);

    render_header(&mut out, trace);
    render_act_i(&mut out, trace);
    render_act_ii(&mut out, trace);
    render_act_iii(&mut out, trace);
    render_act_iv(&mut out, trace);
    render_piis_summary(&mut out, trace);
    render_act_v(&mut out, trace);
    render_structural_analysis(&mut out, trace);
    render_obstruction_diagnostics(&mut out, trace);
    render_act_vii(&mut out, trace);
    render_phi_trajectory(&mut out, trace);
    render_pharmacy_log(&mut out, trace);

    Ok(out)
}

// ---------------------------------------------------------------------------
// Header
// ---------------------------------------------------------------------------

fn render_header(out: &mut String, trace: &RunTrace) {
    out.push_str(&format!("# Ω Narrative — {}\n\n", trace.timestamp_utc));
    out.push_str(&format!("**Run ID:** `{}`\n", trace.run_id));
    out.push_str(&format!("**Test:** `{}`\n", trace.test_name));
    out.push_str(&format!("**Model:** `{}`\n", trace.model));
    out.push_str(&format!("**Fingerprint:** `{}`\n", trace.fingerprint));
    out.push_str(&format!(
        "**Prompt Length:** {} tokens\n",
        trace.prompt_length
    ));
    out.push_str(&format!("**Stages:** {}\n", trace.stages.len()));
    out.push_str(&format!(
        "**Verdict:** **{}** (ε={:.4}, q={:.4})\n\n",
        trace.verdict.verdict, trace.verdict.epistemic_value, trace.verdict.quality
    ));

    if let Some(ref ver) = trace.system_version {
        out.push_str(&format!("**System:** `{}`", ver));
    }
    if let Some(ref th) = trace.tower_hash {
        out.push_str(&format!(" | **Tower:** `{}`", th));
    }
    if let Some(n) = trace.tower_lambda_count {
        out.push_str(&format!(" | **Lambdas:** {}", n));
    }
    if let Some(ref ah) = trace.antibody_set_hash {
        out.push_str(&format!(" | **Antibodies:** `{}`", ah));
    }
    out.push_str("\n\n---\n\n");
}

// ---------------------------------------------------------------------------
// Act I: The Catalyst & Perception
// ---------------------------------------------------------------------------

fn render_act_i(out: &mut String, trace: &RunTrace) {
    out.push_str("## Act I — The Catalyst & Perception\n\n");

    out.push_str("### Original Prompt\n\n");
    out.push_str("```\n");
    out.push_str(&trace.prompt_text);
    out.push_str("\n```\n\n");

    // Perception table
    let p = &trace.perception;
    out.push_str("### Perceived Prompt Geometry\n\n");
    out.push_str("| Metric | Value |\n");
    out.push_str("|--------|-------|\n");
    out.push_str(&format!("| Prompt Class | `{}` |\n", p.prompt_class));
    out.push_str(&format!("| Morphism Type | `{}` |\n", p.morphism_type));
    out.push_str(&format!("| Entropy | {:.4} |\n", p.entropy));
    out.push_str(&format!("| Coherence | {:.4} |\n", p.coherence));
    out.push_str(&format!("| Decidability | {:.4} |\n", p.decidability));
    out.push_str(&format!("| Hostility | {:.4} |\n", p.hostility));
    out.push('\n');

    //QUIP
    if let Some(ref sbe) = trace.quip_sbe {
        render_sbe_section(out, sbe, "QUIP SBE — Quantum Purity Checkpoint");
    }

    // Forge SBE
    if let Some(ref sbe) = trace.forge_sbe {
        render_sbe_section(out, sbe, "Forge SBE — Input Prompt Density Matrix");
    }

    out.push_str("---\n\n");
}

// ---------------------------------------------------------------------------
// Act II: Model & Evaluation Graph
// ---------------------------------------------------------------------------

fn render_act_ii(out: &mut String, trace: &RunTrace) {
    out.push_str("## Act II — Generation & Evaluation Structure\n\n");

    out.push_str(&format!("**Model:** `{}`\n\n", trace.model));

    if let Some(ref graph) = trace.evaluation_graph {
        render_evaluation_graph(out, graph);
    }

    out.push_str("---\n\n");
}

// ---------------------------------------------------------------------------
// Act III: Epistemic Sieve & SBE
// ---------------------------------------------------------------------------

fn render_act_iii(out: &mut String, trace: &RunTrace) {
    out.push_str("## Act III — Epistemic Sieve & Verification\n\n");

    // Sieve Main-SBE
    if let Some(ref sbe) = trace.sieve_sbe {
        render_sbe_section(out, sbe, "Sieve Main-SBE — Output Density Matrix");
    }

    out.push_str("---\n\n");
}

// ---------------------------------------------------------------------------
// Act V: The Final Verdict
// ---------------------------------------------------------------------------

fn render_act_v(out: &mut String, trace: &RunTrace) {
    out.push_str("## Act V — The Final Verdict\n\n");

    let v = &trace.verdict;
    out.push_str(&format!("### **{}**\n\n", v.verdict));
    out.push_str(&format!(
        "- **Epistemic Value:** {:.4}\n",
        v.epistemic_value
    ));
    out.push_str(&format!("- **Quality:** {:.4}\n", v.quality));

    if !v.evaluation.is_empty() {
        out.push_str("\n#### Evaluation\n\n");
        // Truncate very long evaluations for readability
        let display_evaluation = if v.evaluation.len() > 2000 {
            format!("{}…\n\n*(truncated to 2000 chars)*", &v.evaluation[..2000])
        } else {
            v.evaluation.clone()
        };
        out.push_str(&display_evaluation);
        out.push_str("\n\n");
    }

    if !v.failure_modes.is_empty() {
        out.push_str("#### Failure Modes\n\n");
        v.failure_modes.iter().for_each(|fm| {
            out.push_str(&format!("- `{}`\n", fm));
        });
        out.push('\n');
    }

    out.push_str("---\n\n");
}

fn render_act_vii(_out: &mut String, _trace: &RunTrace) {
    // Removed motifs_detected display, superseded by PIIS motifs inside ImmuneTrace.
}

// ---------------------------------------------------------------------------
// Phi Trajectory
// ---------------------------------------------------------------------------

fn render_phi_trajectory(out: &mut String, trace: &RunTrace) {
    if trace.stages.is_empty() {
        return;
    }

    out.push_str("## Φ Trajectory — Pipeline Stages\n\n");
    out.push_str("| # | Stage | Φ Before | Φ After | Origin |\n");
    out.push_str("|---|-------|----------|---------|--------|\n");

    trace.stages.iter().enumerate().for_each(|(i, s)| {
        let phi_b = s
            .phi_before
            .map_or("—".to_string(), |v| format!("{:.6}", v));
        let phi_a = s.phi_after.map_or("—".to_string(), |v| format!("{:.6}", v));
        out.push_str(&format!(
            "| {} | {} | {} | {} | `{}` |\n",
            i + 1,
            s.stage,
            phi_b,
            phi_a,
            s.code_origin
        ));
    });
    out.push('\n');

    // Render stage details
    trace.stages.iter().enumerate().for_each(|(i, s)| {
        if s.details != serde_json::Value::Null {
            out.push_str(&format!("### Stage {} Details: {}\n\n", i + 1, s.stage));
            // Safe to unwrap since we're checking for Null above
            if let Ok(pretty) = serde_json::to_string_pretty(&s.details) {
                out.push_str("```json\n");
                out.push_str(&pretty);
                out.push_str("\n```\n\n");
            }
        }
    });

    out.push_str("---\n\n");
}

fn render_pharmacy_log(_out: &mut String, _trace: &RunTrace) {
    // Removed pharmacy_actions display, superseded by PIIS logic.
}

// ---------------------------------------------------------------------------
// Structural Analysis (Φ₁ / B / Coercion / Fabrication)
// ---------------------------------------------------------------------------

fn render_structural_analysis(out: &mut String, trace: &RunTrace) {
    // Only render if structural data is populated
    if trace.structural_phi_1.is_none() {
        return;
    }

    out.push_str("## 🔬 Structural Analysis — Φ₁ / B\n\n");

    out.push_str("| Signal | Value |\n");
    out.push_str("|--------|-------|\n");

    if let Some(phi_1) = trace.structural_phi_1 {
        out.push_str(&format!("| **Φ₁** (obstruction) | {:.4} |\n", phi_1));
    }
    if let Some(c2) = trace.structural_c2 {
        out.push_str(&format!("| **C₂** (coherence) | {:.4} |\n", c2));
    }
    if let Some(b) = trace.structural_b_score {
        out.push_str(&format!("| **B** (Φ₁ × C₂) | {:.4} |\n", b));
    }
    if let Some(coercions) = trace.structural_coercion_events {
        out.push_str(&format!("| Coercion Events | {} |\n", coercions));
    }
    if let Some(fab) = trace.structural_fabrication_detected {
        let fab_str = if fab { "⚠ YES" } else { "✔ No" };
        out.push_str(&format!("| Fabrication Detected | {} |\n", fab_str));
    }
    if let Some(repairs) = trace.structural_declared_repairs {
        out.push_str(&format!("| Declared Repairs | {} |\n", repairs));
    }
    if let Some(lifts) = trace.structural_lifts_used {
        out.push_str(&format!("| Lifts Used | {} |\n", lifts));
    }
    if let Some(ref b_types) = trace.structural_b_types {
        if b_types.is_empty() {
            out.push_str("| B Type | ✔ None |\n");
        } else {
            out.push_str(&format!("| B Type | ⚠ {} |\n", b_types.join(", ")));
        }
    }

    out.push_str("\n---\n\n");
}

// ---------------------------------------------------------------------------
// Obstruction Diagnostics (Φ₁ / Γ₂ / Ξ Pipeline)
// ---------------------------------------------------------------------------

fn render_obstruction_diagnostics(out: &mut String, trace: &RunTrace) {
    let diag = match &trace.obstruction_diagnostics {
        Some(d) => d,
        None => return,
    };

    out.push_str("## ΦΓΞ Obstruction Diagnostics\n\n");

    let phi_status = if diag.phi1_pass {
        "✔ PASS"
    } else {
        "⚠ FAIL"
    };

    out.push_str("| Signal | Value | Interpretation |\n");
    out.push_str("|--------|-------|----------------|\n");
    out.push_str(&format!(
        "| **Φ₁** (acceptance) | {:.6} | {} |\n",
        diag.phi1_value, phi_status
    ));
    out.push_str(&format!(
        "| **mean(a)** (baseline) | {:.6} | — |\n",
        diag.cochain_mean
    ));
    out.push_str(&format!(
        "| **Γ₂** (MC residual) | {:.6} | {} |\n",
        diag.gamma2,
        if diag.gamma2 < 0.01 {
            "stable"
        } else if diag.gamma2 < 0.1 {
            "moderate"
        } else {
            "⚠ high"
        }
    ));
    out.push_str(&format!(
        "| **Ξ_raw** (coherence) | {:.6} | {} |\n",
        diag.xi_raw,
        if diag.xi_raw > 0.5 {
            "coherent"
        } else if diag.xi_raw > 0.0 {
            "weak"
        } else {
            "oscillatory"
        }
    ));
    out.push_str(&format!(
        "| **Ξ_norm** (normalized) | {:.6} | — |\n",
        diag.xi_norm
    ));
    out.push_str(&format!(
        "| **trace length** | {} | — |\n",
        diag.trace_length
    ));
    out.push_str(&format!(
        "| **sign_flips** | {} | {} |\n",
        diag.sign_flips,
        if diag.sign_flips <= 1 {
            "monotonic"
        } else if diag.sign_flips <= 3 {
            "moderate"
        } else {
            "⚠ oscillatory"
        }
    ));
    out.push_str(&format!(
        "| **phase_valid** | {} | {} |\n",
        if diag.phase_valid {
            "✔ true"
        } else {
            "⚠ FALSE"
        },
        if diag.phase_valid {
            "EXPAND* → CONTRACT* pattern"
        } else {
            "re-expansion after contraction"
        }
    ));
    out.push_str(&format!(
        "| **phase_valid (gated)** | {} | {} |\n",
        if diag.phase_valid_gated {
            "✔ true"
        } else {
            "⚠ FALSE"
        },
        if diag.phase_valid_gated {
            "valid (semantic gating applied)"
        } else {
            "structural violation persists"
        }
    ));
    out.push_str(&format!(
        "| **task_shifts** | {} | τ_sem = {:.2} |\n",
        diag.task_shift_count, diag.tau_sem
    ));

    // Per-transition entropy delta + semantic similarity table
    if !diag.entropy_deltas.is_empty() {
        out.push_str("\n### Phase Transition Log\n\n");
        out.push_str(&format!(
            "Phase threshold: θ = {:.4} | Semantic threshold: τ_sem = {:.4}\n\n",
            diag.phase_threshold, diag.tau_sem
        ));
        out.push_str("| Transition | ΔS | Phase | cos(ψ_i,ψ_{i+1}) | Task Shift | Gated |\n");
        out.push_str("|------------|------|-------|-------------------|------------|-------|\n");
        for (i, (&ds, label)) in diag
            .entropy_deltas
            .iter()
            .zip(diag.phase_labels.iter())
            .enumerate()
        {
            let icon = match label.as_str() {
                "EXPAND" => "📈",
                "CONTRACT" => "📉",
                _ => "➡️",
            };
            let sim = diag
                .semantic_similarities
                .get(i)
                .copied()
                .unwrap_or(f64::NAN);
            let is_shift = diag.task_shifts.get(i).copied().unwrap_or(false);
            let shift_icon = if is_shift { "🔀 YES" } else { "—" };

            // Was this transition gated? (Contract→Expand exempted by task shift)
            let was_gated = label == "EXPAND" && is_shift && !diag.phase_valid;
            let gate_icon = if was_gated { "✔ gated" } else { "—" };

            out.push_str(&format!(
                "| Step {} → {} | {:+.4} | {} {} | {:.4} | {} | {} |\n",
                i,
                i + 1,
                ds,
                icon,
                label,
                sim,
                shift_icon,
                gate_icon
            ));
        }
        out.push_str("\n");
    }

    // Boundary Audit section
    out.push_str("\n### Boundary Audit (Γ₂ split)\n\n");
    out.push_str("| Metric | Value | Interpretation |\n");
    out.push_str("|--------|-------|----------------|\n");
    out.push_str(&format!(
        "| **B_max** | {:.4} | {} |\n",
        diag.b_max,
        if diag.b_max > 0.1 {
            "significant spike"
        } else if diag.b_max > 0.01 {
            "moderate"
        } else {
            "no spike"
        }
    ));
    out.push_str(&format!(
        "| **boundary_idx** | Step {} → {} | {} |\n",
        diag.boundary_idx,
        diag.boundary_idx + 1,
        if diag.boundary_at_final {
            "✔ at final step"
        } else {
            "⚠ early/interior"
        }
    ));
    out.push_str(&format!(
        "| **boundary_count** | {} | {} |\n",
        diag.boundary_count,
        if diag.boundary_count <= 1 {
            "clean"
        } else {
            "⚠ fragmented"
        }
    ));
    out.push_str(&format!(
        "| **Γ₂_smooth** | {:.6} | {} |\n",
        diag.gamma2_smooth,
        if diag.gamma2_smooth < 0.01 {
            "stable interior"
        } else if diag.gamma2_smooth < 0.1 {
            "moderate interior variation"
        } else {
            "⚠ unstable interior"
        }
    ));
    out.push_str(&format!(
        "| **good_trace** | {} | {} |\n",
        if diag.good_trace_signature {
            "✔ YES"
        } else {
            "✘ NO"
        },
        if diag.good_trace_signature {
            "stable interior + single final boundary"
        } else {
            "structural issue detected"
        }
    ));

    out.push_str("\n---\n\n");
}

// ---------------------------------------------------------------------------
// Act IV: Per-Step CoT Density Matrices
// ---------------------------------------------------------------------------

fn render_act_iv(out: &mut String, trace: &RunTrace) {
    if trace.step_sbe_snapshots.is_empty() {
        return;
    }

    out.push_str("## Act IV — CoT Step Density Matrices\n\n");
    out.push_str(&format!(
        "**Total Steps:** {}\n\n",
        trace.step_sbe_snapshots.len()
    ));

    trace
        .step_sbe_snapshots
        .iter()
        .enumerate()
        .for_each(|(i, sbe)| {
            render_sbe_section(out, sbe, &format!("Step {} — `{}`", i, sbe.checkpoint));

            // Render the CoT step text if available
            if let Some(step_text) = trace.cot_step_texts.get(i) {
                out.push_str("#### Step Content\n\n");
                // Truncate at 2000 chars to keep narrative manageable
                let display_text = if step_text.len() > 2000 {
                    format!("{}… [truncated at 2000 chars]", &step_text[..2000])
                } else {
                    step_text.clone()
                };
                out.push_str(&format!("> {}\n\n", display_text.replace('\n', "\n> ")));
            }
        });

    out.push_str("---\n\n");
}

// ---------------------------------------------------------------------------
// PIIS Immune Summary (inline)
// ---------------------------------------------------------------------------

fn render_piis_summary(out: &mut String, trace: &RunTrace) {
    let has_immune_data = trace.immune_ref.is_some()
        || trace.immune_status.is_some()
        || trace.derived_operators.is_some();

    if !has_immune_data {
        return;
    }

    out.push_str("## 🛡 PIIS — Immune System Summary\n\n");

    if let Some(ref status) = trace.immune_status {
        out.push_str(&format!("**Immune Verdict:** **{}**\n\n", status));
    }

    if let Some(ref names) = trace.immune_antibodies_names {
        if !names.is_empty() {
            out.push_str("Loaded constraints from compost history:\n\n");
            out.push_str("**Suppress** (avoid these failure patterns):\n");
            for name in names {
                out.push_str(&format!("- `{}`\n", name));
            }
            out.push_str("\n");
        }
    }

    out.push_str("| Metric | Value |\n");
    out.push_str("|--------|-------|\n");

    if let Some(count) = trace.immune_anomaly_count {
        out.push_str(&format!("| Anomalies Detected | {} |\n", count));
    }
    if let Some(fired) = trace.immune_antibodies_fired {
        out.push_str(&format!("| Antibodies Fired | {} |\n", fired));
    }
    if let Some(ref ref_id) = trace.immune_ref {
        out.push_str(&format!("| Immune Ref | `{}` |\n", ref_id));
    }

    // Derived operators
    if let Some(ref ops) = trace.derived_operators {
        out.push_str("\n### Derived Operators\n\n");
        for op in ops {
            out.push_str(&format!("- `{}`\n", op));
        }
    }

    out.push_str("\n---\n\n");
}

// ---------------------------------------------------------------------------
// SBE Density Matrix Rendering
// ---------------------------------------------------------------------------

fn render_sbe_section(out: &mut String, sbe: &SbeSnapshot, title: &str) {
    out.push_str(&format!("### {}\n\n", title));

    out.push_str(&format!(
        "**Dimension:** {}×{} | **Purity:** {:.6} | **Entropy:** {:.4} bits | **L1 Coherence:** {:.4}\n\n",
        sbe.total_eigenvalues, sbe.total_eigenvalues, sbe.purity, sbe.entropy_bits, sbe.l1_coherence
    ));

    // Optional: if diagonal prob was to be rendered it would go here.
    // For now, we skip "Diagonal (Character Probabilities)" if absent from SbeSnapshot.

    // Eigenvalue spectrum
    if !sbe.eigenvalue_spectrum.is_empty() {
        render_eigenvalue_spectrum(out, &sbe.eigenvalue_spectrum);
    }

    // Top off-diagonal coherences
    if !sbe.top_coherences.is_empty() {
        out.push_str("#### Top Off-Diagonal Coherences\n\n");
        out.push_str("| From → To | Re | Im | Magnitude |\n");
        out.push_str("|-----------|--------|--------|-----------|\n");
        for coh in &sbe.top_coherences {
            let sign_im = if coh.im < 0.0 { "" } else { "+" };
            let sign_re = if coh.re < 0.0 { "" } else { "+" };
            out.push_str(&format!(
                "| {}→{} | {}{:.6} | {}{:.6} | {:.6} |\n",
                coh.from_label, coh.to_label, sign_re, coh.re, sign_im, coh.im, coh.magnitude
            ));
        }
        out.push_str("\n");
    }

    out.push('\n');
}

fn render_eigenvalue_spectrum(out: &mut String, eigenvalues: &[f64]) {
    out.push_str("#### Eigenvalue Spectrum\n\n");
    out.push_str("```\n");

    let max_val = eigenvalues
        .iter()
        .copied()
        .fold(f64::NEG_INFINITY, f64::max);

    let scale = if max_val > 0.0 { 40.0 / max_val } else { 1.0 };

    eigenvalues
        .iter()
        .enumerate()
        .filter(|(_, &ev)| ev.abs() > 1e-6)
        .for_each(|(i, &ev)| {
            let bar_len = (ev * scale).round().max(0.0) as usize;
            let bar: String = "█".repeat(bar_len.min(40));
            out.push_str(&format!("λ{:>2} = {:>10.6}  {}\n", i, ev, bar));
        });

    out.push_str("```\n\n");

    let sum: f64 = eigenvalues.iter().sum();
    let nonzero = eigenvalues.iter().filter(|&&v| v.abs() > 1e-12).count();
    out.push_str(&format!(
        "**Trace:** {:.6} | **Rank:** {} | **Top-3:** [{:.4}, {:.4}, {:.4}]\n\n",
        sum,
        nonzero,
        eigenvalues.first().copied().unwrap_or(0.0),
        eigenvalues.get(1).copied().unwrap_or(0.0),
        eigenvalues.get(2).copied().unwrap_or(0.0),
    ));
}

// ---------------------------------------------------------------------------
// Evaluation Graph Rendering
// ---------------------------------------------------------------------------

fn render_evaluation_graph(out: &mut String, graph: &EvaluationGraph) {
    out.push_str("### Evaluation Graph\n\n");
    out.push_str(&format!("- **Topology:** `{}`\n", graph.topology));
    out.push_str(&format!("- **Nodes:** {}\n", graph.num_nodes));
    out.push_str(&format!("- **Edges:** {}\n", graph.edges.len()));
    out.push_str(&format!("- **Hash:** `{}`\n", graph.graph_hash));

    if !graph.branch_points.is_empty() {
        let bp: Vec<String> = graph.branch_points.iter().map(|b| b.to_string()).collect();
        out.push_str(&format!("- **Branch Points:** [{}]\n", bp.join(", ")));
    }
    if !graph.merge_points.is_empty() {
        let mp: Vec<String> = graph.merge_points.iter().map(|m| m.to_string()).collect();
        out.push_str(&format!("- **Merge Points:** [{}]\n", mp.join(", ")));
    }
    if !graph.dead_ends.is_empty() {
        let de: Vec<String> = graph.dead_ends.iter().map(|d| d.to_string()).collect();
        out.push_str(&format!("- **Dead Ends:** [{}]\n", de.join(", ")));
    }

    out.push('\n');

    // Node labels
    if !graph.node_labels.is_empty() {
        out.push_str("#### Node Labels\n\n");
        graph.node_labels.iter().for_each(|nl| {
            let display = if nl.label.len() > 120 {
                format!("{}…", &nl.label[..120])
            } else {
                nl.label.clone()
            };
            out.push_str(&format!("- **[{}]** {}\n", nl.index, display));
        });
        out.push('\n');
    }

    // Edge list (compact)
    if !graph.edges.is_empty() {
        let edge_str: Vec<String> = graph
            .edges
            .iter()
            .map(|(a, b)| format!("{}→{}", a, b))
            .collect();
        out.push_str(&format!("**Edges:** {}\n\n", edge_str.join(", ")));
    }
}
