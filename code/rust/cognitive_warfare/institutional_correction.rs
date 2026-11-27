//! Multi-observer institution, ancestry, agreement and challenge-suppression
//! checks (Paper 011 `institutional_correction_check`).

use crate::institution::{check, evaluate, reserve_request, ProofChecker};
use crate::py::py_str;
use serde_json::{json, Value};
use std::collections::BTreeMap;

pub type Result<T> = std::result::Result<T, String>;

fn ensure(condition: bool, message: &str) -> Result<()> {
    if condition {
        Ok(())
    } else {
        Err(format!("institutional correction assertion failed: {message}"))
    }
}

/// Deduplicate reports by lineage root.
pub fn effective_independent_witnesses(reports: &[Value]) -> Value {
    let mut roots: BTreeMap<String, Vec<Value>> = BTreeMap::new();
    for report in reports {
        roots
            .entry(py_str(&report["lineage_root"]))
            .or_default()
            .push(report["value"].clone());
    }
    json!({
        "raw_voice_count": reports.len(),
        "effective_lineage_count": roots.len(),
        "roots": roots.keys().collect::<Vec<_>>(),
    })
}

pub fn run_ancestry_and_collusion_checks() -> Value {
    let cloned: Vec<Value> = (0..5)
        .map(|i| json!({"observer": format!("c{i}"), "lineage_root": "anc_A", "value": 1}))
        .collect();
    let independent: Vec<Value> = (0..3)
        .map(|i| json!({"observer": format!("ind{i}"), "lineage_root": format!("anc_{i}"), "value": if i < 2 { 1 } else { 0 }}))
        .collect();
    let mut consensus = Vec::new();
    for template in ["secular_committee", "canonical_tradition"] {
        for probe_budget in 0..3 {
            // Unanimous false consensus across four members.
            let (decision, wrong) = if probe_budget == 0 {
                ("false_consensus_undetected", true)
            } else {
                ("false_consensus_broken_by_probe", false)
            };
            consensus.push(json!({
                "institution_template": template,
                "probe_budget": probe_budget,
                "raw_members": 4,
                "internal_disagreements": 0,
                "true_target": true,
                "member_emission": false,
                "audit_decision": decision,
                "final_wrong": wrong,
            }));
        }
    }
    json!({
        "cloned_ensemble": effective_independent_witnesses(&cloned),
        "independent_ensemble": effective_independent_witnesses(&independent),
        "coordinated_false_agreement": consensus,
    })
}

/// Two locally sound stages whose composition drops the global bit.
pub fn run_composed_correspondence_loss() -> Value {
    let states = [0usize, 1, 2, 3];
    let stage_a = [0usize, 1, 0, 1];
    let stage_b = ["even", "odd"];
    let global = [false, false, true, true];
    let high_bit = [0, 0, 1, 1];
    let a_sound = states.iter().all(|&s| stage_a[s] == s % 2);
    let b_sound = stage_b[0] != stage_b[1];
    let composed: Vec<&str> = states.iter().map(|&s| stage_b[stage_a[s]]).collect();
    let collision = composed[0] == composed[2] && global[0] != global[2];
    let joint: Vec<(&str, i32)> = states.iter().map(|&s| (stage_b[stage_a[s]], high_bit[s])).collect();
    let recovers = states
        .iter()
        .all(|&s1| states.iter().all(|&s2| joint[s1] != joint[s2] || global[s1] == global[s2]));
    json!({
        "stage_a_locally_valid": a_sound,
        "stage_b_locally_valid": b_sound,
        "composed_map": states.iter().map(|s| (s.to_string(), json!(composed[*s]))).collect::<serde_json::Map<_, _>>(),
        "global_collision_pair": [0, 2],
        "global_collision_present": collision,
        "joint_map": states.iter().map(|s| (s.to_string(), json!([joint[*s].0, joint[*s].1]))).collect::<serde_json::Map<_, _>>(),
        "joint_refinement_recovers_global": recovers,
    })
}

/// Symmetric against asymmetric review burdens and dissent retention.
pub fn run_asymmetric_burden_and_dissent_retention(checker: &mut ProofChecker) -> Result<Value> {
    let evidence = [1, 2, 3, 4, 5, 6];
    let mut results = Vec::new();
    for template in ["secular_board", "ritual_or_religious_hierarchy"] {
        for (regime, incumbent, challenger, retain) in [
            ("council_symmetric_retained", 2, 2, true),
            ("asymmetric_burden_retained_log", 2, 5, true),
            ("asymmetric_burden_suppressed_dissent", 2, 5, false),
        ] {
            let (mut admitted, mut blocked, mut reopened) = (Vec::new(), Vec::new(), Vec::new());
            for e in evidence {
                let incumbent_ok = e >= incumbent;
                let challenger_ok = e >= challenger;
                if incumbent_ok && !challenger_ok {
                    blocked.push(e);
                }
                if challenger_ok {
                    admitted.push(e);
                }
                if retain && incumbent_ok {
                    reopened.push(e);
                }
            }
            results.push(json!({
                "template": template,
                "regime": regime,
                "incumbent_threshold": incumbent,
                "challenger_threshold": challenger,
                "retain_dissent": retain,
                "admitted_challenges": admitted,
                "blocked_valid_challenges": blocked,
                "reopen_preserved": reopened,
            }));
        }
    }
    // The reserve institution baseline must still behave identically.
    let request = reserve_request();
    let receipt = evaluate(&request, checker);
    ensure(check(&request, &receipt, checker), "institution checker accepts the receipt")?;
    let result = &receipt["result"];
    ensure(result["verdict"] == "underdetermined", "baseline verdict")?;
    ensure(result["counts"] == json!({"true": 101, "false": 20}), "baseline counts")?;
    // Stricter than the archived suite: the Institution.lean proof must have been
    // elaborated and audited (the checker pins its sha256 and runs Lean); a
    // "rejected" or "not_evaluated" proof would otherwise leave the verdict unchanged.
    ensure(result["proof"]["status"] == "checked", "Institution.lean proof checked")?;
    Ok(json!({
        "regimes": results,
        "institution_reserve_baseline": {
            "verdict": result["verdict"],
            "counts": result["counts"],
            "authorization": result["authorization"],
            "checker_passed": true,
        },
    }))
}

pub fn run_institutional_correction_suite(checker: &mut ProofChecker) -> Result<Value> {
    let ancestry = run_ancestry_and_collusion_checks();
    let composed = run_composed_correspondence_loss();
    let burden = run_asymmetric_burden_and_dissent_retention(checker)?;
    ensure(ancestry["cloned_ensemble"]["effective_lineage_count"] == 1, "cloned lineage")?;
    ensure(ancestry["independent_ensemble"]["effective_lineage_count"] == 3, "independent lineage")?;
    ensure(composed["global_collision_present"] == true, "global collision")?;
    ensure(composed["joint_refinement_recovers_global"] == true, "joint refinement")?;
    for row in burden["regimes"].as_array().into_iter().flatten() {
        if row["regime"] == "council_symmetric_retained" {
            ensure(row["blocked_valid_challenges"] == json!([]), "symmetric council blocks nothing")?;
            ensure(row["reopen_preserved"] == json!([2, 3, 4, 5, 6]), "symmetric council reopens")?;
        } else if row["regime"] == "asymmetric_burden_suppressed_dissent" {
            ensure(row["blocked_valid_challenges"] == json!([2, 3, 4]), "suppression blocks")?;
            ensure(row["reopen_preserved"] == json!([]), "suppression reopens nothing")?;
        }
    }
    Ok(json!({
        "schema": "institutional-correction-check/1",
        "ancestry_and_collusion": ancestry,
        "composed_correspondence_loss": composed,
        "burden_and_dissent_retention": burden,
        "limits": [
            "Finite structural institutional models; companion to Paper 002 sections 6.2-6.5 without claiming sociological laws.",
        ],
    }))
}
