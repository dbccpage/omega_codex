//! Cross-check the archived target reviews and replay finite Weyl witnesses.
use serde_json::Value;
use std::collections::BTreeMap;
use std::fs;
use std::path::Path;
use theory_of_finite_qm::qm::campaigns::weyl_ccr_residual as weyl;

fn archive(file: &str) -> Value {
    let path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../../../atlas/archive/finite_quantum_mechanics")
        .join(file);
    serde_json::from_slice(&fs::read(&path).unwrap_or_else(|e| panic!("{}: {e}", path.display())))
        .expect("archived JSON")
}

fn rows(value: &Value) -> &[Value] {
    value.as_array().expect("expected a row array")
}

const BLOCK_FILES: [&str; 10] = [
    "weyl_ccr_residual",
    "norm_approximation_frontier",
    "heisenberg_representation_uniqueness",
    "refinement_subsystem_tower",
    "tower_topological_completion",
    "continuous_time_locality_limit",
    "operational_axiom_selection",
    "tensor_commuting_correlation_frontier",
    "lattice_gauge_manybody_benchmark",
    "finite_operational_closure_contract",
];

#[test]
fn original_target_reviews_and_later_adjudications_cover_the_same_actions() {
    let receipt = archive("evidence/c500_certification_receipt_20260909.json");
    let decisions = rows(&receipt["target_adjudications"]);
    assert_eq!(decisions.len(), 250);
    let mut classes = BTreeMap::new();
    for (block_index, name) in BLOCK_FILES.iter().enumerate() {
        let number = block_index + 1;
        let block = format!("block_{number:02}");
        let review = archive(&format!("campaigns/c500_execution/{block}/review.json"));
        let evidence = archive(&format!("evidence/{name}.json"));
        let first = 301 + block_index * 25;
        assert_eq!(review["block"], block);
        assert_eq!(review["campaign_target_execution_certified"], false);
        assert_eq!(review["launch_preconditions"], "NOT_ESTABLISHED");
        assert_eq!(evidence["block"], block);
        assert_eq!(
            evidence["global_targets"],
            format!("C500-T{first}..C500-T{}", first + 24)
        );
        let targets = rows(&review["targets"]);
        assert_eq!(targets.len(), 25);
        for (offset, target) in targets.iter().enumerate() {
            let decision = &decisions[block_index * 25 + offset];
            assert_eq!(target["id"], format!("C500-T{}", first + offset));
            assert_eq!(decision["target_id"], target["id"]);
            assert_eq!(decision["block"], number);
            assert_eq!(decision["block_id"], block);
            assert_eq!(decision["offset"], offset + 1);
            assert_eq!(
                decision["action"].as_str().unwrap(),
                target["action"].as_str().unwrap()
            );
            assert_eq!(target["plan_target_satisfied"], false);
            assert_eq!(target["evidence_class"], "OPEN");
            *classes
                .entry(decision["evidence_class"].as_str().unwrap())
                .or_insert(0usize) += 1;
        }
    }
    assert_eq!(
        serde_json::to_value(classes).unwrap(),
        receipt["target_adjudications_summary"]["evidence_class_breakdown"]
    );
    let closure = archive("evidence/finite_operational_closure_contract.json");
    assert_eq!(closure["terminal_outcome"], "FQMC1_OPEN_INTERNAL_GAPS");
}

#[test]
fn clause_scores_match_each_block_and_the_aggregate() {
    let receipt = archive("evidence/c500_certification_receipt_20260909.json");
    let scoring = &receipt["codex_bets_scoring"];
    let mut resolutions = BTreeMap::new();
    let mut forced = 0;
    let blocks = scoring["blocks"].as_object().unwrap();
    assert_eq!(blocks.len(), 11);
    for (name, block) in blocks {
        let scores = rows(&block["scores"]);
        assert_eq!(block["total"], scores.len());
        if name != "standing" {
            let review = archive(&format!("campaigns/c500_execution/{name}/review.json"));
            let original = rows(&review["scores"]);
            assert_eq!(original.len(), scores.len());
            for (entry, score) in original.iter().zip(scores) {
                assert_eq!(
                    entry["id"].as_str().unwrap(),
                    score["clause_id"].as_str().unwrap()
                );
                for field in ["clause", "reason", "resolution", "forced"] {
                    assert_eq!(entry.get(field).unwrap(), score.get(field).unwrap());
                }
            }
        }
        for score in scores {
            forced += usize::from(score["forced"].as_bool().unwrap());
            *resolutions
                .entry(score["resolution"].as_str().unwrap())
                .or_insert(0usize) += 1;
        }
    }
    let total: usize = resolutions.values().sum();
    assert_eq!(total, 87);
    assert_eq!(scoring["total_clauses"], total);
    assert_eq!(scoring["forced_clauses"], forced);
    assert_eq!(scoring["non_forced_clauses"], total - forced);
    assert_eq!(
        scoring["resolutions"],
        serde_json::to_value(resolutions).unwrap()
    );
}

#[test]
fn archived_weyl_examples_agree_with_exact_rust_kernels() {
    let evidence = archive("evidence/weyl_ccr_residual.json");
    for d in [2, 3] {
        let key = format!("d_{d}");
        let result = weyl::verify_weyl_algebra_properties(d).unwrap();
        for field in [
            "dimension",
            "is_X_unitary",
            "is_Z_unitary",
            "twisted_commutation_holds",
            "minimal_orders_verified",
        ] {
            assert_eq!(
                result.get(field).unwrap(),
                &evidence["weyl_results"][&key][field]
            );
        }
        let obstruction = weyl::verify_trace_obstruction(d, 1, 1).unwrap();
        assert_eq!(obstruction["predicted_trace_verified"], true);
        assert_eq!(
            obstruction["obstruction_holds"],
            evidence["obstruction_results"][&key]["obstruction_holds"]
        );
    }
    for p in [2, 3, 5] {
        let result = weyl::char_p_weyl_representation(p).unwrap();
        let recorded = &evidence["char_p_results"][format!("p_{p}")];
        for (field, value) in result.as_object().unwrap() {
            assert_eq!(value, recorded.get(field).unwrap());
        }
    }
    let expected = rows(&evidence["dimension_table"]);
    let actual = weyl::compute_dimension_table().unwrap();
    assert_eq!(actual.len(), 9);
    assert_eq!(expected.len(), actual.len());
    for (computed, recorded) in actual.iter().zip(expected) {
        for field in [
            "dimension",
            "euler_phi",
            "conductor",
            "scalar_characteristic",
        ] {
            assert_eq!(computed.get(field).unwrap(), recorded.get(field).unwrap());
        }
        let coefficients: Vec<_> = rows(&recorded["cyclotomic_poly_coeffs"])
            .iter()
            .map(|pair| {
                assert_eq!(pair[1], 1);
                pair[0].as_i64().unwrap().to_string()
            })
            .collect();
        assert_eq!(
            computed["cyclotomic_poly_coeffs"],
            serde_json::to_value(coefficients).unwrap()
        );
    }
}
