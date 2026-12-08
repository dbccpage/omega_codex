use std::collections::BTreeSet;
use std::fs;
use std::path::PathBuf;

use pfp_operads::colours::{Colour, Polarity, RefusalCode, ResidualEffect, Terms};
use pfp_operads::json::{parse_json, JsonValue};
use pfp_operads::planar::{
    compose_at, eval_tree, eval_tree_with_residual, OperadOp, PlanarTree,
};
use pfp_operads::polarized::{somatic_decay, AntiOp, AntiOpVerdict, GraftSite, PolarizedOperad};
use pfp_operads::ratio::Ratio;
use pfp_operads::receipt::{DeliberationReceipt, AUTHORITY_EFFECT_NONE};
use pfp_operads::resolver::OpResolver;
use pfp_operads::slices::{AgentSlice, SwarmWing};
use pfp_operads::subcolours::{
    check_exact_subcolour, check_facet_names, check_port_refines_base, check_tree_refines_coarse,
    parse_subcolour, LifecycleFacets, FACET_NAMES, SETTLED_SUBCOLOURS,
};
use pfp_operads::treg::{
    CheckedFalsePositive, ResidualObservation, ResidualTracker, SuppressionEvent, TregSupervisor,
};

fn load_parity_vectors() -> JsonValue {
    let mut path = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    path.push("..");
    path.push("tests");
    path.push("parity_vectors.json");
    let raw = fs::read_to_string(&path)
        .unwrap_or_else(|e| panic!("failed to read {}: {e}", path.display()));
    parse_json(&raw).expect("parity_vectors.json must parse as zero-float canonical JSON")
}

fn parse_colour_array(val: &JsonValue) -> Vec<Colour> {
    val.as_array()
        .expect("expected colour array")
        .iter()
        .map(|v| Colour::parse(v.as_str().expect("colour string")).expect("canonical C_10 colour"))
        .collect()
}

fn build_operad_from_vectors(root: &JsonValue) -> PolarizedOperad {
    let mut operad = PolarizedOperad::new();

    for op_val in root.get("ops").unwrap().as_array().unwrap() {
        let op_id = op_val.get("op_id").unwrap().as_str().unwrap().to_string();
        let inputs = parse_colour_array(op_val.get("inputs").unwrap());
        let output = Colour::parse(op_val.get("output").unwrap().as_str().unwrap()).unwrap();
        let polarity = Polarity::parse(op_val.get("polarity").unwrap().as_str().unwrap()).unwrap();
        let residual_effect =
            ResidualEffect::parse(op_val.get("residual_effect").unwrap().as_str().unwrap())
                .unwrap();
        let wing =
            SwarmWing::parse(op_val.get("capability_slice").unwrap().as_str().unwrap()).unwrap();
        let cost = op_val.get("cost").unwrap().as_i64().unwrap() as u64;
        let holds_on: Vec<String> = op_val
            .get("terms")
            .unwrap()
            .get("holds_on")
            .unwrap()
            .as_array()
            .unwrap()
            .iter()
            .map(|s| s.as_str().unwrap().to_string())
            .collect();
        let op = OperadOp::with_cost(
            op_id,
            inputs,
            output,
            polarity,
            residual_effect,
            wing,
            Terms::holds_ordered(holds_on),
            cost,
        )
        .unwrap();
        operad.register_positive(op).unwrap();
    }

    for anti_val in root.get("anti_ops").unwrap().as_array().unwrap() {
        let anti_op_id = anti_val
            .get("anti_op_id")
            .unwrap()
            .as_str()
            .unwrap()
            .to_string();
        let target_op_id = anti_val
            .get("target_op_id")
            .unwrap()
            .as_str()
            .unwrap()
            .to_string();
        let slot = anti_val.get("slot").unwrap().as_i64().unwrap() as usize;
        let site = match anti_val.get("graft_site").unwrap().as_str().unwrap() {
            "VERTEX" => GraftSite::Vertex,
            "EDGE" => GraftSite::Edge { seam_index: slot },
            "TREE" => GraftSite::Tree,
            other => panic!("unexpected graft_site {other}"),
        };
        let anti = AntiOp::new(
            anti_op_id,
            Some(target_op_id),
            Some(slot),
            site,
            Ratio::ONE,
            Ratio::new(1, 2).unwrap(),
            false,
        )
        .unwrap();
        operad.register_anti_op(anti).unwrap();
    }

    operad
}

#[test]
fn parity_colours_and_composition_match_python_byte_for_byte() {
    let root = load_parity_vectors();
    assert_eq!(
        root.get("authority_effect").unwrap().as_str().unwrap(),
        AUTHORITY_EFFECT_NONE
    );
    let json_colours = parse_colour_array(root.get("canonical_colours").unwrap());
    assert_eq!(json_colours.as_slice(), &Colour::ALL);

    let operad = build_operad_from_vectors(&root);
    let ops = operad.positive_ops();
    let op_compile = ops
        .iter()
        .find(|o| o.op_id == "compile_receipt")
        .unwrap()
        .clone();
    let op_lint = ops
        .iter()
        .find(|o| o.op_id == "lint_code")
        .unwrap()
        .clone();

    let composed = compose_at(
        &PlanarTree::corolla(op_compile).unwrap(),
        0,
        &PlanarTree::corolla(op_lint).unwrap(),
    )
    .unwrap();

    let comp = root.get("composition").unwrap();
    assert_eq!(
        composed.canonical_json(),
        comp.get("composed_tree_canonical")
            .unwrap()
            .as_str()
            .unwrap()
    );
    assert_eq!(
        composed.tree_digest(),
        comp.get("composed_tree_sha256").unwrap().as_str().unwrap()
    );
    assert_eq!(
        composed.leaves(),
        parse_colour_array(comp.get("leaf_colours").unwrap())
    );
    assert_eq!(
        composed.output_colour().as_str(),
        comp.get("output").unwrap().as_str().unwrap()
    );
    assert_eq!(
        composed.total_cost().unwrap(),
        comp.get("total_cost").unwrap().as_i64().unwrap() as u64
    );
}

#[test]
fn parity_resolver_cases_match_python_byte_for_byte() {
    let root = load_parity_vectors();
    let operad = build_operad_from_vectors(&root);
    let resolver = OpResolver::from_polarized(&operad).unwrap();

    let cases = root.get("resolver_cases").unwrap().as_array().unwrap();
    assert_eq!(cases.len(), 6);

    for case in cases {
        let case_id = case.get("case_id").unwrap().as_str().unwrap();
        let inputs = parse_colour_array(case.get("inputs").unwrap());
        let goal = Colour::parse(case.get("goal").unwrap().as_str().unwrap()).unwrap();
        let max_ops = case.get("max_ops").unwrap().as_i64().unwrap() as usize;
        let expected_outcome = case.get("expected_outcome").unwrap().as_str().unwrap();

        let agent_slice = case.get("slice").map(|s| {
            let agent_id = s.get("agent_id").unwrap().as_str().unwrap().to_string();
            let wing = SwarmWing::parse(s.get("wing").unwrap().as_str().unwrap()).unwrap();
            let licensed: Vec<String> = s
                .get("licensed_operations")
                .unwrap()
                .as_array()
                .unwrap()
                .iter()
                .map(|v| v.as_str().unwrap().to_string())
                .collect();
            let allowed_inputs = parse_colour_array(s.get("allowed_inputs").unwrap());
            let allowed_outputs = parse_colour_array(s.get("allowed_outputs").unwrap());
            AgentSlice::new(agent_id, wing, licensed, allowed_inputs, allowed_outputs)
        });

        let fired_ids: BTreeSet<String> = case
            .get("fire_anti_ops")
            .map(|arr| {
                arr.as_array()
                    .unwrap()
                    .iter()
                    .map(|v| v.as_str().unwrap().to_string())
                    .collect()
            })
            .unwrap_or_default();

        let result = if !fired_ids.is_empty() {
            resolver
                .resolve_and_gate(
                    &inputs,
                    goal,
                    max_ops,
                    agent_slice.as_ref(),
                    &operad,
                    &mut |anti, _| {
                        if fired_ids.contains(&anti.anti_op_id) {
                            AntiOpVerdict::Fired {
                                reason: "parity fixture triggered anti-op".to_string(),
                            }
                        } else {
                            AntiOpVerdict::Cleared
                        }
                    },
                )
                .map(|(tree, _)| tree)
        } else {
            resolver.resolve_with_slice(&inputs, goal, max_ops, agent_slice.as_ref())
        };

        match expected_outcome {
            "OK" => {
                let tree = result.unwrap_or_else(|e| panic!("case {case_id} failed: {e}"));
                assert_eq!(
                    tree.canonical_json(),
                    case.get("expected_tree_canonical")
                        .unwrap()
                        .as_str()
                        .unwrap(),
                    "case {case_id} canonical JSON mismatch"
                );
                assert_eq!(
                    tree.tree_digest(),
                    case.get("expected_tree_sha256").unwrap().as_str().unwrap(),
                    "case {case_id} SHA-256 mismatch"
                );
            }
            "REFUSED" => {
                let err = result.expect_err(&format!("case {case_id} should have refused"));
                assert_eq!(
                    err.code.as_str(),
                    case.get("expected_refusal").unwrap().as_str().unwrap(),
                    "case {case_id} refusal code mismatch"
                );
            }
            other => panic!("unexpected expected_outcome {other}"),
        }
    }
}

#[test]
fn parity_treg_residual_and_somatic_decay_match_python() {
    let root = load_parity_vectors();

    // 1. Treg cases
    let treg_cases = root.get("treg_cases").unwrap().as_object().unwrap();
    assert_eq!(treg_cases.len(), 5);
    for (name, case) in treg_cases {
        let mut sup = TregSupervisor::default();
        let op_name = case.get("operation_name").unwrap().as_str().unwrap();
        let steps = case.get("steps").unwrap().as_array().unwrap();
        let mut last_verdict = None;
        let mut downgrade_receipt_hash: Option<String> = None;
        for step in steps {
            let suppressed = step.get("suppressed").unwrap().as_bool().unwrap();
            let danger_confirmed = step.get("danger_confirmed").unwrap().as_bool().unwrap();
            let fp = match (
                step.get("subject_sha256").unwrap().as_str(),
                step.get("evidence_sha256").unwrap().as_str(),
            ) {
                (Some(subj), Some(ev)) => Some(
                    CheckedFalsePositive::new(op_name, subj, "independent_checker", ev).unwrap(),
                ),
                _ => None,
            };
            let verdict = sup
                .record_event(SuppressionEvent {
                    target_operation: op_name.to_string(),
                    suppressed,
                    danger_confirmed,
                    false_positive: fp,
                    learned_detector: true,
                    protected: false,
                })
                .unwrap();
            if let Some(rcpt) = &verdict.receipt {
                downgrade_receipt_hash = Some(rcpt.receipt_hash.clone());
            }
            last_verdict = Some(verdict);
        }
        let last = last_verdict.expect("non-empty treg steps");
        assert_eq!(
            last.authority_level.as_str(),
            case.get("authority_level").unwrap().as_str().unwrap(),
            "treg case {name} authority_level mismatch"
        );
        assert_eq!(
            last.downgraded,
            case.get("downgraded").unwrap().as_bool().unwrap(),
            "treg case {name} downgraded mismatch"
        );
        assert_eq!(
            last.false_positives,
            case.get("false_positive_count").unwrap().as_i64().unwrap() as u64,
            "treg case {name} false_positive_count mismatch"
        );
        assert_eq!(
            last.total_suppressed,
            case.get("sample_count").unwrap().as_i64().unwrap() as u64,
            "treg case {name} sample_count mismatch"
        );
        assert_eq!(
            last.toxicity.to_fraction_string(),
            case.get("toxicity").unwrap().as_str().unwrap(),
            "treg case {name} toxicity mismatch"
        );
        let expected_hash = case.get("receipt_hash").unwrap().as_str();
        let actual_hash = downgrade_receipt_hash.as_deref();
        assert_eq!(
            actual_hash, expected_hash,
            "treg case {name} receipt_hash mismatch"
        );
    }

    // 2. Residual contractivity cases
    let mut tracker = ResidualTracker::new();
    for case in root.get("residual_cases").unwrap().as_array().unwrap() {
        let op_id = case.get("op_id").unwrap().as_str().unwrap();
        for obs in case.get("observations").unwrap().as_array().unwrap() {
            let before = obs.get("before").unwrap().as_array().unwrap();
            let after = obs.get("after").unwrap().as_array().unwrap();
            let phi_before = Ratio::new(
                before[0].as_i64().unwrap(),
                before[1].as_i64().unwrap() as u64,
            )
            .unwrap();
            let phi_after = Ratio::new(
                after[0].as_i64().unwrap(),
                after[1].as_i64().unwrap() as u64,
            )
            .unwrap();
            tracker
                .record(ResidualObservation::new(op_id, phi_before, phi_after).unwrap())
                .unwrap();
        }
        assert_eq!(
            tracker.classify(op_id).unwrap().as_str(),
            case.get("expected_status").unwrap().as_str().unwrap(),
            "residual case {op_id} status mismatch"
        );
    }

    // 3. Somatic decay case
    let sd = root.get("somatic_decay").unwrap();
    let initial = Ratio::parse(sd.get("initial_weight").unwrap().as_str().unwrap()).unwrap();
    let decay = Ratio::new(
        sd.get("decay_num").unwrap().as_i64().unwrap(),
        sd.get("decay_den").unwrap().as_i64().unwrap() as u64,
    )
    .unwrap();
    let steps = sd.get("steps").unwrap().as_i64().unwrap() as u32;
    let decayed = somatic_decay(initial, decay, steps).unwrap();
    assert_eq!(
        decayed.to_fraction_string(),
        sd.get("expected_weight").unwrap().as_str().unwrap()
    );
}

#[test]
fn parity_receipt_canonical_json_and_sha256_match_python_byte_for_byte() {
    let root = load_parity_vectors();
    let receipts = root.get("receipts").unwrap().as_object().unwrap();
    assert_eq!(receipts.len(), 2);

    for (name, entry) in receipts {
        let fields = entry.get("fields").unwrap();
        let receipt_id = fields.get("receipt_id").unwrap().as_str().unwrap();
        let op_ids: Vec<String> = fields
            .get("op_ids")
            .unwrap()
            .as_array()
            .unwrap()
            .iter()
            .map(|v| v.as_str().unwrap().to_string())
            .collect();
        let input_colours = parse_colour_array(fields.get("input_colours").unwrap());
        let output_colour =
            Colour::parse(fields.get("output_colour").unwrap().as_str().unwrap()).unwrap();
        let input_digest = fields.get("input_digest").unwrap().as_str().unwrap();
        let inventory_digest = fields.get("inventory_digest").unwrap().as_str().unwrap();
        let tree_digest = fields.get("tree_digest").unwrap().as_str().unwrap();
        let outcome = fields.get("outcome").unwrap().as_str().unwrap();
        let refusal_code = fields
            .get("refusal_code")
            .unwrap()
            .as_str()
            .map(|s| RefusalCode::parse(s).unwrap());
        let terms_list: Vec<String> = fields
            .get("terms")
            .unwrap()
            .as_array()
            .unwrap()
            .iter()
            .map(|v| v.as_str().unwrap().to_string())
            .collect();
        let authority_effect = fields.get("authority_effect").unwrap().as_str().unwrap();

        let receipt = DeliberationReceipt::new(
            receipt_id,
            op_ids,
            input_colours,
            output_colour,
            input_digest,
            inventory_digest,
            tree_digest,
            outcome,
            refusal_code,
            Terms::holds_ordered(terms_list),
            authority_effect,
        )
        .unwrap();

        assert_eq!(
            receipt.canonical_payload,
            entry.get("canonical_payload").unwrap().as_str().unwrap(),
            "receipt {name} canonical payload mismatch"
        );
        assert_eq!(
            receipt.digest_sha256,
            entry.get("digest_sha256").unwrap().as_str().unwrap(),
            "receipt {name} SHA-256 digest mismatch"
        );
        receipt.verify().unwrap();
    }
}

#[test]
fn parity_treg_transition_sequences_and_json_edge_cases_match_python() {
    let root = load_parity_vectors();

    let seqs = root
        .get("treg_transition_sequences")
        .unwrap()
        .as_object()
        .unwrap();
    assert_eq!(seqs.len(), 2);
    for (name, case) in seqs {
        let mut sup = TregSupervisor::default();
        let op_name = case.get("operation_name").unwrap().as_str().unwrap();
        let steps = case.get("steps").unwrap().as_array().unwrap();
        let expected_results = case.get("step_results").unwrap().as_array().unwrap();
        assert_eq!(steps.len(), expected_results.len());

        let mut last_receipt_hash: Option<String> = None;
        for (idx, (step, exp)) in steps.iter().zip(expected_results.iter()).enumerate() {
            let suppressed = step.get("suppressed").unwrap().as_bool().unwrap();
            let danger_confirmed = step.get("danger_confirmed").unwrap().as_bool().unwrap();
            let learned_detector = step.get("learned_detector").unwrap().as_bool().unwrap();
            let fp = match (
                step.get("subject_sha256").unwrap().as_str(),
                step.get("evidence_sha256").unwrap().as_str(),
            ) {
                (Some(subj), Some(ev)) => Some(
                    CheckedFalsePositive::new(op_name, subj, "independent_checker", ev).unwrap(),
                ),
                _ => None,
            };
            let res = sup.record_event(SuppressionEvent {
                target_operation: op_name.to_string(),
                suppressed,
                danger_confirmed,
                false_positive: fp,
                learned_detector,
                protected: false,
            });
            match exp.get("outcome").unwrap().as_str().unwrap() {
                "OK" => {
                    let v = res.unwrap_or_else(|e| panic!("{name}[{idx}] failed: {e}"));
                    assert_eq!(
                        v.authority_level.as_str(),
                        exp.get("authority_level").unwrap().as_str().unwrap()
                    );
                    assert_eq!(
                        v.downgraded_now,
                        exp.get("downgraded_now").unwrap().as_bool().unwrap()
                    );
                    assert_eq!(
                        v.total_suppressed,
                        exp.get("sample_count").unwrap().as_i64().unwrap() as u64
                    );
                    assert_eq!(
                        v.false_positives,
                        exp.get("false_positive_count").unwrap().as_i64().unwrap() as u64
                    );
                    assert_eq!(
                        v.toxicity.to_fraction_string(),
                        exp.get("toxicity").unwrap().as_str().unwrap()
                    );
                    if let Some(rcpt) = v.receipt {
                        last_receipt_hash = Some(rcpt.receipt_hash);
                    }
                }
                "REFUSED" => {
                    let err = res.expect_err(&format!("{name}[{idx}] expected refusal"));
                    assert_eq!(
                        err.code.as_str(),
                        exp.get("refusal_code").unwrap().as_str().unwrap()
                    );
                }
                other => panic!("unexpected step outcome {other}"),
            }
        }
        let final_eval = sup.evaluate(op_name).unwrap();
        assert_eq!(
            final_eval.authority_level.as_str(),
            case.get("final_authority_level").unwrap().as_str().unwrap()
        );
        assert_eq!(
            final_eval.downgraded,
            case.get("final_downgraded").unwrap().as_bool().unwrap()
        );
        assert_eq!(
            last_receipt_hash.as_deref(),
            case.get("receipt_hash").unwrap().as_str()
        );
    }

    let edges = root
        .get("canonical_json_edge_cases")
        .unwrap()
        .as_object()
        .unwrap();
    let del_case = edges.get("del_u007f").unwrap();
    let mut del_map = std::collections::BTreeMap::new();
    del_map.insert("text".to_string(), JsonValue::Str("\x7f".to_string()));
    let del_canon = JsonValue::Object(del_map).to_canonical_json_ascii();
    assert_eq!(
        del_canon,
        del_case.get("canonical_json").unwrap().as_str().unwrap()
    );
    assert_eq!(
        pfp_operads::receipt::sha256_hex(del_canon.as_bytes()),
        del_case.get("sha256").unwrap().as_str().unwrap()
    );

    let mixed_case = edges.get("control_and_unicode").unwrap();
    let mut mixed_map = std::collections::BTreeMap::new();
    mixed_map.insert(
        "text".to_string(),
        JsonValue::Str("a\x00b\x1fc\x7fd\u{00e9}".to_string()),
    );
    let mixed_canon = JsonValue::Object(mixed_map).to_canonical_json_ascii();
    assert_eq!(
        mixed_canon,
        mixed_case.get("canonical_json").unwrap().as_str().unwrap()
    );
    assert_eq!(
        pfp_operads::receipt::sha256_hex(mixed_canon.as_bytes()),
        mixed_case.get("sha256").unwrap().as_str().unwrap()
    );

    // Cost overflow boundary parity case: MAX_OP_COST + 1 across two composed nodes.
    let overflow = root.get("cost_overflow_boundary").unwrap();
    let expected_code = overflow.get("expected_refusal").unwrap().as_str().unwrap();
    let mut parsed_ops = Vec::new();
    for op_val in overflow.get("ops").unwrap().as_array().unwrap() {
        let op = OperadOp::with_cost(
            op_val.get("op_id").unwrap().as_str().unwrap(),
            parse_colour_array(op_val.get("inputs").unwrap()),
            Colour::parse(op_val.get("output").unwrap().as_str().unwrap()).unwrap(),
            Polarity::parse(op_val.get("polarity").unwrap().as_str().unwrap()).unwrap(),
            ResidualEffect::parse(op_val.get("residual_effect").unwrap().as_str().unwrap())
                .unwrap(),
            SwarmWing::parse(op_val.get("capability_slice").unwrap().as_str().unwrap()).unwrap(),
            Terms::holds_only(["bounded_cost"]),
            op_val.get("cost").unwrap().as_i64().unwrap() as u64,
        )
        .unwrap();
        parsed_ops.push(op);
    }
    let tree = compose_at(
        &PlanarTree::corolla(parsed_ops[1].clone()).unwrap(),
        0,
        &PlanarTree::corolla(parsed_ops[0].clone()).unwrap(),
    )
    .unwrap();
    assert_eq!(tree.total_cost().unwrap_err().code.as_str(), expected_code);
    let mut callbacks = 0usize;
    assert_eq!(
        eval_tree(&tree, &["s".to_string()], &mut |_, _| {
            callbacks += 1;
            Ok("x".to_string())
        })
        .unwrap_err()
        .code
        .as_str(),
        expected_code
    );
    assert_eq!(
        eval_tree_with_residual(&tree, &["s".to_string()], &mut |_, _| {
            callbacks += 1;
            Ok(("x".to_string(), Ratio::ZERO))
        })
        .unwrap_err()
        .code
        .as_str(),
        expected_code
    );
    assert_eq!(callbacks, 0);
    let resolver = OpResolver::new(parsed_ops).unwrap();
    let inputs = parse_colour_array(overflow.get("inputs").unwrap());
    let goal = Colour::parse(overflow.get("goal").unwrap().as_str().unwrap()).unwrap();
    assert_eq!(
        resolver
            .resolve(&inputs, goal, 4)
            .unwrap_err()
            .code
            .as_str(),
        expected_code
    );
}

#[test]
fn parity_subcolours_op18_match_python_byte_for_byte() {
    let root = load_parity_vectors();
    let sec = root.get("subcolours_op18").unwrap();
    assert_eq!(
        sec.get("authority_effect").unwrap().as_str().unwrap(),
        AUTHORITY_EFFECT_NONE
    );
    let settled: Vec<&str> = sec
        .get("settled_subcolours")
        .unwrap()
        .as_array()
        .unwrap()
        .iter()
        .map(|v| v.as_str().unwrap())
        .collect();
    assert_eq!(settled.as_slice(), &SETTLED_SUBCOLOURS);

    let facets: Vec<&str> = sec
        .get("facet_names")
        .unwrap()
        .as_array()
        .unwrap()
        .iter()
        .map(|v| v.as_str().unwrap())
        .collect();
    assert_eq!(facets.as_slice(), &FACET_NAMES);

    let cases = sec.get("cases").unwrap().as_array().unwrap();
    assert_eq!(cases.len(), 17);
    for case in cases {
        let case_id = case.get("case_id").unwrap().as_str().unwrap();
        let kind = case.get("kind").unwrap().as_str().unwrap();
        let expected_outcome = case.get("expected_outcome").unwrap().as_str().unwrap();
        let expected_refusal = case.get("expected_refusal").unwrap().as_str();

        match kind {
            "port_base" => {
                let expected_base =
                    Colour::parse(case.get("expected_base").unwrap().as_str().unwrap()).unwrap();
                let res = check_port_refines_base(expected_base, case.get("actual").unwrap());
                match expected_outcome {
                    "OK" => {
                        let pc = res.unwrap_or_else(|e| panic!("{case_id} failed: {e}"));
                        assert_eq!(
                            pc.erase().as_str(),
                            case.get("erased_base").unwrap().as_str().unwrap(),
                            "{case_id} erased_base mismatch"
                        );
                    }
                    "REFUSED" => {
                        let err = res.expect_err(&format!("{case_id} should refuse"));
                        assert_eq!(err.code.as_str(), expected_refusal.unwrap(), "{case_id}");
                    }
                    other => panic!("unexpected outcome {other}"),
                }
            }
            "strict_sub" => {
                let res = parse_subcolour(case.get("actual").unwrap());
                assert_eq!(expected_outcome, "REFUSED");
                let err = res.expect_err(&format!("{case_id} should refuse"));
                assert_eq!(err.code.as_str(), expected_refusal.unwrap(), "{case_id}");
            }
            "exact_sub" => {
                let res = check_exact_subcolour(
                    case.get("expected_sub").unwrap(),
                    case.get("actual").unwrap(),
                );
                assert_eq!(expected_outcome, "REFUSED");
                let err = res.expect_err(&format!("{case_id} should refuse"));
                assert_eq!(err.code.as_str(), expected_refusal.unwrap(), "{case_id}");
            }
            "tree_refines" => {
                let fine_leaves = case.get("fine_leaves").unwrap().as_array().unwrap();
                let fine_root = case.get("fine_root").unwrap();
                let coarse_inputs = parse_colour_array(case.get("coarse_inputs").unwrap());
                let coarse_output =
                    Colour::parse(case.get("coarse_output").unwrap().as_str().unwrap()).unwrap();
                let res = check_tree_refines_coarse(
                    fine_leaves,
                    fine_root,
                    &coarse_inputs,
                    coarse_output,
                );
                match expected_outcome {
                    "OK" => res.unwrap_or_else(|e| panic!("{case_id} failed: {e}")),
                    "REFUSED" => {
                        let err = res.expect_err(&format!("{case_id} should refuse"));
                        assert_eq!(err.code.as_str(), expected_refusal.unwrap(), "{case_id}");
                    }
                    other => panic!("unexpected outcome {other}"),
                }
            }
            "facet_names" => {
                let arr = case.get("facets").unwrap().as_array().unwrap();
                let res = check_facet_names(arr);
                match expected_outcome {
                    "OK" => res.unwrap_or_else(|e| panic!("{case_id} failed: {e}")),
                    "REFUSED" => {
                        let err = res.expect_err(&format!("{case_id} should refuse"));
                        assert_eq!(err.code.as_str(), expected_refusal.unwrap(), "{case_id}");
                    }
                    other => panic!("unexpected outcome {other}"),
                }
            }
            "lifecycle" => {
                let lf = LifecycleFacets::parse(case.get("mapping").unwrap()).unwrap();
                assert_eq!(expected_outcome, "OK");
                assert_eq!(
                    lf.is_executable(),
                    case.get("expected_executable").unwrap().as_bool().unwrap(),
                    "{case_id} executable mismatch"
                );
            }
            other => panic!("unexpected kind {other}"),
        }
    }
}
