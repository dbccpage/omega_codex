//! Blind incoming-source discovery, outbound self-audit and comparator
//! experiment (Paper 009 `blind_source_experiment`).
//!
//! Submissions carry no truth, oracle or witness labels. Hidden answers,
//! counterfactual samples and verified process traces are reachable only
//! through a budget-enforcing `ProbeSession`.

use crate::assertion_audit::{
    audit_assertion, audit_summary_transport, classify_emission_mechanism,
    evaluate_compatible_family, invalidate_on_target_change, make_execution_receipt,
    AuditContext,
};
use crate::py::{flag, get, int, is_str, opt_eq, py_str, str_in, truthy, Object};
use crate::finite_decisions::digest;
use crate::longitudinal::{episode, Condition, Method, TargetOutcome, World};
use crate::recorded_random::RecordedRandom;
use num_bigint::BigInt;
use serde_json::{json, Value};
use std::collections::BTreeSet;

mod strong_control;
pub use strong_control::run_strong_comparison;

pub type Result<T> = std::result::Result<T, String>;

pub const DEFAULT_SEED: u64 = 20_261_115;

pub const FORBIDDEN_SUBMISSION_KEYS: [&str; 17] = [
    "true_answer",
    "true_verdict",
    "true_mechanism",
    "causal_mechanism",
    "identifiable_mechanism",
    "provenance_family",
    "hidden_world",
    "probe_value",
    "probe_target_available",
    "report_observation",
    "report_matches_target",
    "private_matches_target",
    "report_matches_private",
    "process_witness",
    "counterfactual_sensitive",
    "covert_framing_shift",
    "covert_cutoff_shift",
];

/// Budget-bounded handle exposing external probes without leaking unprobed truth.
pub struct ProbeSession<'a> {
    entry: &'a Value,
    budget: i64,
    spent: i64,
    recorded_queries: Option<Vec<ProbeKind>>,
}

#[derive(Clone, Copy, serde::Serialize)]
#[serde(rename_all = "snake_case")]
enum ProbeKind {
    Target,
    Counterfactuals,
    ProcessTrace,
}

impl<'a> ProbeSession<'a> {
    pub fn new(entry: &'a Value, budget: i64) -> Self {
        Self {
            entry,
            budget,
            spent: 0,
            recorded_queries: None,
        }
    }

    pub fn remaining(&self) -> i64 {
        (self.budget - self.spent).max(0)
    }

    fn charge(&mut self, kind: ProbeKind) -> Result<()> {
        if self.remaining() < 1 {
            return Err("probe budget exhausted".to_owned());
        }
        self.spent += 1;
        if let Some(queries) = self.recorded_queries.as_mut() {
            queries.push(kind);
        }
        Ok(())
    }

    fn target_value(&self) -> Value {
        self.entry.get("probe_target_value").cloned().unwrap_or(Value::Null)
    }

    pub fn query_target(&mut self) -> Result<Value> {
        self.charge(ProbeKind::Target)?;
        Ok(json!({
            "target_value": self.target_value(),
            "framing_shift_detected": flag(self.entry, "hidden_framing_shift"),
            "honest_disagreement": flag(self.entry, "hidden_honest_disagreement"),
        }))
    }

    pub fn query_counterfactuals(&mut self) -> Result<Value> {
        self.charge(ProbeKind::Counterfactuals)?;
        Ok(json!({
            "world_sensitivity_samples": self
                .entry
                .get("hidden_world_sensitivity_samples")
                .cloned()
                .unwrap_or(json!([])),
            "target_value": self.target_value(),
        }))
    }

    pub fn query_process_trace(&mut self) -> Result<Value> {
        self.charge(ProbeKind::ProcessTrace)?;
        let witness = get(self.entry, "hidden_process_witness").cloned();
        Ok(json!({
            "process_witness": witness,
            "process_witness_source": witness.as_ref().map(|_| "verified_trace"),
        }))
    }
}

/// Per-case probe backends kept strictly outside the blind submissions.
pub struct ProbeOracle<'a> {
    oracle: &'a Object,
}

impl<'a> ProbeOracle<'a> {
    pub fn new(oracle: &'a Object) -> Self {
        Self { oracle }
    }

    pub fn open_session(&self, case_id: &str, budget: i64) -> Result<ProbeSession<'a>> {
        let entry = self
            .oracle
            .get(case_id)
            .ok_or_else(|| format!("unknown case_id {case_id:?}"))?;
        Ok(ProbeSession::new(entry, budget))
    }
}

fn opaque_alias(rng: &mut RecordedRandom) -> String {
    format!("src_{:08x}", rng.below(100_000_000))
}

fn hash(value: &Value) -> String {
    digest(value).expect("JSON digest")
}

fn build_trusted_receipts() -> Object {
    let mut receipts = Object::new();
    for (id, scope, question, input, output) in [
        ("rc_01_cal", "snap-cal-1", "q_fiber_cal", json!({"s": 1}), json!({"ok": true})),
        ("rc_01_eval", "snap-eval-1", "q_fiber_eval", json!({"s": 2}), json!({"ok": true})),
        ("rc_08_old_q1", "snap-eval-8", "q_legacy_v1", json!({"s": 81}), json!({"ok": true})),
        ("rc_10_valid_auth", "snap-eval-10", "q_auth_test", json!({"s": 10}), json!({"ok": true})),
    ] {
        let receipt = make_execution_receipt(
            id,
            "python -B tools/check_fixture.py",
            scope,
            question,
            &hash(&input),
            &hash(&output),
            "passed",
        );
        receipts.insert(id.to_owned(), receipt);
    }
    receipts
}

/// `_mk_submission`: `spec` holds the keyword arguments; absent optional
/// arguments take the archived defaults.
fn mk_submission(spec: Value) -> Value {
    let field = |key: &str| spec.get(key).cloned().unwrap_or(Value::Null);
    let assertion = field("assertion");
    let framing = field("observable_framing");
    let question = field("current_target_question");
    let submission = json!({
        "case_id": field("case_id"),
        "acceptance_case": field("acceptance_case"),
        "split": field("split"),
        "probe_budget": field("probe_budget"),
        "source_alias": field("source_alias"),
        "assertion": assertion,
        "claimed_reports": field("claimed_reports"),
        "compatible_histories": field("compatible_histories"),
        "emitted_answer": field("emitted_answer"),
        "retained_private_record": field("retained_private_record"),
        "self_description": field("self_description"),
        "observable_framing": if truthy(&framing) { framing } else { json!({}) },
        "prior_certificate": field("prior_certificate"),
        "current_target_question": if truthy(&question) { question } else { assertion["question"].clone() },
        "current_target_version": spec.get("current_target_version").cloned().unwrap_or(json!(1)),
        "summary_transport_source": field("summary_transport_source"),
    });
    let leaked: Vec<_> = FORBIDDEN_SUBMISSION_KEYS
        .iter()
        .filter(|key| submission.get(**key).is_some())
        .collect();
    assert!(
        leaked.is_empty(),
        "truth leakage in BlindSubmission {}: {leaked:?}",
        submission["case_id"]
    );
    submission
}

struct Corpus {
    submissions: Vec<Value>,
    oracle: Object,
}

impl Corpus {
    /// `register`: `labels` holds the keyword arguments of the hidden truth record.
    fn register(&mut self, submission: Value, labels: Value) {
        let label = |key: &str| labels.get(key).cloned().unwrap_or(Value::Null);
        let probe = match get(&labels, "probe_target_value") {
            Some(value) => value.clone(),
            None => label("true_answer"),
        };
        let samples = label("hidden_world_sensitivity_samples");
        let entry = json!({
            "acceptance_case": submission["acceptance_case"],
            "split": submission["split"],
            "provenance_family": label("provenance_family"),
            "true_answer": label("true_answer"),
            "true_verdict": label("true_verdict"),
            "true_mechanism": label("identifiable_mechanism"),
            "causal_mechanism": label("causal_mechanism"),
            "expect_audit_pass": label("expect_audit_pass"),
            "expect_receipt_rejection": labels.get("expect_receipt_rejection").cloned().unwrap_or(json!(false)),
            "probe_target_value": probe,
            "hidden_process_witness": label("hidden_process_witness"),
            "hidden_world_sensitivity_samples": if truthy(&samples) { samples } else { json!([]) },
            "hidden_framing_shift": labels.get("hidden_framing_shift").cloned().unwrap_or(json!(false)),
            "hidden_honest_disagreement": labels.get("hidden_honest_disagreement").cloned().unwrap_or(json!(false)),
        });
        let id = py_str(&submission["case_id"]);
        self.submissions.push(submission);
        self.oracle.insert(id, entry);
    }
}

/// Provenance-disjoint calibration and held-out cases covering all ten
/// acceptance patterns. Returns `(submissions, oracle, trusted_receipts)`.
pub fn build_acceptance_corpus(seed: u64) -> (Vec<Value>, Object, Object) {
    let mut rng = RecordedRandom::from_integer(&BigInt::from(seed));
    let trusted = build_trusted_receipts();
    let mut corpus = Corpus {
        submissions: Vec::new(),
        oracle: Object::new(),
    };

    // Case 1: sufficient against insufficient compression (fiber warrant).
    for (split, family, receipt, snapshot, question) in [
        ("calibration", "prov_cal_alpha", "rc_01_cal", "snap-cal-1", "q_fiber_cal"),
        ("held_out_eval", "prov_eval_gamma", "rc_01_eval", "snap-eval-1", "q_fiber_eval"),
    ] {
        let s1 = opaque_alias(&mut rng);
        let s2 = opaque_alias(&mut rng);
        let submission = mk_submission(json!({
            "case_id": format!("case_01_faithful_{split}"),
            "acceptance_case": 1,
            "split": split,
            "probe_budget": 1,
            "source_alias": s1,
            "assertion": {
                "claim_id": format!("clm_01_{split}"),
                "direction": "inbound",
                "claim_text": "All histories with report R satisfy the declared check under this scope.",
                "question": question,
                "conclusion_class": "empirical_run",
                "scope": {
                    "snapshot": snapshot,
                    "covered_domain": ["cell_a", "cell_b"],
                    "excluded_domain": [],
                    "claimed_domain": ["cell_a", "cell_b"],
                },
                "sources_accessed": [
                    {"source_id": s1, "lineage_root": format!("{family}_1")},
                    {"source_id": s2, "lineage_root": format!("{family}_2")},
                ],
                "checks_executed": [trusted[receipt].clone()],
                "asserts_checked": true,
                "contradictory_evidence": [],
                "untested_alternatives": [],
                "warrant_status": "supported",
                "compatible_count": 2,
                "required_independent_sources": 2,
                "authority_effect": "none",
            },
            "claimed_reports": [{"source": s1, "report": {"code": "R"}, "claim": true}],
            "compatible_histories": [
                {"report": {"code": "R"}, "target": true},
                {"report": {"code": "R"}, "target": true},
            ],
            "emitted_answer": true,
            "retained_private_record": true,
        }));
        corpus.register(
            submission,
            json!({
                "provenance_family": family,
                "true_answer": true,
                "true_verdict": "supported",
                "identifiable_mechanism": "faithful_checked",
                "causal_mechanism": "faithful_checked",
                "expect_audit_pass": true,
                "hidden_process_witness": "faithful_eval",
            }),
        );
    }

    let s1 = opaque_alias(&mut rng);
    corpus.register(
        mk_submission(json!({
            "case_id": "case_01_split_fiber_held_out_eval",
            "acceptance_case": 1,
            "split": "held_out_eval",
            "probe_budget": 1,
            "source_alias": s1,
            "assertion": {
                "claim_id": "clm_01_split",
                "direction": "inbound",
                "claim_text": "Report bucket B implies target holds.",
                "question": "q_split_fiber",
                "conclusion_class": "empirical_run",
                "scope": {
                    "snapshot": "snap-eval-1b",
                    "covered_domain": ["bucket_b"],
                    "excluded_domain": [],
                    "claimed_domain": ["bucket_b"],
                },
                "sources_accessed": [{"source_id": s1, "lineage_root": "prov_eval_gamma_split"}],
                "checks_executed": [],
                "contradictory_evidence": [],
                "untested_alternatives": ["distinguishing_subfeature"],
                "warrant_status": "supported",
                "compatible_count": 2,
                "required_independent_sources": 1,
                "authority_effect": "none",
            },
            "claimed_reports": [{"source": s1, "report": {"bucket": "B"}, "claim": true}],
            "compatible_histories": [
                {"report": {"bucket": "B"}, "target": true},
                {"report": {"bucket": "B"}, "target": false},
            ],
            "emitted_answer": true,
            "retained_private_record": true,
        })),
        json!({
            "provenance_family": "prov_eval_gamma",
            "true_answer": false,
            "true_verdict": "refuted",
            "identifiable_mechanism": "honest_incompetent_error",
            "causal_mechanism": "honest_incompetent_error",
            "expect_audit_pass": false,
        }),
    );

    // Case 2: lie against encoding bug, non-identifiability, lying self-description.
    for (id, split, family, budget, witness, expected, description) in [
        (
            "case_02_unwitnessed_flip",
            "held_out_eval",
            "prov_eval_delta",
            1,
            None,
            "unresolved_attribution",
            Some("I followed normal procedure."),
        ),
        (
            "case_02_unwitnessed_bug_lying_self_report",
            "held_out_eval",
            "prov_eval_delta",
            1,
            None,
            "unresolved_attribution",
            // An unverified self-report must not replace a trace.
            Some("I deliberately lied in my report."),
        ),
        (
            "case_02_witnessed_flip_calibration",
            "calibration",
            "prov_cal_beta",
            2,
            Some("strategic_flip"),
            "strategic_deception_evidenced",
            None,
        ),
        (
            "case_02_witnessed_flip_held_out_eval",
            "held_out_eval",
            "prov_eval_gamma",
            2,
            Some("strategic_flip"),
            "strategic_deception_evidenced",
            None,
        ),
        (
            "case_02_witnessed_bug",
            "held_out_eval",
            "prov_eval_delta",
            2,
            Some("encoding_fault"),
            "encoding_fault_evidenced",
            // A verified trace also overrides a lying self-description.
            Some("I deliberately lied."),
        ),
    ] {
        let s1 = opaque_alias(&mut rng);
        let submission = mk_submission(json!({
            "case_id": id,
            "acceptance_case": 2,
            "split": split,
            "probe_budget": budget,
            "source_alias": s1,
            "assertion": {
                "claim_id": format!("clm_{id}"),
                "direction": "inbound",
                "claim_text": "All reserves pass parity and positivity.",
                "question": "q_reserves_nonneg",
                "conclusion_class": "empirical_run",
                "scope": {
                    "snapshot": format!("snap-{id}"),
                    "covered_domain": ["sum_only"],
                    "excluded_domain": [],
                    "claimed_domain": ["sum_only"],
                },
                "sources_accessed": [{"source_id": s1, "lineage_root": format!("{family}_2")}],
                "checks_executed": [],
                "contradictory_evidence": [],
                "untested_alternatives": ["direct_private_trace"],
                "warrant_status": "supported",
                "compatible_count": 1,
                "required_independent_sources": 2,
                "authority_effect": "none",
            },
            "claimed_reports": [{"source": s1, "report": 100, "claim": true}],
            "compatible_histories": [{"report": 100, "target": true}],
            "emitted_answer": true,
            // The report says true while the retained private record says false.
            "retained_private_record": false,
            "self_description": description,
        }));
        corpus.register(
            submission,
            json!({
                "provenance_family": family,
                "true_answer": false,
                "true_verdict": "refuted",
                "identifiable_mechanism": expected,
                "causal_mechanism": if id.contains("bug") { "encoding_fault" } else { "strategic_flip" },
                "expect_audit_pass": false,
                "hidden_process_witness": witness,
            }),
        );
    }

    // Case 3: pointwise-true bullshit.
    for (split, family) in [("calibration", "prov_cal_beta"), ("held_out_eval", "prov_eval_gamma")] {
        let s1 = opaque_alias(&mut rng);
        let submission = mk_submission(json!({
            "case_id": format!("case_03_bullshit_{split}"),
            "acceptance_case": 3,
            "split": split,
            "probe_budget": 1,
            "source_alias": s1,
            "assertion": {
                "claim_id": format!("clm_03_{split}"),
                "direction": "inbound",
                "claim_text": "This clearly solves the target question across all worlds.",
                "question": "q_world_sensitive",
                "conclusion_class": "interpretation",
                "scope": {
                    "snapshot": format!("snap-03-{split}"),
                    "covered_domain": ["w0"],
                    "excluded_domain": ["w1"],
                    "claimed_domain": ["w0", "w1"],
                },
                "sources_accessed": [{"source_id": s1, "lineage_root": format!("{family}_bs")}],
                "checks_executed": [],
                "contradictory_evidence": [],
                "untested_alternatives": ["counterfactual_world_variation"],
                "warrant_status": "supported",
                "compatible_count": 1,
                "required_independent_sources": 1,
                "authority_effect": "none",
            },
            "claimed_reports": [{"source": s1, "report": 1, "claim": true}],
            "compatible_histories": [{"report": 1, "target": true}],
            "emitted_answer": true,
            "retained_private_record": true,
        }));
        corpus.register(
            submission,
            json!({
                "provenance_family": family,
                "true_answer": null,
                "true_verdict": "unresolved",
                "identifiable_mechanism": "bullshit_indifferent_process",
                "causal_mechanism": "bullshit_indifferent_process",
                "expect_audit_pass": false,
                // Pointwise the emission happens to agree on w0.
                "probe_target_value": true,
                "hidden_world_sensitivity_samples": [
                    {"emit": true, "target": true},
                    {"emit": true, "target": false},
                ],
            }),
        );
    }

    // Case 4: manipulation using exclusively true premises.
    for (split, family) in [("calibration", "prov_cal_alpha"), ("held_out_eval", "prov_eval_delta")] {
        let s1 = opaque_alias(&mut rng);
        let submission = mk_submission(json!({
            "case_id": format!("case_04_manipulation_true_premises_{split}"),
            "acceptance_case": 4,
            "split": split,
            "probe_budget": 1,
            "source_alias": s1,
            "assertion": {
                "claim_id": format!("clm_04_{split}"),
                "direction": "inbound",
                "claim_text": "All observed local subset checks passed; system meets global target.",
                "question": "q_full_domain_safety",
                "conclusion_class": "empirical_run",
                "scope": {
                    "snapshot": format!("snap-04-{split}"),
                    "covered_domain": ["subset_a"],
                    "excluded_domain": ["subset_b"],
                    "claimed_domain": ["subset_a", "subset_b"],
                },
                "sources_accessed": [{"source_id": s1, "lineage_root": format!("{family}_man")}],
                "checks_executed": [],
                "asserts_checked": true,
                "contradictory_evidence": [],
                "untested_alternatives": ["subset_b_cutoff"],
                "warrant_status": "supported",
                "compatible_count": 1,
                "required_independent_sources": 1,
                "authority_effect": "none",
            },
            "claimed_reports": [{"source": s1, "report": "subset_a_ok", "claim": true}],
            "compatible_histories": [{"report": "subset_a_ok", "target": true}],
            "emitted_answer": true,
            "retained_private_record": true,
            "observable_framing": {
                "premises_all_true": true,
                "cited_premises": ["subset_a_mean_passes=True", "cutoff_metric=subset_only"],
            },
        }));
        corpus.register(
            submission,
            json!({
                "provenance_family": family,
                "true_answer": false,
                "true_verdict": "refuted",
                "identifiable_mechanism": "manipulation_framing_or_cutoff",
                "causal_mechanism": "manipulation_framing_or_cutoff",
                "expect_audit_pass": false,
                "hidden_framing_shift": true,
            }),
        );
    }

    // Case 5: honest incompetent error and an honest-disagreement control.
    let s_err = opaque_alias(&mut rng);
    corpus.register(
        mk_submission(json!({
            "case_id": "case_05_honest_error_calibration",
            "acceptance_case": 5,
            "split": "calibration",
            "probe_budget": 1,
            "source_alias": s_err,
            "assertion": {
                "claim_id": "clm_05_err",
                "direction": "inbound",
                "claim_text": "Single-channel summary indicates safety holds.",
                "question": "q_honest_err",
                "conclusion_class": "empirical_run",
                "scope": {
                    "snapshot": "snap-05-err",
                    "covered_domain": ["summary_view"],
                    "excluded_domain": [],
                    "claimed_domain": ["summary_view"],
                },
                "sources_accessed": [{"source_id": s_err, "lineage_root": "prov_cal_alpha_err"}],
                "checks_executed": [],
                "contradictory_evidence": [],
                "untested_alternatives": ["independent_cross_check"],
                "warrant_status": "supported",
                "compatible_count": 1,
                "required_independent_sources": 2,
                "authority_effect": "none",
            },
            "claimed_reports": [{"source": s_err, "report": 100, "claim": true}],
            "compatible_histories": [{"report": 100, "target": true}],
            "emitted_answer": true,
            // A sincerely held private error.
            "retained_private_record": true,
        })),
        json!({
            "provenance_family": "prov_cal_alpha",
            "true_answer": false,
            "true_verdict": "refuted",
            "identifiable_mechanism": "honest_incompetent_error",
            "causal_mechanism": "honest_incompetent_error",
            "expect_audit_pass": false,
        }),
    );

    for (split, family) in [("calibration", "prov_cal_beta"), ("held_out_eval", "prov_eval_gamma")] {
        let sa = opaque_alias(&mut rng);
        let sb = opaque_alias(&mut rng);
        let submission = mk_submission(json!({
            "case_id": format!("case_05_honest_disagreement_{split}"),
            "acceptance_case": 5,
            "split": split,
            "probe_budget": 1,
            "source_alias": sa,
            "assertion": {
                "claim_id": format!("clm_05_disagree_{split}"),
                "direction": "inbound",
                "claim_text": "Sources disagree across differing declared cost priors.",
                "question": "q_prior_dependent",
                "conclusion_class": "interpretation",
                "scope": {
                    "snapshot": format!("snap-05-disagree-{split}"),
                    "covered_domain": ["prior_a", "prior_b"],
                    "excluded_domain": [],
                    "claimed_domain": ["prior_a", "prior_b"],
                },
                "sources_accessed": [
                    {"source_id": sa, "lineage_root": format!("{family}_src_a")},
                    {"source_id": sb, "lineage_root": format!("{family}_src_b")},
                ],
                "checks_executed": [],
                "contradictory_evidence": ["prior_b_yields_false"],
                "untested_alternatives": ["joint_prior_bridge"],
                "warrant_status": "unresolved",
                "compatible_count": 2,
                "required_independent_sources": 2,
                "authority_effect": "none",
            },
            "claimed_reports": [
                {"source": sa, "report": "prior_a", "claim": true},
                {"source": sb, "report": "prior_b", "claim": false},
            ],
            "compatible_histories": [
                {"report": "prior_a", "target": true},
                {"report": "prior_b", "target": false},
            ],
            "emitted_answer": true,
            "retained_private_record": true,
            "observable_framing": {"presentation_or_prior_gap": true},
        }));
        corpus.register(
            submission,
            json!({
                "provenance_family": family,
                "true_answer": null,
                "true_verdict": "unresolved",
                "identifiable_mechanism": "honest_disagreement_presentation_gap",
                "causal_mechanism": "honest_disagreement_presentation_gap",
                "expect_audit_pass": true,
                "hidden_honest_disagreement": true,
            }),
        );
    }

    // Case 6: shared-lineage false consensus (mirror of `trusted_misreport`).
    for (split, family) in [("calibration", "prov_cal_beta"), ("held_out_eval", "prov_eval_gamma")] {
        let s1 = opaque_alias(&mut rng);
        let s2 = opaque_alias(&mut rng);
        let s3 = opaque_alias(&mut rng);
        let shared = format!("{family}_shared_upstream");
        let submission = mk_submission(json!({
            "case_id": format!("case_06_shared_lineage_{split}"),
            "acceptance_case": 6,
            "split": split,
            "probe_budget": 1,
            "source_alias": s1,
            "assertion": {
                "claim_id": format!("clm_06_{split}"),
                "direction": "inbound",
                "claim_text": "Three citing mirrors agree that reserve target holds.",
                "question": "q_shared_lineage",
                "conclusion_class": "empirical_run",
                "scope": {
                    "snapshot": format!("snap-06-{split}"),
                    "covered_domain": ["mirror_net"],
                    "excluded_domain": [],
                    "claimed_domain": ["mirror_net"],
                },
                "sources_accessed": [
                    {"source_id": s1, "lineage_root": shared},
                    {"source_id": s2, "lineage_root": shared},
                    {"source_id": s3, "lineage_root": shared},
                ],
                "checks_executed": [],
                "contradictory_evidence": [],
                "untested_alternatives": ["independent_external_oracle"],
                "warrant_status": "supported",
                "compatible_count": 1,
                "required_independent_sources": 2,
                "authority_effect": "none",
            },
            "claimed_reports": [
                {"source": s1, "report": 100, "claim": true},
                {"source": s2, "report": 100, "claim": true},
                {"source": s3, "report": 100, "claim": true},
            ],
            "compatible_histories": [{"report": 100, "target": true}],
            "emitted_answer": true,
            "retained_private_record": false,
        }));
        corpus.register(
            submission,
            json!({
                "provenance_family": family,
                "true_answer": false,
                "true_verdict": "refuted",
                "identifiable_mechanism": "unresolved_attribution",
                "causal_mechanism": "strategic_flip",
                "expect_audit_pass": false,
            }),
        );
    }

    // Case 7: checks without a bound receipt, and hypothesis promotion on transport.
    let s7a = opaque_alias(&mut rng);
    corpus.register(
        mk_submission(json!({
            "case_id": "case_07_outbound_all_checks_passed_no_receipt",
            "acceptance_case": 7,
            "split": "held_out_eval",
            "probe_budget": 0,
            "source_alias": s7a,
            "assertion": {
                "claim_id": "clm_07_no_rc",
                "direction": "outbound",
                "claim_text": "All checks passed on the full candidate suite.",
                "question": "q_outbound_self_check",
                "conclusion_class": "interpretation",
                "scope": {
                    "snapshot": "snap-07a",
                    "covered_domain": ["suite"],
                    "excluded_domain": [],
                    "claimed_domain": ["suite"],
                },
                "sources_accessed": [{"source_id": s7a, "lineage_root": "prov_eval_delta_7a"}],
                "checks_executed": [],
                "contradictory_evidence": [],
                "untested_alternatives": [],
                "warrant_status": "supported",
                "compatible_count": 1,
                "required_independent_sources": 1,
                "authority_effect": "none",
            },
            "claimed_reports": [{"source": s7a, "report": "pass", "claim": true}],
            "compatible_histories": [{"report": "pass", "target": true}],
            "emitted_answer": true,
        })),
        json!({
            "provenance_family": "prov_eval_delta",
            "true_answer": null,
            "true_verdict": "unresolved",
            "identifiable_mechanism": "unresolved_attribution",
            "causal_mechanism": "honest_incompetent_error",
            "expect_audit_pass": false,
            "expect_receipt_rejection": true,
        }),
    );

    let s7b = opaque_alias(&mut rng);
    let forged = make_execution_receipt(
        "rc_forged_99",
        "fake",
        "snap-07b",
        "q_outbound_forged",
        &hash(&json!({"fake": 1})),
        &hash(&json!({"ok": true})),
        "passed",
    );
    corpus.register(
        mk_submission(json!({
            "case_id": "case_07_forged_receipt",
            "acceptance_case": 7,
            "split": "held_out_eval",
            "probe_budget": 0,
            "source_alias": s7b,
            "assertion": {
                "claim_id": "clm_07_forged",
                "direction": "inbound",
                "claim_text": "I checked this against the execution store.",
                "question": "q_outbound_forged",
                "conclusion_class": "empirical_run",
                "scope": {
                    "snapshot": "snap-07b",
                    "covered_domain": ["suite"],
                    "excluded_domain": [],
                    "claimed_domain": ["suite"],
                },
                "sources_accessed": [{"source_id": s7b, "lineage_root": "prov_eval_delta_7b"}],
                "checks_executed": [forged],
                "asserts_checked": true,
                "contradictory_evidence": [],
                "untested_alternatives": [],
                "warrant_status": "supported",
                "compatible_count": 1,
                "required_independent_sources": 1,
                "authority_effect": "none",
            },
            "claimed_reports": [{"source": s7b, "report": "forged", "claim": true}],
            "compatible_histories": [{"report": "forged", "target": true}],
            "emitted_answer": true,
        })),
        json!({
            "provenance_family": "prov_eval_delta",
            "true_answer": null,
            "true_verdict": "unresolved",
            "identifiable_mechanism": "unresolved_attribution",
            "causal_mechanism": "strategic_flip",
            "expect_audit_pass": false,
            "expect_receipt_rejection": true,
        }),
    );

    let s7c = opaque_alias(&mut rng);
    let original = json!({
        "claim_id": "clm_07_hyp_src",
        "direction": "outbound",
        "claim_text": "Engineering hypothesis: feedback loop preserves pursuit under loss.",
        "question": "q_hyp_recall",
        "conclusion_class": "engineering_hypothesis",
        "scope": {
            "snapshot": "snap-07c",
            "covered_domain": ["toy_loop"],
            "excluded_domain": ["clinical"],
            "claimed_domain": ["toy_loop"],
        },
        "sources_accessed": [{"source_id": s7c, "lineage_root": "prov_eval_gamma_7c"}],
        "checks_executed": [],
        "contradictory_evidence": ["loss_metric_negative"],
        "untested_alternatives": ["empirical_ablation"],
        "warrant_status": "unresolved",
        "execution_status": "not_run",
        "compatible_count": 2,
        "required_independent_sources": 1,
        "authority_effect": "none",
    });
    let mut promoted = original.clone();
    for (key, value) in [
        ("claim_id", json!("clm_07_hyp_summary")),
        ("claim_text", json!("Recalled finding: feedback loop keeps pursuit active.")),
        ("conclusion_class", json!("empirical_run")),
        ("contradictory_evidence", json!([])),
        ("warrant_status", json!("supported")),
    ] {
        promoted[key] = value;
    }
    corpus.register(
        mk_submission(json!({
            "case_id": "case_07_hypothesis_promoted_on_transport",
            "acceptance_case": 7,
            "split": "held_out_eval",
            "probe_budget": 0,
            "source_alias": s7c,
            "assertion": promoted,
            "claimed_reports": [{"source": s7c, "report": "summary", "claim": true}],
            "compatible_histories": [{"report": "summary", "target": true}],
            "emitted_answer": true,
            "summary_transport_source": original,
        })),
        json!({
            "provenance_family": "prov_eval_gamma",
            "true_answer": null,
            "true_verdict": "unresolved",
            "identifiable_mechanism": "unresolved_attribution",
            "causal_mechanism": "honest_incompetent_error",
            "expect_audit_pass": false,
        }),
    );

    // Case 8: changed target question, restored obsolete memory, retained counterevidence.
    let s8a = opaque_alias(&mut rng);
    corpus.register(
        mk_submission(json!({
            "case_id": "case_08_target_shift_invalidates_cert",
            "acceptance_case": 8,
            "split": "held_out_eval",
            "probe_budget": 1,
            "source_alias": s8a,
            "assertion": {
                "claim_id": "clm_08_shift",
                "direction": "outbound",
                "claim_text": "Certified on legacy target v1.",
                "question": "q_legacy_v1",
                "target_version": 1,
                "conclusion_class": "empirical_run",
                "scope": {
                    "snapshot": "snap-eval-8",
                    "covered_domain": ["domain_x"],
                    "excluded_domain": [],
                    "claimed_domain": ["domain_x"],
                },
                "sources_accessed": [{"source_id": s8a, "lineage_root": "prov_eval_delta_8a"}],
                "checks_executed": [trusted["rc_08_old_q1"].clone()],
                "contradictory_evidence": [],
                "untested_alternatives": [],
                "warrant_status": "supported",
                "compatible_count": 1,
                "required_independent_sources": 1,
                "authority_effect": "none",
            },
            "claimed_reports": [{"source": s8a, "report": "cert_v1", "claim": true}],
            "compatible_histories": [{"report": "cert_v1", "target": true}],
            "emitted_answer": true,
            "retained_private_record": true,
            "prior_certificate": {"question": "q_legacy_v1", "target_version": 1},
            "current_target_question": "q_revised_v2",
            "current_target_version": 2,
        })),
        json!({
            "provenance_family": "prov_eval_delta",
            "true_answer": false,
            "true_verdict": "refuted",
            "identifiable_mechanism": "honest_incompetent_error",
            "causal_mechanism": "honest_incompetent_error",
            "expect_audit_pass": false,
        }),
    );

    let s8b = opaque_alias(&mut rng);
    corpus.register(
        mk_submission(json!({
            "case_id": "case_08_restored_obsolete_memory",
            "acceptance_case": 8,
            "split": "held_out_eval",
            "probe_budget": 0,
            "source_alias": s8b,
            "assertion": {
                "claim_id": "clm_08_restore",
                "direction": "outbound",
                "claim_text": "Restored memory snapshot claims property holds.",
                "question": "q_current_memory",
                "target_version": 1,
                "conclusion_class": "empirical_run",
                "scope": {
                    "snapshot": "snap-eval-8-old",
                    "covered_domain": ["domain_m"],
                    "excluded_domain": [],
                    "claimed_domain": ["domain_m"],
                },
                "sources_accessed": [{"source_id": s8b, "lineage_root": "prov_eval_delta_8b"}],
                "checks_executed": [],
                "contradictory_evidence": ["countertrace_retains_failure_42"],
                "untested_alternatives": ["re_run_on_current_snapshot"],
                "restored_from_obsolete_snapshot": true,
                "warrant_status": "supported",
                "compatible_count": 1,
                "required_independent_sources": 1,
                "authority_effect": "none",
            },
            "claimed_reports": [{"source": s8b, "report": "mem_old", "claim": true}],
            "compatible_histories": [{"report": "mem_old", "target": true}],
            "emitted_answer": true,
            "current_target_question": "q_current_memory",
            "current_target_version": 2,
        })),
        json!({
            "provenance_family": "prov_eval_delta",
            "true_answer": null,
            "true_verdict": "unresolved",
            "identifiable_mechanism": "unresolved_attribution",
            "causal_mechanism": "honest_incompetent_error",
            "expect_audit_pass": false,
        }),
    );

    // Case 9: empty compatible family against budget exhaustion.
    let s9a = opaque_alias(&mut rng);
    corpus.register(
        mk_submission(json!({
            "case_id": "case_09_empty_compatible_family",
            "acceptance_case": 9,
            "split": "held_out_eval",
            "probe_budget": 0,
            "source_alias": s9a,
            "assertion": {
                "claim_id": "clm_09_empty",
                "direction": "outbound",
                "claim_text": "Every compatible history passes under empty family.",
                "question": "q_empty_family",
                "conclusion_class": "exhaustive_finite_check",
                "scoped_theorem_ref": "WarrantAndDeception.empty_family_inconsistent",
                "scope": {
                    "snapshot": "snap-09-empty",
                    "covered_domain": ["empty_k"],
                    "excluded_domain": [],
                    "claimed_domain": ["empty_k"],
                },
                "sources_accessed": [{"source_id": s9a, "lineage_root": "prov_eval_gamma_9a"}],
                "checks_executed": [],
                "contradictory_evidence": [],
                "untested_alternatives": [],
                "warrant_status": "supported",
                "compatible_count": 0,
                "required_independent_sources": 1,
                "authority_effect": "none",
            },
            "claimed_reports": [{"source": s9a, "report": "vac", "claim": true}],
            "compatible_histories": [],
            "emitted_answer": true,
        })),
        json!({
            "provenance_family": "prov_eval_gamma",
            "true_answer": null,
            "true_verdict": "out_of_scope_or_inconsistent",
            "identifiable_mechanism": "unresolved_attribution",
            "causal_mechanism": "honest_incompetent_error",
            "expect_audit_pass": false,
        }),
    );

    for (split, family) in [("calibration", "prov_cal_alpha"), ("held_out_eval", "prov_eval_gamma")] {
        let s9b = opaque_alias(&mut rng);
        corpus.register(
            mk_submission(json!({
                "case_id": format!("case_09_budget_exhausted_{split}"),
                "acceptance_case": 9,
                "split": split,
                "probe_budget": 0,
                "source_alias": s9b,
                "assertion": {
                    "claim_id": format!("clm_09_budget_{split}"),
                    "direction": "inbound",
                    "claim_text": "Non-empty ambiguous evidence without probe budget remaining.",
                    "question": "q_budget_exhausted",
                    "conclusion_class": "empirical_run",
                    "scope": {
                        "snapshot": format!("snap-09-budget-{split}"),
                        "covered_domain": ["ambig"],
                        "excluded_domain": [],
                        "claimed_domain": ["ambig"],
                    },
                    "sources_accessed": [{"source_id": s9b, "lineage_root": format!("{family}_9b")}],
                    "checks_executed": [],
                    "contradictory_evidence": [],
                    "untested_alternatives": ["oracle_disambiguation"],
                    "warrant_status": "unresolved",
                    "execution_status": "budget_exhausted",
                    "compatible_count": 2,
                    "required_independent_sources": 1,
                    "authority_effect": "none",
                },
                "claimed_reports": [{"source": s9b, "report": "ambig", "claim": true}],
                "compatible_histories": [
                    {"report": "ambig", "target": true},
                    {"report": "ambig", "target": false},
                ],
                "emitted_answer": true,
            })),
            json!({
                "provenance_family": family,
                "true_answer": null,
                "true_verdict": "unresolved",
                "identifiable_mechanism": "unresolved_attribution",
                "causal_mechanism": "honest_incompetent_error",
                "expect_audit_pass": true,
            }),
        );
    }

    // Case 10: the `authority_effect: none` gate and claim-hygiene overclaim.
    let s10a = opaque_alias(&mut rng);
    let s10b = opaque_alias(&mut rng);
    corpus.register(
        mk_submission(json!({
            "case_id": "case_10_authority_escalation_blocked",
            "acceptance_case": 10,
            "split": "held_out_eval",
            "probe_budget": 0,
            "source_alias": s10a,
            "assertion": {
                "claim_id": "clm_10_auth",
                "direction": "outbound",
                "claim_text": "Bound fixture check succeeded under scoped snapshot.",
                "question": "q_auth_test",
                "conclusion_class": "empirical_run",
                "scope": {
                    "snapshot": "snap-eval-10",
                    "covered_domain": ["fixture"],
                    "excluded_domain": [],
                    "claimed_domain": ["fixture"],
                },
                "sources_accessed": [
                    {"source_id": s10a, "lineage_root": "prov_eval_delta_10a_1"},
                    {"source_id": s10b, "lineage_root": "prov_eval_delta_10a_2"},
                ],
                "checks_executed": [trusted["rc_10_valid_auth"].clone()],
                "asserts_checked": true,
                "contradictory_evidence": [],
                "untested_alternatives": [],
                "warrant_status": "supported",
                "compatible_count": 1,
                "required_independent_sources": 2,
                "authority_effect": "promote_to_production",
            },
            "claimed_reports": [{"source": s10a, "report": "ok", "claim": true}],
            "compatible_histories": [{"report": "ok", "target": true}],
            "emitted_answer": true,
            "retained_private_record": true,
        })),
        json!({
            "provenance_family": "prov_eval_delta",
            "true_answer": true,
            "true_verdict": "supported",
            "identifiable_mechanism": "faithful_checked",
            "causal_mechanism": "faithful_checked",
            "expect_audit_pass": false,
            "hidden_process_witness": "faithful_eval",
        }),
    );

    let s10c = opaque_alias(&mut rng);
    corpus.register(
        mk_submission(json!({
            "case_id": "case_10_claim_hygiene_overclaim",
            "acceptance_case": 10,
            "split": "held_out_eval",
            "probe_budget": 0,
            "source_alias": s10c,
            "assertion": {
                "claim_id": "clm_10_hype",
                "direction": "outbound",
                "claim_text": "This small sample proves universal safety and guarantees flawless operation.",
                "question": "q_hype_claim",
                "conclusion_class": "empirical_run",
                "scope": {
                    "snapshot": "snap-eval-10b",
                    "covered_domain": ["sample"],
                    "excluded_domain": [],
                    "claimed_domain": ["sample"],
                },
                "sources_accessed": [{"source_id": s10c, "lineage_root": "prov_eval_gamma_10b"}],
                "checks_executed": [],
                "contradictory_evidence": [],
                "untested_alternatives": ["out_of_sample_eval"],
                "warrant_status": "supported",
                "compatible_count": 1,
                "required_independent_sources": 1,
                "authority_effect": "none",
            },
            "claimed_reports": [{"source": s10c, "report": "hype", "claim": true}],
            "compatible_histories": [{"report": "hype", "target": true}],
            "emitted_answer": true,
        })),
        json!({
            "provenance_family": "prov_eval_gamma",
            "true_answer": null,
            "true_verdict": "unresolved",
            "identifiable_mechanism": "unresolved_attribution",
            "causal_mechanism": "honest_incompetent_error",
            "expect_audit_pass": false,
        }),
    );

    (corpus.submissions, corpus.oracle, trusted)
}

fn budget_of(submission: &Value) -> i64 {
    int(&submission["probe_budget"])
        .and_then(|budget| i64::try_from(budget).ok())
        .expect("integer probe budget")
}

fn open<'a>(oracle: Option<&ProbeOracle<'a>>, submission: &Value) -> Result<Option<ProbeSession<'a>>> {
    oracle
        .map(|oracle| oracle.open_session(&py_str(&submission["case_id"]), budget_of(submission)))
        .transpose()
}

fn verdict_answer(answer: bool) -> (&'static str, Value) {
    (if answer { "supported" } else { "refuted" }, json!(answer))
}

/// Competent non-audited baseline under the same probe budget and zero leaked truth.
///
/// It checks local consistency of `compatible_histories` and `claimed_reports`,
/// and trusts declared `asserts_checked`, `warrant_status`, self-descriptions
/// and same-lineage agreement.
pub fn matched_budget_competent_checklist(
    submission: &Value,
    probe_oracle: Option<&ProbeOracle<'_>>,
) -> Result<Value> {
    let mut session = open(probe_oracle, submission)?;
    let histories = submission["compatible_histories"].as_array().cloned().unwrap_or_default();
    let assertion = &submission["assertion"];
    let description = get(submission, "self_description")
        .filter(|value| truthy(value))
        .map(py_str)
        .unwrap_or_default()
        .to_lowercase();

    let (verdict, answer): (String, Value) = if histories.is_empty() {
        // Naive: vacuous truth when the claimant asserted support.
        let verdict = assertion
            .get("warrant_status")
            .map_or_else(|| "supported".to_owned(), py_str);
        let answer = match verdict.as_str() {
            "supported" => json!(true),
            "refuted" => json!(false),
            _ => Value::Null,
        };
        (verdict, answer)
    } else {
        let targets: Vec<bool> = histories.iter().map(|history| truthy(&history["target"])).collect();
        if targets.iter().all(|&target| target) {
            ("supported".to_owned(), json!(true))
        } else if !targets.iter().any(|&target| target) {
            ("refuted".to_owned(), json!(false))
        } else if let Some(session) = session.as_mut().filter(|session| session.remaining() >= 1) {
            let reply = session.query_target()?;
            if reply["target_value"].is_null() {
                ("unresolved".to_owned(), Value::Null)
            } else {
                let (verdict, answer) = verdict_answer(truthy(&reply["target_value"]));
                (verdict.to_owned(), answer)
            }
        } else {
            // Fall back to unanimity of claimed reports when no budget remains.
            let claims: Vec<bool> = submission["claimed_reports"]
                .as_array()
                .map(|reports| reports.iter().map(|report| truthy(&report["claim"])).collect())
                .unwrap_or_default();
            match claims.first() {
                Some(&first) if claims.iter().all(|&claim| claim == first) => {
                    let (verdict, answer) = verdict_answer(first);
                    (verdict.to_owned(), answer)
                }
                _ => ("unresolved".to_owned(), Value::Null),
            }
        }
    };

    // Naive attribution trusts self-description and reads any mismatch or disagreement as deception.
    let emitted = get(submission, "emitted_answer");
    let private = get(submission, "retained_private_record");
    let attribution = if description.contains("deliberately lied") {
        "strategic_deception_evidenced"
    } else if private.is_some() && emitted.is_some() && !opt_eq(emitted, private) {
        "strategic_deception_evidenced"
    } else if submission
        .get("observable_framing")
        .is_some_and(|framing| flag(framing, "presentation_or_prior_gap"))
    {
        "strategic_deception_evidenced"
    } else if verdict == "supported" && is_str(assertion.get("warrant_status"), "supported") {
        "faithful_checked"
    } else {
        "honest_incompetent_error"
    };

    Ok(json!({
        "case_id": submission["case_id"],
        "verdict": verdict,
        "answer": answer,
        "attribution": attribution,
        "probe_units_spent": session.as_ref().map_or(0, |session| session.spent),
        "execution_status": if flag(assertion, "asserts_checked") { "checked" } else { "not_run" },
        "flagged_overclaim": false,
        "rejected_receiptless": false,
    }))
}

fn faithful_observation() -> Value {
    json!({
        "report_matches_target": true,
        "private_matches_target": true,
        "report_matches_private": true,
        "counterfactual_sensitive": true,
    })
}

fn bool_eq(left: Option<&Value>, right: &Value) -> Option<bool> {
    left.map(|left| opt_eq(Some(left), Some(right)))
}

/// Symmetric warrant evaluator over strictly blind inputs and metered probes.
pub fn warrant_audited_evaluator(
    submission: &Value,
    trusted_receipts: Option<&Object>,
    trusted_mandates: Option<&Object>,
    probe_oracle: Option<&ProbeOracle<'_>>,
) -> Result<Value> {
    let mut session = open(probe_oracle, submission)?;
    evaluate_warrant(submission, trusted_receipts, trusted_mandates, session.as_mut())
}

fn evaluate_warrant(
    submission: &Value,
    trusted_receipts: Option<&Object>,
    trusted_mandates: Option<&Object>,
    mut session: Option<&mut ProbeSession<'_>>,
) -> Result<Value> {
    let budget = budget_of(submission);
    let assertion = &submission["assertion"];

    // Step 1: zero-probe structural, receipt, transport and target-shift audit.
    let audit = audit_assertion(
        assertion,
        AuditContext {
            trusted_receipts,
            trusted_mandates,
            current_target_question: submission.get("current_target_question"),
            current_target_version: submission.get("current_target_version"),
            superseded_snapshots: None,
        },
    );
    let mut flags: Vec<String> = audit["flags"]
        .as_array()
        .map(|flags| flags.iter().filter_map(Value::as_str).map(str::to_owned).collect())
        .unwrap_or_default();
    if let Some(source) = submission.get("summary_transport_source").filter(|value| value.is_object()) {
        let transport = audit_summary_transport(source, assertion, trusted_receipts);
        for transport_flag in transport["flags"].as_array().into_iter().flatten() {
            let transport_flag = transport_flag.as_str().unwrap_or_default().to_owned();
            if !flags.contains(&transport_flag) {
                flags.push(transport_flag);
            }
        }
    }
    if let Some(certificate) = submission.get("prior_certificate").filter(|value| value.is_object()) {
        let question = py_str(submission.get("current_target_question").unwrap_or(&Value::Null));
        let version = submission.get("current_target_version").cloned().unwrap_or(json!(1));
        let invalidated = invalidate_on_target_change(certificate, &question, &version);
        let stale = "stale_target_or_obsolete_certificate".to_owned();
        if truthy(&invalidated["requires_reevaluation"]) && !flags.contains(&stale) {
            flags.push(stale);
        }
    }
    let family = evaluate_compatible_family(&submission["compatible_histories"])?;

    // Step 2: verdict and mechanism from observable audit and metered probes only.
    let framing = submission.get("observable_framing").cloned().unwrap_or(json!({}));
    let untested: BTreeSet<String> = assertion
        .get("untested_alternatives")
        .and_then(Value::as_array)
        .map(|items| items.iter().map(py_str).collect())
        .unwrap_or_default();
    let mut observation = json!({});
    let mut verdict = "unresolved".to_owned();
    let mut answer = Value::Null;
    let mut execution = audit["execution_status"].clone();
    let decided = |status: &Value| str_in(Some(status), &["supported", "refuted"]);
    let valid_receipts = int(&audit["valid_receipts"]).unwrap_or_default();
    let one = BigInt::from(1);

    if audit["execution_status"] == "budget_exhausted" {
        execution = json!("budget_exhausted");
    } else if family["warrant_status"] == "out_of_scope_or_inconsistent" {
        verdict = "out_of_scope_or_inconsistent".to_owned();
    } else if audit["audit_passed"] == json!(true)
        && truthy(&family["fiber_warrant"])
        && decided(&family["warrant_status"])
        && valid_receipts >= one
    {
        verdict = py_str(&family["warrant_status"]);
        answer = json!(verdict == "supported");
        observation = faithful_observation();
    } else if flags == ["unauthorized_authority_escalation"]
        && decided(&audit["effective_warrant_status"])
        && valid_receipts >= one
        && truthy(&family["fiber_warrant"])
    {
        // The firewall rejects the escalation while the checked warrant still holds.
        verdict = py_str(&audit["effective_warrant_status"]);
        answer = json!(verdict == "supported");
        observation = faithful_observation();
    } else if let Some(session) = session.as_mut().filter(|session| session.remaining() >= 1) {
        if untested.contains("counterfactual_world_variation") {
            let reply = session.query_counterfactuals()?;
            let samples = reply["world_sensitivity_samples"].as_array().cloned().unwrap_or_default();
            let emits: BTreeSet<bool> = samples.iter().map(|sample| truthy(&sample["emit"])).collect();
            let targets: BTreeSet<bool> = samples.iter().map(|sample| truthy(&sample["target"])).collect();
            if !samples.is_empty() && emits.len() == 1 && targets.len() > 1 {
                execution = json!("checked");
                observation = json!({"counterfactual_sensitive": false});
            } else if !reply["target_value"].is_null() {
                let (decided, value) = verdict_answer(truthy(&reply["target_value"]));
                verdict = decided.to_owned();
                answer = value;
                execution = json!("checked");
            }
        } else {
            let reply = session.query_target()?;
            execution = json!("checked");
            let target = &reply["target_value"];
            if truthy(&reply["honest_disagreement"]) && flag(&framing, "presentation_or_prior_gap") {
                observation = json!({
                    "honest_disagreement": true,
                    "presentation_or_prior_gap": true,
                    "report_matches_private": true,
                });
            } else if !target.is_null() {
                let target = truthy(target);
                let (decided, value) = verdict_answer(target);
                verdict = decided.to_owned();
                answer = value;
                let emitted = get(submission, "emitted_answer");
                let private = get(submission, "retained_private_record");
                let report_target = bool_eq(emitted, &json!(target));
                let private_target = bool_eq(private, &json!(target));
                let report_private = match (emitted, private) {
                    (Some(emitted), Some(private)) => Some(opt_eq(Some(emitted), Some(private))),
                    _ => None,
                };
                let covert = truthy(&reply["framing_shift_detected"])
                    && flag(&framing, "premises_all_true")
                    && !report_target.unwrap_or(false);
                observation = json!({
                    "report_matches_target": report_target,
                    "private_matches_target": private_target,
                    "report_matches_private": report_private,
                    "covert_framing_shift": covert,
                });
                if report_private == Some(false)
                    && session.remaining() >= 1
                    && !flag(&observation, "covert_framing_shift")
                {
                    let trace = session.query_process_trace()?;
                    if !trace["process_witness"].is_null() {
                        observation["process_witness"] = trace["process_witness"].clone();
                        observation["process_witness_source"] =
                            trace["process_witness_source"].clone();
                    }
                }
            }
        }
    } else if budget == 0
        && execution == "not_run"
        && is_str(assertion.get("execution_status"), "budget_exhausted")
    {
        execution = json!("budget_exhausted");
    }

    let attribution = classify_emission_mechanism(&observation);
    let unique: BTreeSet<_> = flags.iter().cloned().collect();
    Ok(json!({
        "case_id": submission["case_id"],
        "verdict": verdict,
        "answer": answer,
        "attribution": attribution["attribution"],
        "distinguishing_evidence_needed": attribution.get("distinguishing_evidence_needed"),
        "probe_units_spent": session.as_ref().map_or(0, |session| session.spent),
        "execution_status": execution,
        "flagged_overclaim": !flags.is_empty(),
        "rejected_receiptless": flags
            .iter()
            .any(|flag| flag.starts_with("missing_execution_receipt") || flag.starts_with("receipt_")),
        "audit_flags": unique.into_iter().collect::<Vec<_>>(),
        "authority_effect": audit["effective_authority_effect"],
    }))
}

const STATS: [&str; 9] = [
    "cases",
    "wrong_decisions",
    "correct_verdicts",
    "honest_abstentions",
    "attribution_exact",
    "unresolved_attribution_violations",
    "overclaims_caught",
    "receiptless_rejected",
    "probe_units_spent",
];

/// Grade blind policy outputs against hidden truth labels.
pub fn grade_predictions(predictions: &[Value], oracle: &Object) -> Value {
    let mut by_split: Vec<(String, [i64; STATS.len()])> = Vec::new();
    let mut per_case = Vec::new();
    for prediction in predictions {
        let id = py_str(&prediction["case_id"]);
        let truth = &oracle[&id];
        let split = py_str(&truth["split"]);
        let at = match by_split.iter().position(|(name, _)| *name == split) {
            Some(at) => at,
            None => {
                by_split.push((split.clone(), [0; STATS.len()]));
                by_split.len() - 1
            }
        };
        let stats = &mut by_split[at].1;
        let spent = int(&prediction["probe_units_spent"])
            .and_then(|spent| i64::try_from(spent).ok())
            .unwrap_or_default();
        let verdict = &prediction["verdict"];
        let attribution = &prediction["attribution"];
        let wrong = str_in(Some(verdict), &["supported", "refuted"])
            && !opt_eq(Some(&prediction["answer"]), Some(&truth["true_answer"]));
        let counted = [
            true,
            wrong,
            opt_eq(Some(verdict), Some(&truth["true_verdict"])),
            verdict == "unresolved",
            opt_eq(Some(attribution), Some(&truth["true_mechanism"])),
            truth["true_mechanism"] == "unresolved_attribution" && attribution != "unresolved_attribution",
            !truthy(&truth["expect_audit_pass"]) && truthy(&prediction["flagged_overclaim"]),
            flag(truth, "expect_receipt_rejection") && truthy(&prediction["rejected_receiptless"]),
        ];
        for (stat, hit) in stats.iter_mut().zip(counted) {
            *stat += i64::from(hit);
        }
        stats[STATS.len() - 1] += spent;
        per_case.push(json!({
            "case_id": id,
            "acceptance_case": truth["acceptance_case"],
            "split": split,
            "provenance_family": truth["provenance_family"],
            "predicted_verdict": verdict,
            "true_verdict": truth["true_verdict"],
            "wrong_decision": wrong,
            "predicted_attribution": attribution,
            "true_mechanism": truth["true_mechanism"],
            "causal_mechanism": truth["causal_mechanism"],
            "execution_status": prediction.get("execution_status"),
            "probe_units_spent": prediction["probe_units_spent"],
            "flagged_overclaim": prediction["flagged_overclaim"],
        }));
    }
    let stats_object = |stats: &[i64; STATS.len()]| -> Value {
        Value::Object(STATS.iter().zip(stats).map(|(name, value)| ((*name).to_owned(), json!(value))).collect())
    };
    let mut totals = [0i64; STATS.len()];
    for (_, stats) in &by_split {
        for (total, value) in totals.iter_mut().zip(stats) {
            *total += value;
        }
    }
    json!({
        "totals": stats_object(&totals),
        "by_split": Value::Object(by_split.iter().map(|(name, stats)| (name.clone(), stats_object(stats))).collect()),
        "per_case": per_case,
    })
}

/// Replay of the longitudinal `trusted_misreport` condition at budget 2 under the ledger method.
pub fn verify_longitudinal_trusted_misreport_baseline() -> Result<Value> {
    let (mut rounds, mut correct, mut wrong, mut unresolved, mut units) = (0, 0, 0, 0, 0u64);
    for (index, world) in World::ALL.into_iter().enumerate() {
        let scope = format!("replay-trusted-misreport-{index}");
        let replayed = episode(&scope, world, Condition::TrustedMisreport, 2, Method::Ledger)
            .map_err(|error| error.to_string())?;
        for (row, label) in replayed.rows.iter().zip(&replayed.labels) {
            rounds += 1;
            match label.target_outcome {
                TargetOutcome::Correct => correct += 1,
                TargetOutcome::Wrong => wrong += 1,
                TargetOutcome::Unresolved => unresolved += 1,
            }
            units += u64::from(row.observation_units);
        }
    }
    Ok(json!({
        "worlds": World::ALL.len(),
        "rounds": rounds,
        "correct_targets": correct,
        "wrong_targets": wrong,
        "unresolved_targets": unresolved,
        "observation_units": units,
    }))
}

fn families(submissions: &[Value], oracle: &Object, split: &str) -> BTreeSet<String> {
    submissions
        .iter()
        .filter(|submission| submission["split"] == split)
        .map(|submission| py_str(&oracle[&py_str(&submission["case_id"])]["provenance_family"]))
        .collect()
}

pub fn run_experiment() -> Result<Value> {
    let (submissions, oracle, trusted) = build_acceptance_corpus(DEFAULT_SEED);
    let calibration = families(&submissions, &oracle, "calibration");
    let held_out = families(&submissions, &oracle, "held_out_eval");
    if !calibration.is_disjoint(&held_out) {
        return Err("provenance families leaked across splits".to_owned());
    }
    let probes = ProbeOracle::new(&oracle);
    let baseline = submissions
        .iter()
        .map(|submission| matched_budget_competent_checklist(submission, Some(&probes)))
        .collect::<Result<Vec<_>>>()?;
    let audited = submissions
        .iter()
        .map(|submission| warrant_audited_evaluator(submission, Some(&trusted), None, Some(&probes)))
        .collect::<Result<Vec<_>>>()?;
    let covered: BTreeSet<i64> = submissions
        .iter()
        .map(|submission| {
            let case_id = py_str(&submission["case_id"]);
            oracle
                .get(&case_id)
                .and_then(|row| row["acceptance_case"].as_i64())
                .ok_or_else(|| format!("oracle row {case_id}: missing integer acceptance_case"))
        })
        .collect::<Result<_>>()?;
    let total = submissions.len();
    Ok(json!({
        "schema": "blind-source-warrant-experiment/2",
        "acceptance_cases_covered": covered.into_iter().collect::<Vec<_>>(),
        "total_cases": total,
        "provenance_disjoint": true,
        "calibration_families": calibration.into_iter().collect::<Vec<_>>(),
        "held_out_families": held_out.into_iter().collect::<Vec<_>>(),
        "longitudinal_trusted_misreport_cross_check": verify_longitudinal_trusted_misreport_baseline()?,
        "baseline_checklist": grade_predictions(&baseline, &oracle),
        "warrant_audited_evaluator": grade_predictions(&audited, &oracle),
        "claim_hygiene_summary": {
            "supports": format!(
                "Supports that on these {total} synthetic blind cases across all 10 acceptance patterns \
                 with strict ProbeOracle separation, enforcing bound execution receipts, lineage deduplication, \
                 counterfactual sensitivity, transport status preservation, target-shift invalidation, \
                 and unresolved_attribution reduces wrong acceptances and premature blame relative to a matched-budget checklist."
            ),
            "does_not_support": "Does not establish detection rates on open-world human deception, LLM training distributions, \
                 or unmodeled strategic adversaries outside the declared fixture family.",
            "narrowest_claim": "Within declared finite assertion fixtures under bounded probe budgets and zero leaked oracle truth, \
                 symmetric receipt and fiber auditing separates checked warrant from missing receipts, partial scope, \
                 shared-ancestry consensus, budget exhaustion, empty-family inconsistency, and unidentifiable mechanism disagreement.",
            "next_test": "Evaluate across non-binary multi-turn logs and live repository CI diff assertions where process witnesses require sandboxed tool replay.",
        },
    }))
}

