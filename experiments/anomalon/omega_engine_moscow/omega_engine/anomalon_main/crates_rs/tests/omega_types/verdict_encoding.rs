//! VRD-01 acceptance: no exporter rounds to green.

use omega_types::verdict_encoding::{
    check_verdict_carrier, encode_lggr, encode_row, pass_only_summary, RowOrigin, SpanStatus, Verdict,
    VerdictRow, LABELS, NOT_VERDICT_CARRIERS, REFUTED, REFUTED_PANEL_ILLUSION, VERDICT_PREDICATE,
};

const HASH: &str = "sha256:0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef";

fn row(name: &str, verdict: Verdict) -> VerdictRow {
    VerdictRow {
        name: name.into(),
        verdict,
        origin: RowOrigin::Checker,
        checker_id: Some(format!("checker/{name}")),
        evidence_hash: Some(HASH.into()),
    }
}

#[test]
fn local_greens_with_a_refuting_global_export_no_pass_root() {
    let locals = [row("a", Verdict::Pass), row("b", Verdict::Pass), row("c", Verdict::Pass)];
    let export = encode_lggr(&locals, &row("g", Verdict::Refuted)).expect("export");
    assert_eq!(export.root_verdict, Verdict::RefutedPanelIllusion);
    assert_eq!(export.root_label, REFUTED_PANEL_ILLUSION);
    assert_eq!(export.root_span_status, SpanStatus::Error);
    let otlp = export.otlp_events();
    assert_eq!(otlp["trace_attributes"]["omega.verdict"], REFUTED_PANEL_ILLUSION);
    assert_eq!(otlp["events"].as_array().unwrap().len(), 3);
    assert_eq!(otlp["global"]["name"], "omega.global.g");
    let intoto = export.in_toto_predicate();
    assert_eq!(intoto["predicate"]["omega.verdict"], REFUTED_PANEL_ILLUSION);
    assert_eq!(intoto["predicateType"], VERDICT_PREDICATE);

    // One local not green: plain REFUTED, still never PASS.
    let mixed = [row("a", Verdict::Pass), row("b", Verdict::Skip)];
    let export = encode_lggr(&mixed, &row("g", Verdict::Refuted)).expect("export");
    assert_eq!(export.root_label, REFUTED);
}

#[test]
fn a_green_global_over_a_skipped_local_is_not_pass() {
    let locals = [row("a", Verdict::Pass), row("b", Verdict::Skip)];
    let export = encode_lggr(&locals, &row("g", Verdict::Pass)).expect("export");
    assert_eq!(export.root_verdict, Verdict::Skip);
    let all = [row("a", Verdict::Pass)];
    assert_eq!(encode_lggr(&all, &row("g", Verdict::Pass)).unwrap().root_verdict, Verdict::Pass);
}

#[test]
fn a_summary_with_one_skip_input_is_refused() {
    assert_eq!(pass_only_summary(&[Verdict::Pass, Verdict::Pass]).unwrap(), "PASS");
    for v in [Verdict::Skip, Verdict::Missing, Verdict::StaleAfterRebase, Verdict::NotRerunAfterReconciliation] {
        assert_eq!(pass_only_summary(&[Verdict::Pass, v]).unwrap_err().code, "SUMMARY_NOT_ALL_PASS");
    }
    assert_eq!(pass_only_summary(&[]).unwrap_err().code, "SUMMARY_NO_INPUTS");
}

#[test]
fn a_pass_with_no_checker_event_is_refused() {
    let mut r = row("a", Verdict::Pass);
    r.checker_id = None;
    assert_eq!(encode_row(&r).unwrap_err().code, "VERDICT_WITHOUT_CHECKER_EVENT");
    let mut r = row("a", Verdict::Pass);
    r.evidence_hash = Some("sha256:short".into());
    assert_eq!(encode_row(&r).unwrap_err().code, "VERDICT_WITHOUT_CHECKER_EVENT");
    // A SKIP needs no checker event: it claims nothing.
    let mut r = row("a", Verdict::Skip);
    r.checker_id = None;
    r.evidence_hash = None;
    assert_eq!(encode_row(&r).unwrap().label, "SKIP");
}

#[test]
fn scripted_and_simulated_rows_are_not_exported() {
    let mut r = row("a", Verdict::Pass);
    r.origin = RowOrigin::Simulated;
    assert_eq!(encode_row(&r).unwrap_err().code, "VERDICT_SIMULATED_NOT_EXPORTED");
    r.origin = RowOrigin::Scripted;
    assert_eq!(encode_row(&r).unwrap_err().code, "VERDICT_SCRIPTED_NOT_EXPORTED");
    let locals = [r];
    assert!(encode_lggr(&locals, &row("g", Verdict::Pass)).is_err());
}

#[test]
fn no_exported_span_has_status_ok_and_labels_are_strings() {
    for (verdict, label) in LABELS {
        let mut r = row("x", verdict);
        if verdict == Verdict::RefutedPanelIllusion {
            r.verdict = Verdict::Refuted;
        }
        let encoded = encode_row(&r).expect("encode");
        let status = serde_json::to_value(encoded.span_status).unwrap();
        assert_ne!(status, "OK");
        assert!(matches!(encoded.span_status, SpanStatus::Unset | SpanStatus::Error));
        assert_eq!(verdict.label(), label);
        for (_, v) in encoded.otel_attributes().as_object().unwrap() {
            assert!(v.is_string(), "{label}: attributes are strings, never numbers");
        }
    }
    let labels: std::collections::BTreeSet<_> = LABELS.iter().map(|(_, l)| *l).collect();
    assert_eq!(labels.len(), LABELS.len());
}

#[test]
fn slsa_vsa_and_test_result_are_not_verdict_carriers() {
    for p in NOT_VERDICT_CARRIERS {
        assert_eq!(check_verdict_carrier(p).unwrap_err().code, "NOT_A_VERDICT_CARRIER");
    }
    assert!(check_verdict_carrier(VERDICT_PREDICATE).is_ok());
}

#[test]
fn the_panel_label_is_derived_not_supplied() {
    let locals = [row("a", Verdict::Pass)];
    let err = encode_lggr(&locals, &row("g", Verdict::RefutedPanelIllusion)).unwrap_err();
    assert_eq!(err.code, "LGGR_GLOBAL_LABEL");
}
