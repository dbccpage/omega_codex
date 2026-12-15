//! Integration tests: the full engine pipeline, offline, deterministic.
//! Authority discipline: acceptance only through ExactVerdict.

use omega_epistemic::authority::{try_promote_diagnostic, Diagnostic};
use omega_epistemic::engine::{run_prompt_order, run_sign_cycle, run_triangle, run_triage, Budget};
use omega_epistemic::provider::ReplayProvider;
use omega_epistemic::question::Policy;

fn triangle_script() -> Vec<(String, String)> {
    vec![
        ("relax.which".into(), "relax-c23".into()),
        ("commit.x1".into(), "1".into()),
    ]
}

#[test]
fn triangle_engine_full_pipeline_offline() {
    let mut p = ReplayProvider::new(triangle_script(), 42);
    let rep = run_triangle(&mut p, Budget { max_provider_calls: 4 }, 42);
    // pipeline completeness: every phase present
    let text = rep.narrative.join("\n");
    for phase in ["Present:", "Densify:", "Obstruct:", "Renorm:", "Next-question:", "Ask:", "Update:"] {
        assert!(text.contains(phase), "missing phase {}", phase);
    }
    // exact verdicts only
    assert!(rep.verdicts.len() >= 5);
    assert!(rep.verdicts.iter().any(|v| matches!(v, omega_epistemic::authority::ExactVerdict::SatUnsat { .. })));
    assert!(rep.verdicts.iter().any(|v| matches!(v, omega_epistemic::authority::ExactVerdict::F2Inconsistent { .. })));
    assert!(rep.verdicts.iter().any(|v| matches!(v, omega_epistemic::authority::ExactVerdict::NoGlobalSection { .. })));
    assert!(rep.verdicts.iter().any(|v| matches!(v, omega_epistemic::authority::ExactVerdict::ExactZero { .. })));
    // retained alternatives preserved
    assert!(rep.retained_alternatives.len() >= 2);
    // budget respected
    assert_eq!(rep.provider_calls, 2);
    // no dangling proposals (ledger invariant)
    assert!(!rep.obligations.iter().any(|o| o.contains("unaccounted")));
}

#[test]
fn triangle_engine_is_deterministic() {
    let mut a = ReplayProvider::new(triangle_script(), 7);
    let mut b = ReplayProvider::new(triangle_script(), 7);
    let ra = run_triangle(&mut a, Budget { max_provider_calls: 4 }, 7);
    let rb = run_triangle(&mut b, Budget { max_provider_calls: 4 }, 7);
    assert_eq!(ra.receipts_digest, rb.receipts_digest);
    assert_eq!(ra.verdicts, rb.verdicts);
}

#[test]
fn zero_budget_produces_obligations_not_fabricated_answers() {
    let mut p = ReplayProvider::new(triangle_script(), 42);
    let rep = run_triangle(&mut p, Budget { max_provider_calls: 0 }, 42);
    assert_eq!(rep.provider_calls, 0);
    // the obstruction verdicts still stand; the resolution is an obligation
    assert!(rep.obligations.iter().any(|o| o.contains("budget exhausted")));
    assert!(!rep.narrative.iter().any(|l| l.contains("unique verified assignment")));
}

#[test]
fn triage_policy_comparison_reproduces_expected_ordering() {
    let naive = run_triage(Policy::AnswerEntropy, Budget { max_provider_calls: 8 }, 1);
    let directed = run_triage(Policy::ExactElimination, Budget { max_provider_calls: 8 }, 1);
    assert!(naive.provider_calls > directed.provider_calls);
    assert_eq!(directed.provider_calls, 2);
    // both end on the same isolated hypothesis under the same scripted answers
    assert!(naive.narrative.iter().any(|l| l.contains("worker-race` isolated")));
    assert!(directed.narrative.iter().any(|l| l.contains("worker-race` isolated")));
}

#[test]
fn prompt_order_report_records_negative_result_and_discipline() {
    let rep = run_prompt_order();
    let text = rep.narrative.join("\n");
    assert!(text.contains("Negative result"));
    assert!(text.contains("does NOT establish contextuality"));
    assert!(text.contains("Delta_AB"));
}

#[test]
fn sign_cycle_records_erasure_and_exact_orbit_count() {
    let rep = run_sign_cycle();
    assert_eq!(rep.provider_calls, 0);
    assert!(rep.verdicts.iter().any(|v| matches!(
        v,
        omega_epistemic::authority::ExactVerdict::CycleSignInvariant { parity: 1, gauges: 8 }
    )));
    assert!(rep.verdicts.iter().any(|v| matches!(
        v,
        omega_epistemic::authority::ExactVerdict::CycleSignErased { fine_parity: 1 }
    )));
    assert!(rep.verdicts.iter().any(|v| matches!(
        v,
        omega_epistemic::authority::ExactVerdict::SignSectorOrbits { orbits: 2, group_order: 8 }
    )));
    let text = rep.narrative.join("\n");
    assert!(text.contains("cycle has no coarse image"));
    assert!(text.contains("Identity blocks"));
    assert!(rep.obligations.iter().any(|o| o.contains("does not settle the fermion sign problem")));
    assert!(rep.receipts.contains("refusal"));
    assert!(!rep.obligations.iter().any(|o| o.contains("unaccounted")));
    let again = run_sign_cycle();
    assert_eq!(rep.receipts_digest, again.receipts_digest);
    assert_eq!(rep.verdicts, again.verdicts);
}

#[test]
fn diagnostics_are_never_promoted_to_verdicts() {
    let d = Diagnostic::new(0.9999, "very confident");
    assert!(try_promote_diagnostic(&d).is_err());
}

#[test]
fn search_benchmark_reproduces() {
    let ((sb1, sr1, _), (rb1, rr1, _)) = omega_epistemic::search::benchmark_families(5, 50, 64, 8);
    let ((sb2, sr2, _), (rb2, rr2, _)) = omega_epistemic::search::benchmark_families(5, 50, 64, 8);
    assert_eq!((sb1, sr1, rb1, rr1), (sb2, sr2, rb2, rr2));
    // retention dominates beam on the stressed family by design
    assert!(sr1 >= sb1);
}
