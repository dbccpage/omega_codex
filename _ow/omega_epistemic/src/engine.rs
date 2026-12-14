//! The end-to-end investigation engine.
//!
//! Pipeline (problem -> local presentations -> alternative reasoning
//! structures -> obstruction analysis -> renormalization / refinement ->
//! next discriminating question -> evidence -> updated representation ->
//! verified result or unresolved obligations):
//!
//! * Triangle problem (logic): three locally consistent XOR arguments with
//!   no joint model. The engine discovers the obstruction exactly (SAT core
//!   + F2 certificate + sheaf witness), attempts to coarse-grain (refused:
//!   all distinctions relevant under the protected queries), selects the
//!   next question by expected live branches (the only move that turns a
//!   global dead-end into two live repair branches), asks the replay
//!   provider, and lands on a verified assignment while retaining the
//!   alternative branch.
//!
//! * Triage problem (software engineering): three defect hypotheses; the
//!   engine eliminates exactly on source-bound impossibilities, and the
//!   policy comparison (naive answer-entropy vs info-gain vs
//!   obstruction-directed) is computed exactly.
//!
//! * Sign cycle (signed graphs): vertex gauge leaves cycle parity unchanged;
//!   a block-spin step can erase that parity; the orbit count is accepted
//!   only inside a finite fence when enumeration and Burnside agree.
//!
//! Every candidate is recorded in the ledger: proposed, evaluated, rejected,
//! pruned, accepted. Acceptance cites `ExactVerdict` only.

mod prompt_order;
mod report;
mod sign_cycle;
mod triangle;
mod triage;

pub use prompt_order::run_prompt_order;
pub use report::{Budget, InvestigationReport};
pub use sign_cycle::run_sign_cycle;
pub use triangle::run_triangle;
pub use triage::run_triage;

#[cfg(test)]
mod tests {
    use super::*;
    use crate::question::Policy;

    fn script() -> Vec<(String, String)> {
        vec![
            ("relax.which".into(), "relax-c23".into()),
            ("commit.x1".into(), "1".into()),
        ]
    }

    #[test]
    fn triangle_engine_resolves_with_exact_verdicts() {
        let mut p = crate::provider::ReplayProvider::new(script(), 42);
        let rep = run_triangle(&mut p, Budget { max_provider_calls: 4 }, 42);
        assert_eq!(rep.provider_calls, 2);
        assert!(rep.verdicts.len() >= 5, "expected >= 5 verdicts, got {}", rep.verdicts.len());
        assert!(rep.narrative.iter().any(|l| l.contains("Obstruct")));
        assert!(rep.retained_alternatives.len() >= 2);
        // determinism
        let mut p2 = crate::provider::ReplayProvider::new(script(), 42);
        let rep2 = run_triangle(&mut p2, Budget { max_provider_calls: 4 }, 42);
        assert_eq!(rep.receipts_digest, rep2.receipts_digest);
    }

    #[test]
    fn triangle_engine_respects_zero_budget() {
        let mut p = crate::provider::ReplayProvider::new(script(), 42);
        let rep = run_triangle(&mut p, Budget { max_provider_calls: 0 }, 42);
        assert_eq!(rep.provider_calls, 0);
        assert!(rep.obligations.iter().any(|o| o.contains("budget exhausted")));
    }

    #[test]
    fn triage_engine_isolates_under_directed_policy() {
        let rep = run_triage(Policy::ExactElimination, Budget { max_provider_calls: 6 }, 1);
        assert!(rep.narrative.iter().any(|l| l.contains("isolated")));
        assert!(rep.provider_calls <= 2);
    }

    #[test]
    fn triage_naive_policy_needs_more_calls() {
        let rep_naive = run_triage(Policy::AnswerEntropy, Budget { max_provider_calls: 8 }, 1);
        let rep_directed = run_triage(Policy::ExactElimination, Budget { max_provider_calls: 8 }, 1);
        assert!(rep_naive.provider_calls > rep_directed.provider_calls);
    }

    #[test]
    fn triangle_engine_refuses_an_undeclared_relax_answer() {
        let mut p = crate::provider::ReplayProvider::new(
            vec![("relax.which".into(), "drop-everything".into())],
            42,
        );
        let rep = run_triangle(&mut p, Budget { max_provider_calls: 4 }, 42);
        assert!(
            rep.obligations.iter().any(|line| {
                line.contains("unscripted answer `drop-everything`")
            }),
            "{:?}",
            rep.obligations
        );
        assert!(
            !rep.receipts.contains("update.after-relax"),
            "an undeclared answer must not accept a relaxation"
        );
        assert_eq!(rep.provider_calls, 1);
    }
}
