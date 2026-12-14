use super::report::{Budget, InvestigationReport};

use crate::authority::{Diagnostic, ExactVerdict, Ledger};
use crate::provider::{AskContext, Provider};
use crate::question::{self, Policy, QuestionSpec};

// ---------------------------------------------------------------------------
// Triage problem
// ---------------------------------------------------------------------------

fn triage_script() -> Vec<(String, String)> {
    vec![
        ("test.serialize".into(), "no".into()),
        ("test.duplog".into(), "yes".into()),
        ("test.binning".into(), "bin2".into()),
        ("test.soft-evidence".into(), "a".into()),
    ]
}

/// Run the triage investigation under a given policy.
pub fn run_triage(policy: Policy, budget: Budget, seed: u64) -> InvestigationReport {
    let mut ledger = Ledger::new();
    let mut narrative: Vec<String> = Vec::new();
    let mut verdicts: Vec<ExactVerdict> = Vec::new();
    let mut obligations: Vec<String> = Vec::new();
    let mut retained: Vec<String> = Vec::new();
    let mut provider = crate::provider::ReplayProvider::new(triage_script(), seed);
    let mut calls = 0usize;

    let mut belief = question::triage_hypotheses();
    let questions = question::triage_questions();
    narrative.push(format!(
        "Present: {} hypotheses with priors {:?}; {} candidate questions; policy = {}",
        belief.hyps.len(),
        belief.priors,
        questions.len(),
        policy.name()
    ));
    ledger.propose("present.triage", "three defect hypotheses with declared answer distributions");
    ledger.evaluate("present.triage", "hypothesis set and question bank materialized");

    // Policy comparison table (exact expectations over answer distributions)
    let mut table = String::new();
    for pol in [Policy::AnswerEntropy, Policy::InfoGain, Policy::ExactElimination] {
        let e = question::expected_calls_to_isolation(&questions, &belief, pol, 6);
        table.push_str(&format!("{} = {:.3} expected calls; ", pol.name(), e));
        ledger.diagnostic(
            &format!("policy.{}", pol.name()),
            &Diagnostic::new(e, "expected questions to exact isolation"),
        );
    }
    narrative.push(format!("Policy comparison (exact rollout): {}", table));

    // Investigation loop (a question is never re-asked)
    let mut asked: Vec<String> = Vec::new();
    let mut round = 0usize;
    while belief.live.len() > 1 && calls < budget.max_provider_calls && round < 8 {
        let remaining: Vec<&QuestionSpec> = questions
            .iter()
            .filter(|q| !asked.contains(&q.id))
            .collect();
        if remaining.is_empty() {
            ledger.refusal("ask", "question bank exhausted before isolation");
            obligations.push("question bank exhausted; new questions required (obligation to generate them)".into());
            break;
        }
        let idx = question::select(
            &remaining.iter().map(|q| (*q).clone()).collect::<Vec<_>>(),
            &belief,
            policy,
        );
        let q = remaining[idx].clone();
        asked.push(q.id.clone());
        let ctx = AskContext {
            question_id: q.id.clone(),
            round,
            commitments: vec![],
        };
        let answer = provider.ask(&ctx);
        calls += 1;
        let a_idx = q.answers.iter().position(|a| a == &answer);
        let a_idx = match a_idx {
            Some(i) => i,
            None => {
                ledger.refusal("ask", &format!("answer `{}` not in the declared answer set", answer));
                obligations.push(format!("unscripted answer `{}`; question retained", answer));
                break;
            }
        };
        // exact elimination only: zeros in the answer column
        let before = belief.live.clone();
        let mut eliminated = Vec::new();
        for &h in &before {
            if q.dist[h][a_idx] == 0.0 {
                belief.live.retain(|&x| x != h);
                eliminated.push(h);
                ledger.reject(
                    &format!("hypothesis.{}", belief.hyps[h]),
                    &format!(
                        "source-bound elimination: answer `{}` declared impossible under this hypothesis (probability exactly 0)",
                        answer
                    ),
                );
            } else if q.dist[h][a_idx] > 0.0 && q.dist[h][a_idx] < 1.0 {
                ledger.diagnostic(
                    &format!("hypothesis.{}", belief.hyps[h]),
                    &Diagnostic::new(
                        q.dist[h][a_idx],
                        "soft likelihood (diagnostic only; never eliminates)",
                    ),
                );
            }
        }
        narrative.push(format!(
            "Round {}: asked `{}` -> `{}`; eliminated {:?}; live: {:?}",
            round,
            q.id,
            answer,
            eliminated.iter().map(|&h| belief.hyps[h].clone()).collect::<Vec<_>>(),
            belief.live.iter().map(|&h| belief.hyps[h].clone()).collect::<Vec<_>>()
        ));
        round += 1;
    }

    if belief.live.len() == 1 {
        let h = belief.live[0];
        let v = ExactVerdict::DiscreteExhaustive {
            cases: 4, // three hypotheses exhaustively separated by declared zeros
        };
        ledger.accept(&v, &format!("isolated.{}", belief.hyps[h]));
        verdicts.push(v);
        narrative.push(format!(
            "Conclude: hypothesis `{}` isolated by exact elimination chain (confidence never consulted; correctness established by source-bound zeros only)",
            belief.hyps[h]
        ));
    } else {
        obligations.push(format!(
            "isolation incomplete: live hypotheses {:?} after {} calls",
            belief.live.iter().map(|&h| belief.hyps[h].clone()).collect::<Vec<_>>(),
            calls
        ));
        for &h in &belief.live {
            retained.push(format!("retained hypothesis `{}` (unresolved)", belief.hyps[h]));
        }
    }

    let receipts = ledger.to_jsonl();
    InvestigationReport {
        title: format!("Triage: defect diagnosis under {}", policy.name()),
        domain: "software engineering (competing explanations)",
        narrative,
        verdicts,
        obligations,
        retained_alternatives: retained,
        provider: provider.describe(),
        provider_calls: calls,
        receipts_digest: crate::rng::digest_str(&receipts),
        receipts,
    }
}

