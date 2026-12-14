//! Providers: the boundary between the engine and any answer source.
//!
//! The offline *replay provider* answers from a compiled, seeded script so
//! the complete engine runs and is regression-tested without any model
//! calls. A live provider adapter would implement the same trait; it is an
//! explicit obligation, not a silent default. Receipts record every call.

use crate::rng::Rng;

#[derive(Clone, Debug)]
pub struct AskContext {
    pub question_id: String,
    pub round: usize,
    /// Committed facts so far (source-bound history).
    pub commitments: Vec<String>,
}

/// The provider boundary. Implementations must be deterministic given the
/// context and their recorded seed.
pub trait Provider {
    fn ask(&mut self, ctx: &AskContext) -> String;
    fn describe(&self) -> &'static str;
}

/// Offline replay: a fixed script keyed by question id, with optional seeded
/// jitter notes (never changing discrete answers).
pub struct ReplayProvider {
    script: Vec<(String, String)>,
    rng: Rng,
    calls: usize,
}

impl ReplayProvider {
    pub fn new(script: Vec<(String, String)>, seed: u64) -> Self {
        ReplayProvider {
            script,
            rng: Rng::new(seed),
            calls: 0,
        }
    }

    pub fn calls(&self) -> usize {
        self.calls
    }
}

impl Provider for ReplayProvider {
    fn ask(&mut self, ctx: &AskContext) -> String {
        self.calls += 1;
        // deterministic: first matching script entry
        for (qid, answer) in &self.script {
            if qid == &ctx.question_id {
                let jitter = self.rng.next_f64();
                let _ = jitter; // recorded for receipt reproducibility only
                return answer.clone();
            }
        }
        format!("refused:no-script:{}", ctx.question_id)
    }

    fn describe(&self) -> &'static str {
        "offline replay provider (scripted, seeded, no model calls)"
    }
}

/// Order-sensitive replay provider for the prompt-order experiments:
/// answers keyed by the ordered pair (first question, current question).
pub struct OrderSensitiveProvider {
    pairs: Vec<((String, String), String)>,
    default: String,
}

impl OrderSensitiveProvider {
    pub fn new(pairs: Vec<((String, String), String)>, default: String) -> Self {
        OrderSensitiveProvider { pairs, default }
    }
}

impl Provider for OrderSensitiveProvider {
    fn ask(&mut self, ctx: &AskContext) -> String {
        let prev = ctx.commitments.last().cloned().unwrap_or_default();
        for ((first, qid), answer) in &self.pairs {
            if qid == &ctx.question_id && first == &prev {
                return answer.clone();
            }
        }
        self.default.clone()
    }

    fn describe(&self) -> &'static str {
        "order-sensitive replay provider (answer depends on question order)"
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn replay_provider_is_deterministic_and_counts_calls() {
        let mut p = ReplayProvider::new(
            vec![("q1".into(), "yes".into()), ("q2".into(), "no".into())],
            7,
        );
        let ctx = |qid: &str| AskContext {
            question_id: qid.into(),
            round: 0,
            commitments: vec![],
        };
        assert_eq!(p.ask(&ctx("q1")), "yes");
        assert_eq!(p.ask(&ctx("q1")), "yes");
        assert_eq!(p.ask(&ctx("q9")), "refused:no-script:q9");
        assert_eq!(p.calls(), 3);
    }

    #[test]
    fn order_sensitive_provider_distinguishes_orders() {
        let mut p = OrderSensitiveProvider::new(
            vec![
                (("askA".into(), "askB".into()), "narrow".into()),
                (("askB".into(), "askA".into()), "broad".into()),
            ],
            "default".into(),
        );
        let ctx_b_after_a = AskContext {
            question_id: "askB".into(),
            round: 1,
            commitments: vec!["askA".into()],
        };
        let ctx_a_after_b = AskContext {
            question_id: "askA".into(),
            round: 1,
            commitments: vec!["askB".into()],
        };
        assert_eq!(p.ask(&ctx_b_after_a), "narrow");
        assert_eq!(p.ask(&ctx_a_after_b), "broad");
    }
}
