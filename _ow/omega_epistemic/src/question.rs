//! The next-question problem: acquisition policies compared under exact
//! elimination semantics.
//!
//! Discipline (recovered and sharpened):
//! * The engine eliminates a hypothesis ONLY on declared impossibility
//!   (answer probability exactly 0 under that hypothesis — source-bound
//!   evidence). Soft likelihood updates are diagnostics; they never close a
//!   hypothesis.
//! * "Entropy reduction is not epistemic improvement": an irrelevant
//!   question can have maximal *answer* entropy while having zero
//!   information gain about the hypotheses, and a confident (collapsed)
//!   posterior can still be wrong when the constraint system is unsat.
//!   Correctness is decided by the exact solvers, never by confidence,
//!   purity or low entropy.
//!
//! Policies:
//! * `AnswerEntropy` — maximize the entropy of the answer itself (the naive
//!   "ask whatever sounds most informative" heuristic).
//! * `InfoGain` — maximize expected posterior entropy reduction (classical
//!   Bayesian information gain).
//! * `ExactElimination` — maximize the expected number of exact
//!   eliminations (obstruction-directed: which question kills live
//!   hypotheses with certainty).

use crate::rng::Rng;

#[derive(Clone, Debug)]
pub struct QuestionSpec {
    pub id: String,
    pub answers: Vec<String>,
    /// dist[h][a] = P(answer a | hypothesis h). Exactly 0.0 means "impossible
    /// under h" (source-bound); such zeros are the only elimination route.
    pub dist: Vec<Vec<f64>>,
}

#[derive(Clone, Debug)]
pub struct Belief {
    pub hyps: Vec<String>,
    pub priors: Vec<f64>,
    /// Live hypothesis indices (not yet eliminated exactly).
    pub live: Vec<usize>,
}

#[derive(Clone, Debug)]
pub struct QuestionMetrics {
    pub qid: String,
    pub expected_answer_entropy_bits: f64,
    pub expected_info_gain_bits: f64,
    pub expected_exact_eliminations: f64,
    pub expected_live_hypotheses: f64,
}

fn entropy_bits(p: &[f64]) -> f64 {
    p.iter()
        .filter(|&&v| v > 0.0)
        .map(|&v| -v * v.log2())
        .sum::<f64>()
        .max(0.0)
}

impl Belief {
    fn renormalized_priors(&self) -> Vec<f64> {
        let total: f64 = self.live.iter().map(|&h| self.priors[h]).sum();
        self.live.iter().map(|&h| self.priors[h] / total).collect()
    }

    fn prior_entropy(&self) -> f64 {
        entropy_bits(&self.renormalized_priors())
    }

    /// P(a) over live hypotheses, and the exact-elimination count for a.
    fn answer_dist(&self, q: &QuestionSpec) -> Vec<f64> {
        let pr = self.renormalized_priors();
        let mut p = vec![0.0f64; q.answers.len()];
        for (i, &h) in self.live.iter().enumerate() {
            for a in 0..q.answers.len() {
                p[a] += pr[i] * q.dist[h][a];
            }
        }
        p
    }

    fn posterior_live(&self, q: &QuestionSpec, a: usize) -> Vec<usize> {
        self.live
            .iter()
            .copied()
            .filter(|&h| q.dist[h][a] > 0.0)
            .collect()
    }
}

/// Evaluate a question against the current belief (all diagnostics except
/// the exact-elimination count, which is an exact expectation over the
/// declared answer distributions).
pub fn evaluate(q: &QuestionSpec, belief: &Belief) -> QuestionMetrics {
    let p = belief.answer_dist(q);
    let pr = belief.renormalized_priors();
    let h0 = belief.prior_entropy();
    let mut ig = h0;
    let mut elim = 0.0;
    let mut live = 0.0;
    for (a, &pa) in p.iter().enumerate() {
        if pa <= 0.0 {
            continue;
        }
        let post: Vec<f64> = {
            let mut w = Vec::new();
            for (i, &h) in belief.live.iter().enumerate() {
                w.push(if q.dist[h][a] > 0.0 { pr[i] * q.dist[h][a] } else { 0.0 });
            }
            let total: f64 = w.iter().sum();
            if total > 0.0 {
                w.iter().map(|v| v / total).collect()
            } else {
                w
            }
        };
        ig -= pa * entropy_bits(&post);
        let eliminated: f64 = belief
            .live
            .iter()
            .map(|&h| if q.dist[h][a] == 0.0 { 1.0 } else { 0.0 })
            .sum();
        elim += pa * eliminated;
        live += pa * belief.posterior_live(q, a).len() as f64;
    }
    QuestionMetrics {
        qid: q.id.clone(),
        expected_answer_entropy_bits: entropy_bits(&p),
        expected_info_gain_bits: ig.max(0.0),
        expected_exact_eliminations: elim,
        expected_live_hypotheses: live,
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Policy {
    AnswerEntropy,
    InfoGain,
    ExactElimination,
}

impl Policy {
    pub fn name(&self) -> &'static str {
        match self {
            Policy::AnswerEntropy => "answer-entropy (naive)",
            Policy::InfoGain => "posterior-info-gain",
            Policy::ExactElimination => "exact-elimination (obstruction-directed)",
        }
    }
}

/// Select the next question under a policy. Deterministic tie-breaking by
/// question id (recorded in receipts).
pub fn select(questions: &[QuestionSpec], belief: &Belief, policy: Policy) -> usize {
    let mut best = 0usize;
    let mut best_score = f64::NEG_INFINITY;
    for (i, q) in questions.iter().enumerate() {
        let m = evaluate(q, belief);
        let score = match policy {
            Policy::AnswerEntropy => m.expected_answer_entropy_bits,
            Policy::InfoGain => m.expected_info_gain_bits,
            Policy::ExactElimination => m.expected_exact_eliminations,
        };
        if score > best_score + 1e-12 {
            best_score = score;
            best = i;
        }
    }
    best
}

/// Expected number of questions to reach exact isolation (|live| == 1)
/// under greedy rollout of a policy. Exact in the elimination structure;
/// soft comparisons use f64 with designed margins.
pub fn expected_calls_to_isolation(
    questions: &[QuestionSpec],
    belief: &Belief,
    policy: Policy,
    depth: usize,
) -> f64 {
    if belief.live.len() <= 1 {
        return 0.0;
    }
    if depth == 0 || questions.is_empty() {
        return f64::INFINITY;
    }
    let idx = select(questions, belief, policy);
    let q = &questions[idx];
    let p = belief.answer_dist(q);
    let mut expected = 1.0;
    let mut any_branch = false;
    for (a, &pa) in p.iter().enumerate() {
        if pa <= 0.0 {
            continue;
        }
        any_branch = true;
        // exact update: only zeros eliminate; priors renormalize over the
        // survivors (Bayesian soft part is diagnostic-only)
        let mut next = belief.clone();
        next.live = belief.posterior_live(q, a);
        let total: f64 = next.live.iter().map(|&h| next.priors[h]).sum();
        if total > 0.0 {
            for &h in &next.live {
                next.priors[h] /= total;
            }
        }
        for h in 0..next.priors.len() {
            if !next.live.contains(&h) {
                next.priors[h] = 0.0;
            }
        }
        expected += pa * expected_calls_to_isolation(questions, &next, policy, depth - 1);
    }
    if !any_branch {
        return f64::INFINITY;
    }
    expected
}

// ---------------------------------------------------------------------------
// Triage fixture: the defect-diagnosis problem
// ---------------------------------------------------------------------------

/// Three competing defect explanations with dyadic priors (1/4, 1/4, 1/2).
pub fn triage_hypotheses() -> Belief {
    Belief {
        hyps: vec![
            "stale-cache".into(),
            "worker-race".into(),
            "retry-policy".into(),
        ],
        priors: vec![0.25, 0.25, 0.5],
        live: vec![0, 1, 2],
    }
}

/// Five candidate questions. Answer distributions per hypothesis; exact 0.0
/// entries are source-bound impossibilities (the only elimination route).
pub fn triage_questions() -> Vec<QuestionSpec> {
    let _ = Rng::new(0); // (no stochastic component: all distributions declared)
    vec![
        QuestionSpec {
            id: "test.binning".into(),
            answers: vec!["bin0".into(), "bin1".into(), "bin2".into(), "bin3".into()],
            dist: vec![
                vec![0.25, 0.25, 0.25, 0.25],
                vec![0.25, 0.25, 0.25, 0.25],
                vec![0.25, 0.25, 0.25, 0.25],
            ],
        },
        QuestionSpec {
            id: "test.soft-evidence".into(),
            answers: vec!["a".into(), "b".into(), "c".into()],
            dist: vec![
                vec![0.5, 0.25, 0.25],
                vec![0.25, 0.5, 0.25],
                vec![0.25, 0.25, 0.5],
            ],
        },
        QuestionSpec {
            id: "test.serialize".into(),
            answers: vec!["yes".into(), "no".into()],
            dist: vec![
                vec![0.0, 1.0],
                vec![0.0, 1.0],
                vec![1.0, 0.0],
            ],
        },
        QuestionSpec {
            id: "test.duplog".into(),
            answers: vec!["yes".into(), "no".into()],
            dist: vec![
                vec![0.0, 1.0],
                vec![1.0, 0.0],
                vec![1.0, 0.0],
            ],
        },
    ]
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn naive_answer_entropy_prefers_useless_binning_question() {
        let qs = triage_questions();
        let b = triage_hypotheses();
        let idx = select(&qs, &b, Policy::AnswerEntropy);
        assert_eq!(qs[idx].id, "test.binning");
        let m = evaluate(&qs[0], &b);
        // 2 bits of answer entropy, zero information gain, zero eliminations
        assert!((m.expected_answer_entropy_bits - 2.0).abs() < 1e-9);
        assert!(m.expected_info_gain_bits.abs() < 1e-9);
        assert!(m.expected_exact_eliminations.abs() < 1e-9);
    }

    #[test]
    fn exact_elimination_prefers_the_decisive_test() {
        let qs = triage_questions();
        let b = triage_hypotheses();
        let idx = select(&qs, &b, Policy::ExactElimination);
        assert_eq!(qs[idx].id, "test.serialize");
        let m = evaluate(&qs[2], &b);
        // P(yes) = 1/2 (eliminates 2), P(no) = 1/2 (eliminates 1)
        assert!((m.expected_exact_eliminations - 1.5).abs() < 1e-9);
    }

    #[test]
    fn information_gain_and_exact_elimination_align_here() {
        // Recovered insight: with dyadic-representable likelihoods the
        // posterior-info-gain policy also prefers the elimination test
        // (zeros concentrate the posterior). Divergence would require soft
        // non-dyadic likelihoods, which we exclude from exact machinery.
        let qs = triage_questions();
        let b = triage_hypotheses();
        let idx = select(&qs, &b, Policy::InfoGain);
        assert_eq!(qs[idx].id, "test.serialize");
    }

    #[test]
    fn expected_calls_favor_obstruction_directed_policy() {
        let qs = triage_questions();
        let b = triage_hypotheses();
        let naive = expected_calls_to_isolation(&qs, &b, Policy::AnswerEntropy, 6);
        let directed = expected_calls_to_isolation(&qs, &b, Policy::ExactElimination, 6);
        assert!(directed < naive, "directed {} vs naive {}", directed, naive);
        assert!(directed <= 1.75, "directed should be ~1.5, got {}", directed);
    }

    #[test]
    fn soft_evidence_never_eliminates() {
        let qs = triage_questions();
        let b = triage_hypotheses();
        let m = evaluate(&qs[1], &b);
        assert!(m.expected_info_gain_bits > 1e-6, "real information gain");
        assert!(m.expected_exact_eliminations.abs() < 1e-12, "no elimination power");
    }
}
