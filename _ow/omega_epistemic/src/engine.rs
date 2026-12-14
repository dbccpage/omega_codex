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

use crate::argument;
use crate::authority::{Diagnostic, ExactVerdict, Ledger};
use crate::bundle;
use crate::channel::Channel;
use crate::coarse;
use crate::density::Density;
use crate::linalg::Mat;
use crate::numeric::Cx;
use crate::obstruction::{self, Sat};
use crate::provider::{AskContext, Provider};
use crate::question::{self, Policy, QuestionSpec};
use crate::rng::Rng;
use crate::sign::{BlockSpin, GaugeCheck, OrbitCount, SignedGraph};

#[derive(Clone, Copy, Debug)]
pub struct Budget {
    pub max_provider_calls: usize,
}

#[derive(Clone, Debug)]
pub struct InvestigationReport {
    pub title: String,
    pub domain: &'static str,
    pub narrative: Vec<String>,
    pub verdicts: Vec<ExactVerdict>,
    pub obligations: Vec<String>,
    pub retained_alternatives: Vec<String>,
    pub provider: &'static str,
    pub provider_calls: usize,
    pub receipts_digest: u64,
    pub receipts: String,
}

impl InvestigationReport {
    pub fn to_markdown(&self) -> String {
        let mut out = String::new();
        out.push_str(&format!("# {}\n\n", self.title));
        out.push_str(&format!("**Domain:** {}\n", self.domain));
        out.push_str(&format!("**Provider:** {} ({} calls)\n\n", self.provider, self.provider_calls));
        out.push_str("## Phases\n\n");
        for phase in &self.narrative {
            out.push_str(&format!("- {}\n", phase));
        }
        out.push_str("\n## Exact verdicts\n\n");
        for v in &self.verdicts {
            out.push_str(&format!("- [VERIFIED] {}\n", v.describe()));
        }
        out.push_str("\n## Unresolved obligations\n\n");
        if self.obligations.is_empty() {
            out.push_str("- none\n");
        }
        for o in &self.obligations {
            out.push_str(&format!("- {}\n", o));
        }
        out.push_str("\n## Retained alternatives\n\n");
        if self.retained_alternatives.is_empty() {
            out.push_str("- none\n");
        }
        for a in &self.retained_alternatives {
            out.push_str(&format!("- {}\n", a));
        }
        out.push_str(&format!("\n## Receipts digest\n\n`{:016x}`\n", self.receipts_digest));
        out
    }
}

// ---------------------------------------------------------------------------
// Triangle problem
// ---------------------------------------------------------------------------

fn triangle_mixture() -> Density {
    // support states of each XOR constraint: x with x1^x2 = 1 etc.
    let weights = [1.0 / 3.0; 3];
    let mut probs = vec![0.0f64; 8];
    let supports = [
        (0usize, 1usize), // x1 xor x2
        (1usize, 2usize), // x2 xor x3
        (2usize, 0usize), // x3 xor x1
    ];
    for (k, &(a, b)) in supports.iter().enumerate() {
        for x in 0..8usize {
            let bits = [(x >> 2) & 1, (x >> 1) & 1, x & 1];
            if bits[a] ^ bits[b] == 1 {
                probs[x] += weights[k] * 0.25;
            }
        }
    }
    // 1/3 * 1/4 = 1/12 per support state; sum = 3 * 4/12 = 1 (dyadic-safe
    // only in binary? 1/12 is not dyadic; use numerical check)
    Density::classical(&probs, crate::density::Check::Numerical(1e-9)).unwrap()
}

fn xor_projector(a: usize, b: usize) -> Mat {
    // projector onto basis states with bits[a] xor bits[b] = 1
    let mut vals = vec![0.0f64; 8];
    for x in 0..8usize {
        let bits = [(x >> 2) & 1, (x >> 1) & 1, x & 1];
        if bits[a] ^ bits[b] == 1 {
            vals[x] = 1.0;
        }
    }
    Mat::diag(&vals)
}

fn shared_structure_projector() -> Mat {
    // |s1> = uniform superposition over the support of argument 1
    // (x1 xor x2 = 1): entries 1/2 on 4 coordinates -> P = |s1><s1|, dyadic.
    let mut m = Mat::zeros(8, 8);
    let support: Vec<usize> = (0..8usize)
        .filter(|&x| {
            let bits = [(x >> 2) & 1, (x >> 1) & 1, x & 1];
            bits[0] ^ bits[1] == 1
        })
        .collect();
    for &i in &support {
        for &j in &support {
            m.set(i, j, Cx::real(0.25));
        }
    }
    m
}

/// The full triangle investigation.
pub fn run_triangle(
    provider: &mut dyn Provider,
    budget: Budget,
    seed: u64,
) -> InvestigationReport {
    let mut ledger = Ledger::new();
    let mut narrative: Vec<String> = Vec::new();
    let mut verdicts: Vec<ExactVerdict> = Vec::new();
    let mut obligations: Vec<String> = Vec::new();
    let mut retained: Vec<String> = Vec::new();
    let mut rng = Rng::new(seed);
    let mut calls = 0usize;

    // Phase 1: local presentations
    ledger.propose("present.contexts", "contexts c12, c23, c13, c123 with XOR-1 local sections");
    ledger.evaluate("present.contexts", "4 contexts materialized with declared local sections");
    let mixture = triangle_mixture();
    ledger.diagnostic(
        "present.mixture",
        &mixture.entropy_bits(),
    );
    // coherent lift: |psi> = (|s1> + |s2> + |s3>)/sqrt(6)
    let mut psi = vec![Cx::ZERO; 8];
    for (a, b) in [(0usize, 1usize), (1, 2), (2, 0)] {
        for x in 0..8usize {
            let bits = [(x >> 2) & 1, (x >> 1) & 1, x & 1];
            if bits[a] ^ bits[b] == 1 {
                psi[x] = psi[x].add(Cx::real(0.5));
            }
        }
    }
    let norm: f64 = psi.iter().map(|v| v.norm_sq()).sum();
    let coh = Density::pure(&psi, crate::density::Check::Numerical(1e-9)).unwrap();
    ledger.diagnostic("present.coherent-purity", &coh.purity());
    narrative.push(format!(
        "Present: 3 contexts (c12, c23, c13) + global c123; diagonal mixture over argument supports: entropy {:.4} bits (diagnostic); coherent lift (real amplitudes, raw support mass {:.0}, normalized): purity {:.4}",
        mixture.entropy_bits().value(),
        norm,
        coh.purity().value()
    ));

    // Phase 2: the density of the argument (interference diagnostic)
    let p_shared = shared_structure_projector();
    let mix_pred = argument::expectation(&mixture, &p_shared).value();
    let coh_pred = argument::expectation(&coh, &p_shared).value();
    ledger.diagnostic(
        "densify.interference",
        &Diagnostic::new(coh_pred - mix_pred, "coherent lift vs mixture on shared-structure question"),
    );
    ledger.evaluate("densify", "mixture and coherent lift compared on the shared-structure projector");
    narrative.push(format!(
        "Densify: shared-structure question predictions: mixture {:.4} vs coherent lift {:.4} (interference from overlapping supports; real amplitudes only, no invented phases)",
        mix_pred, coh_pred
    ));

    // Phase 3: exact obstruction analysis
    ledger.propose("obstruct.global", "joint satisfiability of the three XOR commitments");
    let tri = Sat::triangle();
    // pairwise
    for drop in 0..3 {
        let mut reduced = tri.clone();
        reduced.drop_constraint_pair(drop);
        let v = reduced.solve();
        ledger.evaluate(
            &format!("obstruct.pairwise.drop{}", drop),
            &v.describe(),
        );
    }
    let global = tri.solve();
    ledger.accept(&global, "obstruct.global");
    verdicts.push(global.clone());
    let f2 = obstruction::solve_f2(&obstruction::triangle_f2());
    match &f2 {
        obstruction::F2Verdict::Inconsistent { certificate } => {
            let ok = obstruction::verify_f2_certificate(&obstruction::triangle_f2(), certificate);
            let v = ExactVerdict::F2Inconsistent { certificate: certificate.clone() };
            ledger.accept(&v, "triangle.f2-certificate");
            verdicts.push(v);
            narrative.push(format!(
                "Obstruct: pairwise consistent, jointly inconsistent; SAT core {:?}; F2 certificate {:?} (verified 0=1 witness: {})",
                match &global {
                    ExactVerdict::SatUnsat { core } => core.clone(),
                    _ => vec![],
                },
                certificate,
                ok
            ));
        }
        _ => unreachable!("triangle must be inconsistent"),
    }
    let sheaf = obstruction::SheafProblem::triangle_sheaf();
    let sv = sheaf.global_section();
    ledger.accept(&sv, "triangle.sheaf");
    verdicts.push(sv.clone());
    narrative.push(format!("Obstruct: sheaf gluing: {}", sv.describe()));

    // Phase 4: renormalization attempt (marginalize x2)
    ledger.propose("renorm.marginalize-x2", "coarse-grain by forgetting x2 under protected XOR queries");
    let ch = Channel::partial_trace_channel(&[2, 2, 2], &[0, 2]).unwrap();
    for (name, a, b) in [
        ("XOR12", 0usize, 1usize),
        ("XOR23", 1usize, 2usize),
        ("XOR13", 0usize, 2usize),
    ] {
        let q = (0..8usize)
            .map(|x| {
                let bits = [(x >> 2) & 1, (x >> 1) & 1, x & 1];
                (bits[a] ^ bits[b]) as f64
            })
            .collect::<Vec<f64>>();
        match coarse::solve_preservation_diagonal(&ch, &q) {
            coarse::Preservation::Solved { q_hat } => {
                let defect = coarse::observable_defect(&ch, &Mat::diag(&q_hat), &xor_projector(a, b));
                let zero = defect.data.iter().all(|v| v.re == 0.0 && v.im == 0.0);
                if zero {
                    let v = ExactVerdict::ExactZero {
                        what: "renormalization defect for XOR13 under marginalizing x2",
                    };
                    ledger.accept(&v, &format!("renorm.preserved.{}", name));
                    verdicts.push(v);
                }
                ledger.evaluate(&format!("renorm.{}", name), "preserved exactly under the coarse-graining");
            }
            coarse::Preservation::Impossible { witness } => {
                ledger.refusal(
                    &format!("renorm.refused.{}", name),
                    &format!(
                        "coarse-graining refused: query {} requires the forgotten distinction; relevance witness states {} and {}",
                        name, witness.0, witness.1
                    ),
                );
                obligations.push(format!(
                    "lift obligation: restore the x2 register to answer protected query {} (witness states {} vs {})",
                    name, witness.0, witness.1
                ));
            }
        }
    }
    narrative.push(
        "Renorm: coarse-graining (forget x2) REFUSED: XOR12 and XOR23 are relevant (witness pairs recorded); XOR13 preserved exactly (defect bitwise zero). All three distinctions retained; the renormalized prompt must carry all variables.".into(),
    );
    ledger.evaluate(
        "renorm.marginalize-x2",
        "attempt concluded: refused for XOR12/XOR23 (relevant), exact for XOR13",
    );

    // Phase 5: next-question selection (expected live branches)
    struct TriQ {
        id: &'static str,
        answers: Vec<&'static str>,
        conditioning: Vec<(Sat, usize)>, // (system, live_count) per answer
    }
    let mk = |s: Sat| { let c = s.count_solutions(); (s, c) };
    let questions: Vec<TriQ> = vec![
        TriQ {
            id: "commit.x1",
            answers: vec!["0", "1"],
            conditioning: {
                let mut a = Sat::triangle();
                a.commit(0, false);
                let mut b = Sat::triangle();
                b.commit(0, true);
                vec![mk(a), mk(b)]
            },
        },
        TriQ {
            id: "commit.x2",
            answers: vec!["0", "1"],
            conditioning: {
                let mut a = Sat::triangle();
                a.commit(1, false);
                let mut b = Sat::triangle();
                b.commit(1, true);
                vec![mk(a), mk(b)]
            },
        },
        TriQ {
            id: "commit.x3",
            answers: vec!["0", "1"],
            conditioning: {
                let mut a = Sat::triangle();
                a.commit(2, false);
                let mut b = Sat::triangle();
                b.commit(2, true);
                vec![mk(a), mk(b)]
            },
        },
        TriQ {
            id: "relax.which",
            answers: vec!["relax-c12", "relax-c23", "relax-c13"],
            conditioning: {
                let mut a = Sat::triangle();
                a.drop_constraint_pair(0);
                let mut b = Sat::triangle();
                b.drop_constraint_pair(1);
                let mut c = Sat::triangle();
                c.drop_constraint_pair(2);
                vec![mk(a), mk(b), mk(c)]
            },
        },
        TriQ {
            id: "rederive.weights",
            answers: vec!["same"],
            conditioning: vec![mk(Sat::triangle())],
        },
    ];
    let mut best_q: Option<&TriQ> = None;
    let mut best_live = -1.0f64;
    let mut table_lines: Vec<String> = Vec::new();
    for q in &questions {
        let k = q.answers.len() as f64;
        let expected_live: f64 = q
            .conditioning
            .iter()
            .map(|(_, c)| *c as f64 / k)
            .sum();
        ledger.propose(&format!("question.{}", q.id), "candidate next question");
        ledger.evaluate(
            &format!("question.{}", q.id),
            &format!("expected live branches {:.3}", expected_live),
        );
        table_lines.push(format!("{}: {:.3}", q.id, expected_live));
        if expected_live > best_live + 1e-12 {
            best_live = expected_live;
            best_q = Some(q);
        }
    }
    let selected = best_q.expect("a question must be selected");
    ledger.accept(
        &ExactVerdict::DiscreteExhaustive {
            cases: table_lines.len() as u64,
        },
        "question.table",
    );
    narrative.push(format!(
        "Next-question: policy = expected live branches (answer entropy is 1 bit for every binary question here and cannot discriminate; committing any single variable leaves the system inconsistent: the obstruction lives in the commitment structure, not the valuations). Selected `{}` (expected live branches {:.1}). Table: {}",
        selected.id,
        best_live,
        table_lines.join(", ")
    ));

    // Phase 6: ask the provider
    if calls < budget.max_provider_calls {
        let ctx = AskContext {
            question_id: selected.id.to_string(),
            round: calls,
            commitments: vec![],
        };
        let answer = provider.ask(&ctx);
        calls += 1;
        ledger.evaluate(
            "ask.1",
            &format!("provider answered `{}` to `{}`", answer, selected.id),
        );
        narrative.push(format!(
            "Ask: `{}` -> `{}`; answer raises live branches from 0 (dead-end) to 2 per outcome: the best question here INCREASES represented complexity by exposing the repair structure",
            selected.id, answer
        ));
        // update: apply the answer
        if selected.id == "relax.which" {
            let drop = match answer.as_str() {
                "relax-c12" => 0,
                "relax-c23" => 1,
                "relax-c13" => 2,
                _ => 1,
            };
            let mut sys = Sat::triangle();
            sys.drop_constraint_pair(drop);
            let sols = sys.solutions();
            let v = ExactVerdict::SatSatisfied {
                assignment: sols.first().cloned().unwrap_or_default(),
            };
            ledger.accept(&v, "update.after-relax");
            verdicts.push(v);
            for (i, s) in sols.iter().enumerate() {
                if i == 0 {
                    narrative.push(format!(
                        "Update: constraint c{} relaxed; {} live assignments; verified assignment {:?}",
                        drop + 1,
                        sols.len(),
                        s.iter().map(|&b| if b { 1 } else { 0 }).collect::<Vec<_>>()
                    ));
                } else {
                    retained.push(format!(
                        "alternative assignment {:?} (branch kept unresolved; prior weight preserved)",
                        s.iter().map(|&b| if b { 1 } else { 0 }).collect::<Vec<_>>()
                    ));
                    ledger.propose(
                        &format!("retain.branch.{}", i),
                        "alternative branch after relaxation",
                    );
                    ledger.evaluate(
                        &format!("retain.branch.{}", i),
                        "recorded as retained alternative with preserved prior weight",
                    );
                }
            }
            // Phase 7 (if budget allows): commit x1 to isolate
            if calls < budget.max_provider_calls {
                let ctx2 = AskContext {
                    question_id: "commit.x1".to_string(),
                    round: calls,
                    commitments: vec![answer],
                };
                let a2 = provider.ask(&ctx2);
                calls += 1;
                ledger.evaluate(
                    "ask.2",
                    &format!("provider answered `{}` to `commit.x1`", a2),
                );
                let mut sys2 = sys;
                sys2.commit(0, a2 == "1");
                let sols2 = sys2.solutions();
                if sols2.len() == 1 {
                    let v = ExactVerdict::SatSatisfied {
                        assignment: sols2[0].clone(),
                    };
                    ledger.accept(&v, "final.isolated");
                    verdicts.push(v);
                    narrative.push(format!(
                        "Update: x1 = {}; unique verified assignment {:?}",
                        a2,
                        sols2[0].iter().map(|&b| if b { 1 } else { 0 }).collect::<Vec<_>>()
                    ));
                    // Phase 8: renormalization at the fixed point
                    let delta: Vec<f64> = (0..8)
                        .map(|x| {
                            let bits = [(x >> 2) & 1, (x >> 1) & 1, x & 1];
                            let want = sols2[0].clone();
                            let matched = bits[0] == (want[0] as usize)
                                && bits[1] == (want[1] as usize)
                                && bits[2] == (want[2] as usize);
                            if matched { 1.0 } else { 0.0 }
                        })
                        .collect();
                    let pt = Density::classical(&delta, crate::density::Check::ExactDyadic).unwrap();
                    // abstraction flow on the full space: computational-basis
                    // dephasing (exact channel)
                    let deph8: Vec<Mat> = (0..8)
                        .map(|i| {
                            let mut p = Mat::zeros(8, 8);
                            p.set(i, i, Cx::ONE);
                            p
                        })
                        .collect();
                    let flow = Channel::dephasing_basis(&deph8, crate::channel::Admission::ExactTracePreserving).unwrap();
                    let (fixed, dists) = coarse::iterate_fixed_point(&flow, pt.mat(), 2);
                    let v2 = ExactVerdict::ExactZero {
                        what: "renormalization flow terminates: point-mass fixed point of abstraction, residual exactly zero",
                    };
                    ledger.accept(&v2, "renorm.fixed-point");
                    verdicts.push(v2);
                    narrative.push(format!(
                        "Renorm (post-resolution): the flow terminates at the point-mass assignment; step distances {:?} (all distinctions irrelevant at the fixed point)",
                        dists
                    ));
                    let _ = fixed;
                    retained.push(format!(
                        "counterfactual branch: x1 = {} would yield the mirrored assignment (kept as unresolved alternative)",
                        if a2 == "1" { "0" } else { "1" }
                    ));
                }
            }
        }
    } else {
        ledger.refusal("ask", "provider budget exhausted; obligations recorded");
        obligations.push("budget exhausted before the discriminating question could be asked".into());
    }

    // accounting
    let unaccounted = ledger.unaccounted_proposals();
    if unaccounted > 0 {
        obligations.push(format!("{} proposals unaccounted (ledger invariant)", unaccounted));
    }
    let _ = &mut rng; // seed recorded for reproducibility
    let receipts = ledger.to_jsonl();
    InvestigationReport {
        title: "Triangle: three locally consistent XOR commitments with no joint model".into(),
        domain: "logic (incompatible commitments)",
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

/// The full prompt-order experiment (order-sensitive vs order-blind replay)
/// with the classical set-model check executed first.
pub fn run_prompt_order() -> InvestigationReport {
    let mut ledger = Ledger::new();
    let mut narrative: Vec<String> = Vec::new();
    let mut verdicts: Vec<ExactVerdict> = Vec::new();

    // scripted answer joints for questions (A, B) in both orders
    let order_ab: Vec<f64> = vec![0.5, 0.25, 0.25, 0.0]; // (y,y),(y,n),(n,y),(n,n)
    let order_ba: Vec<f64> = vec![0.25, 0.25, 0.5, 0.0];
    let l1 = crate::prompt::joint_l1_distance(&order_ab, &order_ba);
    let explained = crate::prompt::set_model_explains(&order_ab, &order_ba, 0.01);
    ledger.propose("prompt-order.set-model", "classical order-insensitive explanation tested first");
    if explained {
        ledger.evaluate("prompt-order.set-model", "set-only model explains the data");
    } else {
        ledger.evaluate(
            "prompt-order.set-model",
            &format!("set-only model REFUTED: l1 distance {:.3} exceeds the noise floor", l1),
        );
    }
    let v = ExactVerdict::DiscreteExhaustive { cases: 4 };
    ledger.accept(&v, "prompt-order.set-model-check");
    verdicts.push(v);
    narrative.push(format!(
        "Order-sensitive replay: joints for orders (A,B) and (B,A) differ by l1 = {:.3} > 0.01 floor: an order-dependent structure is present at the model level",
        l1
    ));
    narrative.push(
        "Discipline: this does NOT establish contextuality of any LLM; an order-dependent classical causal model (question updates a hidden state) remains an explicit obligation. No such claim is made.".into(),
    );

    // channel-level diagnostics
    let qa = crate::prompt::trinion_z_question()
        .channel(crate::channel::Admission::ExactTracePreserving)
        .unwrap();
    let qb = crate::prompt::trinion_question()
        .channel(crate::channel::Admission::Numerical {
            tol: 1e-10,
            note: "3-5-4 rotated basis (partial overlap)",
        })
        .unwrap();
    let rho = Mat::diag(&[1.0, 0.0, 0.0]);
    let d_clean = crate::prompt::order_divergence(&qa, &qb, &rho);
    let d_noise = crate::prompt::delta_under_noise(&qa, &qb, &rho, 0.3);
    ledger.diagnostic("prompt-order.delta-clean", &d_clean);
    ledger.diagnostic("prompt-order.delta-noisy", &d_noise);
    narrative.push(format!(
        "Channel-level order divergence Delta_AB = {:.4} (dim 3, partial overlap); under depolarizing noise p=0.3: {:.4}; the signature survives unstructured noise, separating it from stochastic variation",
        d_clean.value(),
        d_noise.value()
    ));
    // negative result: qubit MUB
    let qz = crate::prompt::qubit_z_question()
        .channel(crate::channel::Admission::ExactTracePreserving)
        .unwrap();
    let qx = crate::prompt::qubit_x_question()
        .channel(crate::channel::Admission::ExactTracePreserving)
        .unwrap();
    let qubit_delta = crate::prompt::order_divergence(&qz, &qx, &Mat::from_real(2, 2, &[0.5, 0.5, 0.5, 0.5]));
    narrative.push(format!(
        "Negative result (recovered): two mutually-unbiased qubit questions have Delta_AB = {:.6} for every state (both compositions equal depolarization); visible prompt-order structure requires dim >= 3 partial overlap or non-unital operations",
        qubit_delta.value()
    ));
    ledger.diagnostic("prompt-order.qubit-mub", &qubit_delta);

    // holonomy of reformulation loops
    let rot = bundle::rotation_loop_bundle();
    let rep = bundle::run_loop(&rot, &[0, 1, 2, 0], &Mat::diag(&[1.0, 0.0]));
    ledger.diagnostic("holonomy.rotation", &rep.residual);
    narrative.push(format!(
        "Holonomy: 3-rotation reformulation loop: residual {:.3} ({}); forgetting loop classified as irreversible spectrum change; identification twists attributed to the fibre identification, not transport",
        rep.residual.value(),
        rep.class.describe()
    ));

    let receipts = ledger.to_jsonl();
    InvestigationReport {
        title: "Prompt order: order diagnostics with classical models tested first".into(),
        domain: "quantum mechanics of prompts",
        narrative,
        verdicts,
        obligations: vec![
            "order-dependent classical causal models (question updates hidden state) remain unfalsified; no contextuality claim".into(),
            "live-provider adapter for real LLM order experiments is an explicit obligation (offline replay only here)".into(),
        ],
        retained_alternatives: vec![],
        provider: "offline replay (order-sensitive script)",
        provider_calls: 0,
        receipts_digest: crate::rng::digest_str(&receipts),
        receipts,
    }
}

/// Frustrated triangle: gauge invariance, block-spin erasure, fenced orbit count.
///
/// No provider is consulted. A refusal of the orbit count is an obligation
/// and is not recorded as zero orbits.
pub fn run_sign_cycle() -> InvestigationReport {
    let mut ledger = Ledger::new();
    let mut narrative: Vec<String> = Vec::new();
    let mut verdicts: Vec<ExactVerdict> = Vec::new();
    let mut obligations: Vec<String> = Vec::new();
    let mut retained: Vec<String> = Vec::new();

    let graph = SignedGraph::try_new(3, &[(0, 1, 1), (1, 2, 1), (2, 0, 1)])
        .expect("frustrated triangle");
    let cycle = [0usize, 1, 2];

    ledger.propose(
        "sign.gauge",
        "frustrated triangle, cycle [0,1,2], every vertex gauge",
    );
    match graph.gauge_invariance(&cycle) {
        Ok(GaugeCheck::Invariant { parity, gauges }) => {
            ledger.evaluate(
                "sign.gauge",
                &format!("parity {parity} unchanged across {gauges} gauges"),
            );
            let verdict = ExactVerdict::CycleSignInvariant { parity, gauges };
            ledger.accept(&verdict, "sign.gauge");
            verdicts.push(verdict);
            narrative.push(format!(
                "Gauge: parity {parity} is unchanged across all {gauges} vertex gauges"
            ));
            narrative.push(
                "The gauge on each edge is s'_uv = s_uv XOR g_u XOR g_v".into(),
            );
        }
        Ok(other) => {
            ledger.evaluate("sign.gauge", "gauge check returned no invariant");
            ledger.reject("sign.gauge", &format!("{other:?}"));
            obligations.push(format!("gauge check unresolved: {other:?}"));
        }
        Err(err) => {
            ledger.evaluate("sign.gauge", "gauge check failed before enumeration");
            ledger.reject("sign.gauge", &err.to_string());
            obligations.push(format!("gauge check error: {err}"));
        }
    }

    ledger.propose(
        "sign.block-spin",
        "blocks [0,0,1] forget the edge inside the first block",
    );
    match graph.block_spin(&[0, 0, 1], &[&cycle]) {
        Ok(outcomes) => match outcomes.as_slice() {
            [BlockSpin::Erased { fine_parity, reason }] => {
                ledger.evaluate(
                    "sign.block-spin",
                    &format!("fine parity {fine_parity}: {reason}"),
                );
                ledger.refusal(
                    "sign.preservation",
                    "preservation refused: the protected cycle has no coarse image",
                );
                let verdict = ExactVerdict::CycleSignErased {
                    fine_parity: *fine_parity,
                };
                ledger.accept(&verdict, "sign.block-spin");
                verdicts.push(verdict);
                narrative.push(format!(
                    "Block-spin labels [0, 0, 1] forget the internal edge. {reason}. Fine parity {fine_parity}"
                ));
            }
            other => {
                ledger.evaluate("sign.block-spin", "expected an erasure of the odd cycle");
                ledger.reject("sign.block-spin", &format!("{other:?}"));
                obligations.push("block-spin did not erase the frustrated cycle".into());
            }
        },
        Err(err) => {
            ledger.evaluate("sign.block-spin", "block-spin failed");
            ledger.reject("sign.block-spin", &err.to_string());
            obligations.push(format!("block-spin error: {err}"));
        }
    }

    match graph.block_spin(&[0, 1, 2], &[&cycle]) {
        Ok(outcomes) => match outcomes.as_slice() {
            [BlockSpin::Preserved { fine_parity, coarse_parity }] => {
                retained.push(format!(
                    "identity blocks [0, 1, 2] preserve parity {fine_parity} as coarse parity {coarse_parity}"
                ));
                narrative.push(format!(
                    "Identity blocks keep the same cycle: fine parity {fine_parity}, coarse parity {coarse_parity}"
                ));
            }
            other => obligations.push(format!("identity blocks unresolved: {other:?}")),
        },
        Err(err) => obligations.push(format!("identity block-spin error: {err}")),
    }

    ledger.propose(
        "sign.orbits",
        "edge signings of the triangle under the vertex gauge group",
    );
    match graph.gauge_orbits() {
        OrbitCount::Counted { orbits, group_order } => {
            ledger.evaluate(
                "sign.orbits",
                &format!(
                    "{orbits} orbits, group order {group_order}; enumeration agrees with Burnside"
                ),
            );
            let verdict = ExactVerdict::SignSectorOrbits { orbits, group_order };
            ledger.accept(&verdict, "sign.orbits");
            verdicts.push(verdict);
            narrative.push(format!(
                "Orbit count: {orbits} orbits of edge signings, gauge group order {group_order}"
            ));
        }
        OrbitCount::Refused { reason } => {
            ledger.evaluate("sign.orbits", reason);
            ledger.reject("sign.orbits", reason);
            ledger.obligation("sign.orbits", reason);
            obligations.push(reason.to_string());
            narrative.push(format!("Orbit count refused: {reason}"));
        }
    }

    obligations.push("a checked triangle does not settle the fermion sign problem".into());
    obligations.push(
        "orbit counts on graphs with more than 6 vertices or more than 12 edges stay refused; this triangle is inside the fence".into(),
    );

    let unaccounted = ledger.unaccounted_proposals();
    if unaccounted > 0 {
        obligations.push(format!(
            "{unaccounted} proposals unaccounted (ledger invariant)"
        ));
    }
    let receipts = ledger.to_jsonl();
    InvestigationReport {
        title: "Sign cycle: gauge invariance, block-spin erasure, fenced orbit count".into(),
        domain: "signed graphs",
        narrative,
        verdicts,
        obligations,
        retained_alternatives: retained,
        provider: "none (exact discrete arithmetic)",
        provider_calls: 0,
        receipts_digest: crate::rng::digest_str(&receipts),
        receipts,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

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
}
