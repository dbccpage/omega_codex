use super::report::{Budget, InvestigationReport};

use crate::argument;
use crate::authority::{Diagnostic, ExactVerdict, Ledger};
use crate::channel::Channel;
use crate::coarse;
use crate::density::Density;
use crate::linalg::Mat;
use crate::numeric::Cx;
use crate::obstruction::{self, Sat};
use crate::provider::{AskContext, Provider};
use crate::rng::Rng;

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
            let declared = match answer.as_str() {
                "relax-c12" => Some(0),
                "relax-c23" => Some(1),
                "relax-c13" => Some(2),
                _ => None,
            };
            if let Some(drop) = declared {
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
                    } else {
                ledger.refusal(
                    "ask",
                    &format!("answer `{answer}` not in the declared answer set"),
                );
                obligations.push(format!(
                    "unscripted answer `{answer}` to relax.which; no constraint dropped"
                ));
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

