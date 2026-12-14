//! Demonstration: the next-question problem — acquisition policies compared.
//! Run: cargo run --example next_question_demo

use omega_epistemic::question::{self, Policy};

fn main() {
    println!("=== The next-question problem ===\n");
    let qs = question::triage_questions();
    let b = question::triage_hypotheses();
    println!("hypotheses: {:?}  priors {:?}", b.hyps, b.priors);
    println!("questions: {:?}\n", qs.iter().map(|q| q.id.clone()).collect::<Vec<_>>());

    println!("{:<20} {:>10} {:>10} {:>12} {:>8}", "question", "ansH(bits)", "IG(bits)", "E[elim]", "E[live]");
    for q in &qs {
        let m = question::evaluate(q, &b);
        println!(
            "{:<20} {:>10.3} {:>10.3} {:>12.3} {:>8.3}",
            m.qid,
            m.expected_answer_entropy_bits,
            m.expected_info_gain_bits,
            m.expected_exact_eliminations,
            m.expected_live_hypotheses
        );
    }
    println!("\n'entropy reduction is not epistemic improvement': test.binning has the MAXIMUM answer entropy (2 bits) and ZERO elimination power; a posterior can collapse with complete confidence while the constraint system is still unsat — correctness is decided by the exact solvers, never by confidence.\n");

    println!("--- expected questions to exact isolation (greedy rollout) ---");
    for pol in [Policy::AnswerEntropy, Policy::InfoGain, Policy::ExactElimination] {
        let e = question::expected_calls_to_isolation(&qs, &b, pol, 6);
        println!("{:<45} {:.3} expected calls", pol.name(), e);
    }
    println!("\nrecovered insight: with dyadic-representable likelihoods, posterior information gain");
    println!("and exact elimination align (both prefer test.serialize); divergence requires soft");
    println!("non-dyadic likelihoods, which are excluded from the exact machinery by design.");
    println!("\n(the answer-entropy policy is marked infinite because in isolation it re-asks the");
    println!(" maximum-entropy question; the engine loop forbids re-asking, so in practice it");
    println!(" wastes one call on each zero-elimination question before reaching the decisive one.)");
}
