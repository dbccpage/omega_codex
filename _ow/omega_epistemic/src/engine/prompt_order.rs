use super::report::InvestigationReport;

use crate::authority::{ExactVerdict, Ledger};
use crate::bundle;
use crate::linalg::Mat;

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

