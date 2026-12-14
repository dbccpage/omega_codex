//! Demonstration: the quantum mechanics of prompts — order diagnostics with
//! classical explanatory models tested first.
//! Run: cargo run --example prompt_order_demo

use omega_epistemic::channel::Admission;
use omega_epistemic::linalg::Mat;
use omega_epistemic::prompt;

fn main() {
    println!("=== Prompt order: Delta_AB diagnostics ===\n");

    // 1. set-model check (classical first)
    let order_ab: Vec<f64> = vec![0.5, 0.25, 0.25, 0.0];
    let order_ba: Vec<f64> = vec![0.25, 0.25, 0.5, 0.0];
    let l1 = prompt::joint_l1_distance(&order_ab, &order_ba);
    println!("scripted joints for question orders (A,B) and (B,A): l1 distance = {:.3}", l1);
    println!(
        "set-only classical model explains the data: {} (floor 0.01)",
        prompt::set_model_explains(&order_ab, &order_ba, 0.01)
    );
    println!("discipline: refuting the set-only model does NOT establish contextuality of any LLM;");
    println!("order-dependent classical causal models remain possible. No claim is made.\n");

    // 2. channel-level order divergence, dim 3 partial overlap
    let qa = prompt::trinion_z_question().channel(Admission::ExactTracePreserving).unwrap();
    let qb = prompt::trinion_question()
        .channel(Admission::Numerical { tol: 1e-10, note: "3-5-4 rotated basis" })
        .unwrap();
    let rho = Mat::diag(&[1.0, 0.0, 0.0]);
    let clean = prompt::order_divergence(&qa, &qb, &rho).value();
    let noisy = prompt::delta_under_noise(&qa, &qb, &rho, 0.3).value();
    println!("dim-3 partial-overlap questions: Delta_AB = {:.4}", clean);
    println!("same questions under depolarizing noise p=0.3: Delta_AB = {:.4}", noisy);
    println!("-> the order signature survives unstructured noise: it is structure, not stochastic variation\n");

    // 3. negative result: qubit MUB questions
    let qz = prompt::qubit_z_question().channel(Admission::ExactTracePreserving).unwrap();
    let qx = prompt::qubit_x_question().channel(Admission::ExactTracePreserving).unwrap();
    let states = [
        Mat::diag(&[1.0, 0.0]),
        Mat::diag(&[0.0, 1.0]),
        Mat::from_real(2, 2, &[0.5, 0.5, 0.5, 0.5]),
    ];
    for (i, s) in states.iter().enumerate() {
        let d = prompt::order_divergence(&qz, &qx, s).value();
        println!("qubit MUB questions, state {}: Delta_AB = {:.9} (exact zero)", i, d);
    }
    println!("-> NEGATIVE RESULT: mutually-unbiased qubit dephasing questions commute at channel");
    println!("   level (both orders compose to depolarization). Visible order structure needs");
    println!("   dim >= 3 with partial overlap, or non-unital operations (see tests).\n");

    // 4. non-unital
    let damp = prompt::amplitude_damping_channel();
    let plus = Mat::from_real(2, 2, &[0.5, 0.5, 0.5, 0.5]);
    let d1 = prompt::order_divergence(&damp, &qx, &plus).value();
    let d2 = prompt::order_divergence(&qx, &damp, &plus).value();
    println!("amplitude damping (commit-to-answer, non-unital) vs X-dephasing: {:.4} / {:.4}", d1, d2);
    println!("-> 'ask for a construction' vs 'ask for a countermodel' modeled as non-commuting");
    println!("   operations: order changes the resulting representation (a diagnostic, not a verdict).");
}
