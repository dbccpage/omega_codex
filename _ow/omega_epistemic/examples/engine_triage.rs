//! Demonstration: full triage engine run under both policies.
//! Run: cargo run --example engine_triage

fn main() {
    for policy in [
        omega_epistemic::question::Policy::AnswerEntropy,
        omega_epistemic::question::Policy::ExactElimination,
    ] {
        let rep = omega_epistemic::engine::run_triage(
            policy,
            omega_epistemic::engine::Budget { max_provider_calls: 8 },
            1,
        );
        println!("{}", rep.to_markdown());
        println!("\n--- receipts (first 8 lines) ---");
        for line in rep.receipts.lines().take(8) {
            println!("{}", line);
        }
        println!();
    }
}
