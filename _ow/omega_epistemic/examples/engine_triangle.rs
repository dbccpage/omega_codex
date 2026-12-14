//! Demonstration: full engine runs (offline replay provider).
//! Run: cargo run --example engine_triangle   (also engine_triage)

fn main() {
    let mut provider = omega_epistemic::provider::ReplayProvider::new(
        vec![
            ("relax.which".into(), "relax-c23".into()),
            ("commit.x1".into(), "1".into()),
        ],
        42,
    );
    let rep = omega_epistemic::engine::run_triangle(
        &mut provider,
        omega_epistemic::engine::Budget { max_provider_calls: 4 },
        42,
    );
    println!("{}", rep.to_markdown());
    println!("--- receipts (first 12 lines) ---");
    for line in rep.receipts.lines().take(12) {
        println!("{}", line);
    }
}
