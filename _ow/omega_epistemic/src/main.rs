//! Command-line runner for the omega_epistemic engine.
//!
//! Usage:
//!   omega_epistemic [--problem triangle|triage|prompt-order|sign|all]
//!   --[--budget N] [--seed S] [--out DIR]
//!
//! Runs the offline replay provider: no model calls, no network, fully
//! reproducible. Receipts (JSONL) and reports (Markdown) land in DIR.

use std::path::PathBuf;

fn main() {
    let mut problem = "all".to_string();
    let mut budget = 4usize;
    let mut seed = 42u64;
    let mut out = PathBuf::from("receipts");
    let mut args = std::env::args().skip(1);
    while let Some(arg) = args.next() {
        match arg.as_str() {
            "--problem" => problem = args.next().unwrap_or_else(|| "all".into()),
            "--budget" => budget = args.next().and_then(|v| v.parse().ok()).unwrap_or(4),
            "--seed" => seed = args.next().and_then(|v| v.parse().ok()).unwrap_or(42),
            "--out" => out = PathBuf::from(args.next().unwrap_or_else(|| "receipts".into())),
            other => {
                eprintln!("unknown argument {}", other);
                std::process::exit(2);
            }
        }
    }
    std::fs::create_dir_all(&out).expect("create output directory");

    let run = |name: &str, rep: omega_epistemic::engine::InvestigationReport| {
        let md_path = out.join(format!("{}.md", name));
        let jsonl_path = out.join(format!("{}.jsonl", name));
        std::fs::write(&md_path, rep.to_markdown()).expect("write report");
        std::fs::write(&jsonl_path, &rep.receipts).expect("write receipts");
        println!("=== {} ===", rep.title);
        for line in &rep.narrative {
            println!("  {}", line);
        }
        for v in &rep.verdicts {
            println!("  [VERIFIED] {}", v.describe());
        }
        for o in &rep.obligations {
            println!("  [OBLIGATION] {}", o);
        }
        println!(
            "  provider: {} ({} calls); receipts digest {:016x}",
            rep.provider, rep.provider_calls, rep.receipts_digest
        );
        println!("  written: {} and {}", md_path.display(), jsonl_path.display());
        println!();
    };

    let budget = omega_epistemic::engine::Budget { max_provider_calls: budget };

    if problem == "triangle" || problem == "all" {
        let mut provider = omega_epistemic::provider::ReplayProvider::new(
            vec![
                ("relax.which".into(), "relax-c23".into()),
                ("commit.x1".into(), "1".into()),
            ],
            seed,
        );
        let rep = omega_epistemic::engine::run_triangle(&mut provider, budget, seed);
        run("engine_triangle", rep);
    }
    if problem == "triage" || problem == "all" {
        for policy in [
            omega_epistemic::question::Policy::AnswerEntropy,
            omega_epistemic::question::Policy::ExactElimination,
        ] {
            let rep = omega_epistemic::engine::run_triage(policy, budget, seed);
            let name = match policy {
                omega_epistemic::question::Policy::AnswerEntropy => "engine_triage_naive",
                omega_epistemic::question::Policy::ExactElimination => "engine_triage_directed",
                _ => "engine_triage_other",
            };
            run(name, rep);
        }
    }
    if problem == "prompt-order" || problem == "all" {
        let rep = omega_epistemic::engine::run_prompt_order();
        run("prompt_order", rep);
    }
    if problem == "sign" || problem == "all" {
        let rep = omega_epistemic::engine::run_sign_cycle();
        run("sign_cycle", rep);
    }
}
