//! `cargo run --release -- [--report PATH]`: print the JSON report; exit 1 unless PASS.

use std::process::ExitCode;

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().collect();
    let report = check_discrete_fisher::run();
    let text = serde_json::to_string_pretty(&report).expect("report serialises");
    if let Some(i) = args.iter().position(|a| a == "--report") {
        let path = args.get(i + 1).expect("--report needs a path");
        std::fs::write(path, format!("{text}\n")).expect("write report");
    }
    println!("{text}");
    if report["verdict"] == "PASS" {
        ExitCode::SUCCESS
    } else {
        ExitCode::FAILURE
    }
}
