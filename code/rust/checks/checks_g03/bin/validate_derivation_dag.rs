//! Validate dag/derivation_dag.json against repository artifacts, receipts, and Claim
//! Hygiene rules. See `checks_g03::validate` for the scope.
//!
//! Usage: validate_derivation_dag [--dag PATH] [--run-checks] [--fail-on-skips]
//! Prints the summary as JSON and exits 0; a refusal is printed on stderr with exit 1.

use checks_g03::pyjson::J;
use checks_g03::source::Source;
use checks_g03::validate::{validate_dag_data, Options};
use std::path::PathBuf;
use std::process::ExitCode;

const USAGE: &str = "usage: validate_derivation_dag [-h] [--dag DAG] [--run-checks] [--fail-on-skips]";

fn main() -> ExitCode {
    let mut dag = PathBuf::from("dag/derivation_dag.json");
    let mut opts = Options::default();
    let mut args = std::env::args().skip(1);
    while let Some(arg) = args.next() {
        match arg.as_str() {
            "--dag" => match args.next() {
                Some(p) => dag = PathBuf::from(p),
                None => {
                    eprintln!("{USAGE}\nerror: argument --dag: expected one argument");
                    return ExitCode::from(2);
                }
            },
            "--run-checks" => opts.run_checks = true,
            "--fail-on-skips" => opts.fail_on_skips = true,
            "-h" | "--help" => {
                println!("{USAGE}\n");
                println!("Validate dag/derivation_dag.json against repository artifacts, receipts, and Claim Hygiene rules.\n");
                println!("options:");
                println!("  --dag DAG        Path to derivation_dag.json");
                println!("  --run-checks     Execute the Rust target of every referenced check and verify exit code 0");
                println!("  --fail-on-skips  With --run-checks: fail when a check exits 0 but reports skipped tests");
                return ExitCode::SUCCESS;
            }
            other => {
                if let Some(p) = other.strip_prefix("--dag=") {
                    dag = PathBuf::from(p);
                } else {
                    eprintln!("{USAGE}\nerror: unrecognized arguments: {other}");
                    return ExitCode::from(2);
                }
            }
        }
    }
    let src = Source::repo();
    let dag_path = if dag.is_absolute() { dag } else { src.root().join(dag) };
    let result = std::fs::read_to_string(&dag_path)
        .map_err(|e| format!("{}: {e}", dag_path.display()))
        .and_then(|text| J::parse(&text))
        .and_then(|data| validate_dag_data(&data, &src, opts));
    match result {
        Ok(summary) => {
            println!("{}", summary.to_json().dumps_indent2(true));
            ExitCode::SUCCESS
        }
        Err(msg) => {
            eprintln!("ValueError: {msg}");
            ExitCode::from(1)
        }
    }
}
