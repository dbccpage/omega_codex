use inquiry_boundary::blind_source::run_strong_comparison;
use std::process::ExitCode;

fn main() -> ExitCode {
    match run_strong_comparison() {
        Ok(report) => {
            println!("{report:#}");
            ExitCode::SUCCESS
        }
        Err(error) => {
            eprintln!("AST-06: {error}");
            ExitCode::FAILURE
        }
    }
}
