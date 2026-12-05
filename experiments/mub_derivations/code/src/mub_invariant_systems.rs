// SPDX-License-Identifier: Apache-2.0
use std::process::ExitCode;

fn main() -> ExitCode {
    let args: Vec<_> = std::env::args().skip(1).collect();
    let Some((job, rest)) = args.split_first() else {
        eprintln!("expected a MUB verification command");
        return ExitCode::FAILURE;
    };
    match omega_mub_math::cli::replay(job, rest) {
        Ok(Some(report)) => {
            println!("{report:#}");
            ExitCode::SUCCESS
        }
        Ok(None) => {
            eprintln!("unsupported standalone command: {job}");
            ExitCode::FAILURE
        }
        Err(error) => {
            eprintln!("{error}");
            ExitCode::FAILURE
        }
    }
}
