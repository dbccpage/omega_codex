//! Command line of the least-action replay harness; see the library documentation.
//!
//! AuthorityEffect: None. Exit status 0 when every requested check passed, 1 when any refusal was
//! found (each is printed on standard error as a typed message), 2 for a command-line error.

use least_action_replay::{closing_message, parse_options, run, Failure, Options, USAGE};
use std::process::ExitCode;

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    if args.iter().any(|a| a == "--help" || a == "-h") {
        println!("{USAGE}");
        return ExitCode::SUCCESS;
    }
    let options = match parse_options(args) {
        Ok(options) => options,
        Err(error) => {
            eprintln!("{error}\n{USAGE}");
            return ExitCode::from(2);
        }
    };
    match run(&options) {
        Ok(lines) => {
            lines.iter().for_each(|line| println!("{line}"));
            ExitCode::SUCCESS
        }
        Err(failure) => report(&options, &failure),
    }
}

fn report(options: &Options, failure: &Failure) -> ExitCode {
    failure.summary.iter().for_each(|line| println!("{line}"));
    failure.errors.iter().for_each(|error| eprintln!("refused: {error}"));
    eprintln!("{}", closing_message(options, failure));
    ExitCode::from(1)
}
