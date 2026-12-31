//! Stdin adapter for the existing run projector.
//! AuthorityEffect: None. This binary does not add a projector.
//!
//! Request: {"history": object, "context": object, "source_reference": string}
//! Response: project_run_reports JSON, or exit 2.

use serde_json::Value;
use std::io::{self, Read};

fn main() {
    let mut raw = String::new();
    io::stdin().read_to_string(&mut raw).expect("stdin");
    let request: Value = serde_json::from_str(&raw).expect("request json");
    let source_reference = request["source_reference"].as_str().unwrap_or("");
    match w015_gate_eval::run_reporting::project_run_reports(
        &request["history"],
        &request["context"],
        source_reference,
    ) {
        Ok(value) => println!("{value}"),
        Err(err) => {
            eprintln!("{err}");
            std::process::exit(2);
        }
    }
}
