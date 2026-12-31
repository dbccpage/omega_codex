//! Stdin adapter for the existing intergate evaluator.
//! AuthorityEffect: None. This binary does not add a predicate.

use serde_json::Value;
use std::io::{self, Read};

fn main() {
    let mut raw = String::new();
    io::stdin().read_to_string(&mut raw).expect("stdin");
    let request: Value = serde_json::from_str(&raw).expect("request json");
    let gate_id = request["gate_id"].as_str().expect("gate_id");
    let history = match request.get("history_edges") {
        Some(Value::Array(items)) => items
            .iter()
            .map(|item| item.as_str().expect("history edge").to_owned())
            .collect::<Vec<_>>(),
        _ => Vec::new(),
    };
    match w015_gate_eval::intergates::evaluate(gate_id, &request["payload"], &history) {
        Ok(value) => println!("{value}"),
        Err(err) => {
            eprintln!("{err:?}");
            std::process::exit(2);
        }
    }
}
