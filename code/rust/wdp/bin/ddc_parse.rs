//! Standalone Native CLI Binary for DDC Tape Parsing & Verification.
//!
//! Usage:
//!   ddc_parse --tape <path/to/ddc.jsonl> [--output <receipt.json>]
//!   cat ddc.jsonl | ddc_parse --stdin [--output <receipt.json>]
//!
//! AuthorityEffect: None.

use std::env;
use std::fs;
use std::io::{self, Read};
use std::path::PathBuf;
use std::process::ExitCode;

use engine_wdp::ddc::parser::DdcTapeParser;

fn flag(args: &[String], name: &str) -> Option<PathBuf> {
    args.windows(2)
        .find(|pair| pair[0] == name)
        .map(|pair| PathBuf::from(&pair[1]))
}

fn has_flag(args: &[String], name: &str) -> bool {
    args.iter().any(|arg| arg == name)
}

fn print_usage() {
    eprintln!(
        "ddc_parse: Sovereign Rust DDC Tape Parser & Contractivity Certifier\n\
         AuthorityEffect: None\n\n\
         Usage:\n\
           ddc_parse --tape <PATH> [--output <RECEIPT_PATH>]\n\
           ddc_parse --stdin [--output <RECEIPT_PATH>]\n"
    );
}

fn read_tape_input(args: &[String]) -> Result<String, ExitCode> {
    if has_flag(args, "--stdin") {
        let mut buffer = String::new();
        if let Err(e) = io::stdin().read_to_string(&mut buffer) {
            eprintln!("Error reading stdin: {e}");
            return Err(ExitCode::from(2));
        }
        Ok(buffer)
    } else if let Some(tape_path) = flag(args, "--tape") {
        match fs::read_to_string(&tape_path) {
            Ok(c) => Ok(c),
            Err(e) => {
                eprintln!("Error reading tape file '{}': {e}", tape_path.display());
                Err(ExitCode::from(2))
            }
        }
    } else {
        print_usage();
        Err(ExitCode::from(1))
    }
}

fn emit_receipt_json(json_str: &str, output_path: Option<PathBuf>) -> Result<(), ExitCode> {
    if let Some(out_p) = output_path {
        if let Err(e) = fs::write(&out_p, json_str) {
            eprintln!("Error writing receipt to '{}': {e}", out_p.display());
            return Err(ExitCode::from(2));
        }
    } else {
        println!("{json_str}");
    }
    Ok(())
}

fn main() -> ExitCode {
    let args: Vec<String> = env::args().collect();
    if args.len() < 2 || has_flag(&args, "--help") || has_flag(&args, "-h") {
        print_usage();
        return ExitCode::from(1);
    }

    let output_path = flag(&args, "--output");
    let content = match read_tape_input(&args) {
        Ok(c) => c,
        Err(code) => return code,
    };

    match DdcTapeParser::parse_jsonl(&content) {
        Ok(receipt) => {
            let Ok(json_str) = serde_json::to_string_pretty(&receipt) else {
                eprintln!("Error serializing receipt");
                return ExitCode::from(2);
            };
            if let Err(code) = emit_receipt_json(&json_str, output_path) {
                return code;
            }
            if receipt.ddc_laws_valid && receipt.hash_chain_valid {
                ExitCode::SUCCESS
            } else {
                ExitCode::from(3)
            }
        }
        Err(refusal) => {
            let refusal_json = serde_json::json!({
                "status": "REFUSAL",
                "code": refusal.code,
                "message": refusal.message,
                "locus": refusal.locus,
                "authority_effect": "None"
            });
            eprintln!("{}", serde_json::to_string_pretty(&refusal_json).unwrap());
            ExitCode::from(4)
        }
    }
}
