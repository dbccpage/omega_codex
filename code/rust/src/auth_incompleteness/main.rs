//! Replay the recovered Authorization-Incompleteness packet and the carrier-candidate gate, and
//! print one JSON report. Usage: auth_incompleteness_replay [--root DIR] [--formal-replay [TOOLCHAIN]]
//! Exit 0 when the packet verifies and the candidate record passes (non-strict); 1 otherwise.
//! AuthorityEffect: None.

use serde_json::json;
use std::path::PathBuf;
use tfqm_auth_incompleteness::{carrier_candidates as cc, replay_packet as rp};

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let mut root = PathBuf::from(".");
    let mut formal: Option<String> = None;
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--root" if i + 1 < args.len() => {
                root = PathBuf::from(&args[i + 1]);
                i += 1;
            }
            "--formal-replay" => {
                let next = args.get(i + 1).filter(|a| !a.starts_with("--"));
                formal = Some(next.cloned().unwrap_or_else(|| rp::DEFAULT_TOOLCHAIN.to_string()));
                i += usize::from(next.is_some());
            }
            other => {
                eprintln!("unknown argument {other}");
                std::process::exit(2);
            }
        }
        i += 1;
    }
    let packet = rp::verify(&root, formal.as_deref().map(|t| (t, "elan")), rp::DEFAULT_MANIFEST);
    let record_path = root.join(rp::map_path(cc::RECORD_RELATIVE));
    let candidates = std::fs::read(&record_path)
        .map_err(|e| e.to_string())
        .and_then(|b| serde_json::from_slice(&b).map_err(|e| e.to_string()))
        .and_then(|record| cc::validate_record(&record, &cc::default_exists(&root), false).map_err(|e| e.to_string()));
    let ok = packet["verification_status"] == "verified" && candidates.is_ok();
    let report = json!({
        "authority_effect": "None",
        "packet": packet,
        "carrier_candidates": match candidates {
            Ok(report) => report,
            Err(reason) => json!({"refused": reason}),
        },
    });
    println!("{}", serde_json::to_string_pretty(&report).expect("a JSON value serializes"));
    std::process::exit(if ok { 0 } else { 1 });
}
