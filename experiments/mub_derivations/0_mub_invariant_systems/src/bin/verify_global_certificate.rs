// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Invariant Systems
// Ported to Rust from the Apache-2.0 Python `verify_global_certificate.py` (modified per Apache-2.0 License section 4(b)).
//! Independent Rust verification of the MUB(6) global-wall PSD certificate.
//! Loads (never rebuilds) Q + the PSD witness from an evidence directory and
//! checks [A] well-formedness, [B] the identity, and [C] PSD, proving
//! `max_{|v|=1} f(v) <= W = (88+3*sqrt6)/100`.
//!
//! Usage: `verify_global_certificate --evidence-dir <dir>`

use std::path::PathBuf;

use mub::artifact_manifest::{
    verify_global_certificate_from_manifest, GlobalCertificateReplayError,
};

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let evdir = match args.iter().position(|a| a == "--evidence-dir") {
        Some(i) if i + 1 < args.len() => PathBuf::from(&args[i + 1]),
        _ => {
            eprintln!("usage: verify_global_certificate --evidence-dir <dir>");
            std::process::exit(2);
        }
    };
    eprintln!("== MUB6 global-wall certificate: INDEPENDENT Rust verification ==");
    eprintln!(
        "   Q is LOADED, never rebuilt. evidence dir: {}",
        evdir.display()
    );
    let crate_root = evdir.parent().and_then(|p| p.parent()).map(PathBuf::from);
    let crate_root = match crate_root {
        Some(root) => root,
        None => {
            eprintln!(
                "VERIFICATION FAILED: evidence dir must be <crate-root>/public-export/evidence"
            );
            std::process::exit(2);
        }
    };
    match verify_global_certificate_from_manifest(&crate_root) {
        Ok(v) => {
            println!(
                "[A] PASS  well-formed Q: {} upper-triangle entries",
                v.q_entries
            );
            println!(
                "[B] PASS  identity ztilde^T Q ztilde = G_hom|v|^4: {} bidegree-(4,4) coefficients matched",
                v.identity_monomials
            );
            println!(
                "[C] PASS  PSD: kernel killed, S strictly diagonally dominant, det[W|K] != 0 mod p={}",
                v.det_prime
            );
            println!("== VERDICT: ALL CHECKS PASS ==");
            println!("   hence max_|v|=1 f(v) <= W = (88+3*sqrt6)/100");
        }
        Err(GlobalCertificateReplayError::MissingArtifacts(missing)) => {
            eprintln!("VERIFICATION TARGET NOT READY: missing exact replay artifacts");
            for item in missing {
                eprintln!("  - {item}");
            }
            eprintln!("PROOF OBLIGATION: provide the loaded Q and PSD witness artifacts, then rerun this target.");
            std::process::exit(3);
        }
        Err(e) => {
            eprintln!("VERIFICATION FAILED: {e}");
            std::process::exit(1);
        }
    }
}
