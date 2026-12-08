//! `alpha` — the command-line interface to the Alpha Engine.
//!
//! Subcommands:
//!   run                  Emit the demonstration receipt (JSON).
//!   verify               Byte-check the Rust receipt against the committed
//!                        Python receipt (AE-INDEP cross-check).
//!   propose [opts] TEXT  Drive a proposal through propose→evaluate→license→
//!                        refuse→replay and print the transcript.
//!   serve [ADDR]         (feature "web") Serve the demo web page.
//!
//! propose options:
//!   --reading L|F        Genesis reading (default L).
//!   --proposer mock|api  Proposal device (default mock; api needs feature).
//!   --license NAME       Name an authority that licenses an in-grammar delta.

use alpha_engine::pipeline::run_proposal;
use alpha_engine::proposer::{MockProposer, Proposer};
use alpha_engine::receipt::demonstration;
use alpha_engine::PYTHON_RECEIPT;

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let code = match args.first().map(String::as_str) {
        Some("run") => cmd_run(),
        Some("verify") => cmd_verify(),
        Some("propose") => cmd_propose(&args[1..]),
        Some("serve") => cmd_serve(&args[1..]),
        Some("help") | Some("--help") | Some("-h") | None => {
            print_help();
            0
        }
        Some(other) => {
            eprintln!("unknown command: {other}\n");
            print_help();
            2
        }
    };
    std::process::exit(code);
}

fn cmd_run() -> i32 {
    match demonstration() {
        Ok(j) => {
            print!("{}", j.to_python_json());
            0
        }
        Err(e) => {
            eprintln!("run failed: {e}");
            1
        }
    }
}

fn cmd_verify() -> i32 {
    let rust = match demonstration() {
        Ok(j) => j.to_python_json(),
        Err(e) => {
            eprintln!("verify failed to build receipt: {e}");
            return 1;
        }
    };
    // LF-normalized: the committed file may be CRLF on disk; verify.py compares
    // the same way. The claim is content equality, not platform line endings.
    let python = PYTHON_RECEIPT.replace("\r\n", "\n");
    if rust == python {
        println!("MATCH: Rust receipt equals the committed Python receipt (LF-normalized).");
        0
    } else {
        eprintln!("MISMATCH: Rust receipt differs from the committed Python receipt.");
        eprintln!("--- first differing region ---");
        report_first_diff(&rust, &python);
        1
    }
}

fn report_first_diff(a: &str, b: &str) {
    let ab: Vec<&str> = a.lines().collect();
    let bb: Vec<&str> = b.lines().collect();
    let n = ab.len().max(bb.len());
    for i in 0..n {
        let la = ab.get(i).copied().unwrap_or("<none>");
        let lb = bb.get(i).copied().unwrap_or("<none>");
        if la != lb {
            eprintln!("line {}: rust    | {la}", i + 1);
            eprintln!("line {}: python  | {lb}", i + 1);
            return;
        }
    }
}

fn cmd_propose(args: &[String]) -> i32 {
    let mut reading = "L".to_string();
    let mut proposer = "mock".to_string();
    let mut license: Option<String> = None;
    let mut text_parts: Vec<String> = Vec::new();
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--reading" => {
                i += 1;
                reading = args.get(i).cloned().unwrap_or_else(|| "L".into());
            }
            "--proposer" => {
                i += 1;
                proposer = args.get(i).cloned().unwrap_or_else(|| "mock".into());
            }
            "--license" => {
                i += 1;
                license = args.get(i).cloned();
            }
            other => text_parts.push(other.to_string()),
        }
        i += 1;
    }
    let prompt = text_parts.join(" ");
    if prompt.is_empty() {
        eprintln!("propose needs some prompt text");
        return 2;
    }

    let device: Box<dyn Proposer> = match proposer.as_str() {
        "mock" => Box::new(MockProposer),
        "api" => {
            #[cfg(feature = "real_api")]
            {
                match build_api_proposer() {
                    Ok(p) => Box::new(p),
                    Err(e) => {
                        eprintln!("api proposer unavailable: {e}");
                        return 1;
                    }
                }
            }
            #[cfg(not(feature = "real_api"))]
            {
                eprintln!("the 'api' proposer needs a build with --features real_api");
                return 2;
            }
        }
        other => {
            eprintln!("unknown proposer: {other}");
            return 2;
        }
    };

    let raw = device.propose(&prompt);
    match run_proposal(&reading, &device.name(), &raw, license.as_deref()) {
        Ok(j) => {
            print!("{}", j.to_python_json());
            0
        }
        Err(e) => {
            eprintln!("propose failed: {e}");
            1
        }
    }
}

#[cfg(feature = "real_api")]
fn build_api_proposer() -> Result<alpha_engine::proposer::ApiProposer, String> {
    let model = std::env::var("ALPHA_MODEL").unwrap_or_else(|_| "openai/gpt-4o-mini".to_string());
    let env_file = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join(".env");
    Ok(alpha_engine::proposer::ApiProposer {
        model,
        env_file: env_file.is_file().then_some(env_file),
    })
}

#[cfg(feature = "web")]
fn cmd_serve(args: &[String]) -> i32 {
    let addr = args.first().cloned().unwrap_or_else(|| "127.0.0.1:8787".into());
    match alpha_engine::web::serve(&addr) {
        Ok(()) => 0,
        Err(e) => {
            eprintln!("serve failed: {e}");
            1
        }
    }
}

#[cfg(not(feature = "web"))]
fn cmd_serve(_args: &[String]) -> i32 {
    eprintln!("the 'serve' command needs a build with --features web");
    2
}

fn print_help() {
    println!(
        "alpha — the Alpha Engine harness (AuthorityEffect: None)\n\n\
         USAGE:\n  \
         alpha run                         emit the demonstration receipt\n  \
         alpha verify                      cross-check the receipt vs the Python one\n  \
         alpha propose [opts] TEXT         run a proposal through the phases\n  \
         alpha serve [ADDR]                serve the web demo (feature: web)\n\n\
         PROPOSE OPTIONS:\n  \
         --reading L|F      genesis reading (default L)\n  \
         --proposer mock|api  proposal device (default mock; api needs feature real_api)\n  \
         --license NAME     name an authority to license an in-grammar delta\n\n\
         The engine will not change a regime on a proposal, break a tie, write\n\
         CERTIFIED on model output, or apply a delta without a named license."
    );
}
