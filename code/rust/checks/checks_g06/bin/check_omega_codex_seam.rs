//! Runs the One Way of Seeing seam checks (S1..S8, B1..B3).
//!
//! Usage: check_omega_codex_seam [--report PATH]
//! Prints `{"ok": true, "checks": [...]}`; with `--report` also writes the full
//! JSON report (indent 2).  Exit 0 on success, 1 on a failed check, 2 on bad arguments.

use std::path::PathBuf;

const USAGE: &str = "usage: check_omega_codex_seam [-h] [--report REPORT]";

fn bad_args(msg: &str) -> ! {
    eprintln!("{USAGE}");
    eprintln!("check_omega_codex_seam: error: {msg}");
    std::process::exit(2);
}

fn main() {
    let mut report_path: Option<PathBuf> = None;
    let mut args = std::env::args().skip(1);
    while let Some(arg) = args.next() {
        if arg == "-h" || arg == "--help" {
            println!("{USAGE}");
            println!();
            println!("Independent verification of the One Way of Seeing seam (S1..S8, B1..B3).");
            println!();
            println!("options:");
            println!("  -h, --help       show this help message and exit");
            println!("  --report REPORT  Optional JSON report output path");
            return;
        } else if arg == "--report" {
            match args.next() {
                Some(p) => report_path = Some(PathBuf::from(p)),
                None => bad_args("argument --report: expected one argument"),
            }
        } else if let Some(p) = arg.strip_prefix("--report=") {
            report_path = Some(PathBuf::from(p));
        } else {
            bad_args(&format!("unrecognized arguments: {arg}"));
        }
    }

    let report = match checks_g06::omega_codex_seam::run_all() {
        Ok(r) => r,
        Err(e) => {
            eprintln!("{e}");
            std::process::exit(1);
        }
    };
    if let Some(path) = report_path {
        if let Some(parent) = path.parent() {
            if !parent.as_os_str().is_empty() {
                if let Err(e) = std::fs::create_dir_all(parent) {
                    eprintln!("{}: {e}", parent.display());
                    std::process::exit(1);
                }
            }
        }
        if let Err(e) = std::fs::write(&path, report.dumps(Some(2), false) + "\n") {
            eprintln!("{}: {e}", path.display());
            std::process::exit(1);
        }
    }
    let names: Vec<String> = report.as_obj().unwrap_or(&[]).iter().map(|(k, _)| k.clone()).collect();
    println!("{}", checks_g06::jobj! { "ok" => true, "checks" => names }.dumps(None, false));
}
