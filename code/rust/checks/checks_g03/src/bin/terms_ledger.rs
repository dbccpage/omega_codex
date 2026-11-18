//! Print or check the shared terms ledger of the derivation DAG (see `checks_g03::terms_ledger`).
//!
//! Usage: terms_ledger [--write] [--check]
//! With no flag the Markdown is printed. `--write` writes `dag/terms_ledger.md` with LF line
//! endings; `--check` exits 1 when that file is missing or differs from a fresh generation.

use checks_g03::pyjson::J;
use checks_g03::source::Source;
use checks_g03::terms_ledger::{build_ledger, render};
use std::process::ExitCode;

const OUT: &str = "dag/terms_ledger.md";

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let write = args.iter().any(|a| a == "--write");
    let check = args.iter().any(|a| a == "--check");
    if let Some(bad) = args.iter().find(|a| *a != "--write" && *a != "--check") {
        eprintln!("usage: terms_ledger [--write] [--check]\nerror: unrecognized argument: {bad}");
        return ExitCode::from(2);
    }
    if write && check {
        eprintln!("usage: terms_ledger [--write] [--check]\nerror: pass at most one of --write or --check");
        return ExitCode::from(2);
    }
    let src = Source::repo();
    let load = |rel: &str| src.read_text(rel).and_then(|t| J::parse(&t));
    let dag_and_spine = match load("dag/derivation_dag.json")
        .and_then(|d| load("dag/codex_spine.json").map(|s| (d, s)))
    {
        Ok(pair) => pair,
        Err(e) => {
            eprintln!("terms_ledger: {e}");
            return ExitCode::FAILURE;
        }
    };
    let text = match build_ledger(&dag_and_spine.0, &dag_and_spine.1) {
        Ok(ledger) => render(&ledger).replace("\r\n", "\n"),
        Err(e) => {
            eprintln!("terms_ledger: {e}");
            return ExitCode::FAILURE;
        }
    };
    if check {
        let Ok(current) = src.read_text(OUT) else {
            eprintln!("terms_ledger: {OUT} is missing; run terms_ledger --write");
            return ExitCode::FAILURE;
        };
        if current.replace("\r\n", "\n") != text {
            eprintln!("terms_ledger: {OUT} is stale; run terms_ledger --write");
            return ExitCode::FAILURE;
        }
        println!("terms_ledger: {OUT} is current");
        return ExitCode::SUCCESS;
    }
    if write {
        if let Err(e) = std::fs::write(src.path(OUT), text.as_bytes()) {
            eprintln!("terms_ledger: {OUT}: {e}");
            return ExitCode::FAILURE;
        }
        println!("terms_ledger: wrote {OUT}");
        return ExitCode::SUCCESS;
    }
    print!("{text}");
    ExitCode::SUCCESS
}
