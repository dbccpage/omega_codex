//! Print or check the "next owed" frontier of the derivation DAG (see `checks_g03::next_owed`).
//!
//! Usage: next_owed [--write] [--check]
//! With no flag the Markdown is printed. `--write` rewrites `dag/next_owed.md`; `--check`
//! exits 1 when that file differs from a fresh generation.

use checks_g03::next_owed::{frontier, render};
use checks_g03::pyjson::J;
use checks_g03::source::Source;
use std::process::ExitCode;

const OUT: &str = "dag/next_owed.md";

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let write = args.iter().any(|a| a == "--write");
    let check = args.iter().any(|a| a == "--check");
    if let Some(bad) = args.iter().find(|a| *a != "--write" && *a != "--check") {
        eprintln!("usage: next_owed [--write] [--check]\nerror: unrecognized argument: {bad}");
        return ExitCode::from(2);
    }
    let src = Source::repo();
    let load = |rel: &str| src.read_text(rel).and_then(|t| J::parse(&t));
    let text = match load("dag/derivation_dag.json")
        .and_then(|d| load("dag/codex_spine.json").map(|s| (d, s)))
        .and_then(|(d, s)| frontier(&d, &s))
    {
        Ok(f) => render(&f),
        Err(e) => {
            eprintln!("next_owed: {e}");
            return ExitCode::FAILURE;
        }
    };
    if check {
        let current = src.read_text(OUT).unwrap_or_default();
        if current.replace("\r\n", "\n") != text {
            eprintln!("next_owed: {OUT} is stale; run next_owed --write");
            return ExitCode::FAILURE;
        }
        println!("next_owed: {OUT} is current");
        return ExitCode::SUCCESS;
    }
    if write {
        if let Err(e) = std::fs::write(src.path(OUT), &text) {
            eprintln!("next_owed: {OUT}: {e}");
            return ExitCode::FAILURE;
        }
        println!("next_owed: wrote {OUT}");
        return ExitCode::SUCCESS;
    }
    print!("{text}");
    ExitCode::SUCCESS
}
