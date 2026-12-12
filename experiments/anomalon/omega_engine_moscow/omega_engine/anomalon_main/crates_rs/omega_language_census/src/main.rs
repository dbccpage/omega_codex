//! `omega_language_census count | check --base REF | tighten`.
//! AuthorityEffect: None.

use omega_language_census::{census, check, render, take, Manifest, MANIFEST_PATH};
use std::path::PathBuf;
use std::process::ExitCode;

const USAGE: &str = "usage: omega_language_census [--repo-root DIR] [--manifest REL] (count | check --base REF | tighten)";

fn main() -> ExitCode {
    match run(std::env::args().skip(1).collect()) {
        Ok(code) => code,
        Err(message) => {
            eprintln!("omega_language_census: {message}");
            ExitCode::from(2)
        }
    }
}

fn run(args: Vec<String>) -> Result<ExitCode, String> {
    let mut root = PathBuf::from(".");
    let mut rel = MANIFEST_PATH.to_string();
    let mut base: Option<String> = None;
    let mut command: Option<String> = None;
    let mut it = args.into_iter();
    while let Some(arg) = it.next() {
        match arg.as_str() {
            "--repo-root" => root = PathBuf::from(it.next().ok_or(USAGE)?),
            "--manifest" => rel = it.next().ok_or(USAGE)?,
            "--base" => base = Some(it.next().ok_or(USAGE)?),
            "count" | "check" | "tighten" if command.is_none() => command = Some(arg),
            _ => return Err(USAGE.into()),
        }
    }
    let path = root.join(&rel);
    let text = std::fs::read_to_string(&path).map_err(|e| format!("{}: {e}", path.display()))?;
    let mut manifest = Manifest::parse(&text).map_err(|e| e.to_string())?;
    let counted = take(&root, &manifest)?;
    match command.as_deref() {
        Some("count") => {
            print!("{}", render(&counted, &manifest));
            Ok(ExitCode::SUCCESS)
        }
        Some("check") => {
            let base = base.ok_or("check needs --base REF")?;
            let at_base = census::manifest_at(&root, &base, &rel)?;
            print!("{}", render(&counted, &manifest));
            if at_base.is_none() {
                println!("base {base} has no manifest: budget and exclusions are introduced here");
            }
            let findings = check(&counted, &manifest, at_base.as_ref());
            for finding in &findings {
                println!("FAIL {finding}");
            }
            println!("language-census: {}", if findings.is_empty() { "PASS" } else { "FAIL" });
            Ok(if findings.is_empty() { ExitCode::SUCCESS } else { ExitCode::from(1) })
        }
        Some("tighten") => {
            let live = counted.get(omega_language_census::manifest::LIVE, omega_language_census::Language::Python).lines;
            if live > manifest.budget.python_live_max {
                return Err(format!(
                    "live Python {live} is over the budget {}; tighten only lowers it",
                    manifest.budget.python_live_max
                ));
            }
            manifest.budget.python_live_max = live;
            let mut out = serde_json::to_string_pretty(&manifest).map_err(|e| e.to_string())?;
            out.push('\n');
            std::fs::write(&path, out).map_err(|e| format!("{}: {e}", path.display()))?;
            println!("python_live_max = {live}");
            Ok(ExitCode::SUCCESS)
        }
        _ => Err(USAGE.into()),
    }
}
