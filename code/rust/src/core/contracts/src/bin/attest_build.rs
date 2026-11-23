//! Write `<binary>.attestation.v1.json` beside a built binary (EXE-03).
//!
//! Usage:
//!   attest_build --binary PATH --manifest PATH --profile release|debug
//!                [--target TRIPLE] [--features a,b]
//!
//! `rustc -vV` is read from `$RUSTC` or `rustc`. The target defaults to the
//! `host:` line of that output. AuthorityEffect: None.

use engine_contracts::build_attestation::{sidecar_path, write_sidecar};
use std::path::PathBuf;
use std::process::{Command, ExitCode};

fn main() -> ExitCode {
    match run() {
        Ok(line) => {
            println!("{line}");
            ExitCode::SUCCESS
        }
        Err(message) => {
            eprintln!("attest_build: {message}");
            ExitCode::from(2)
        }
    }
}

fn run() -> Result<String, String> {
    let mut args = std::env::args().skip(1);
    let (mut binary, mut manifest, mut profile, mut target, mut features) =
        (None, None, None, None, Vec::new());
    while let Some(flag) = args.next() {
        let mut value = || args.next().ok_or_else(|| format!("{flag} needs a value"));
        match flag.as_str() {
            "--binary" => binary = Some(PathBuf::from(value()?)),
            "--manifest" => manifest = Some(PathBuf::from(value()?)),
            "--profile" => profile = Some(value()?),
            "--target" => target = Some(value()?),
            "--features" => {
                features = value()?
                    .split(',')
                    .filter(|f| !f.is_empty())
                    .map(str::to_owned)
                    .collect()
            }
            other => return Err(format!("unknown flag {other}")),
        }
    }
    let binary = binary.ok_or("--binary is required")?;
    let manifest = manifest.ok_or("--manifest is required")?;
    let profile = profile.ok_or("--profile is required")?;
    if profile != "release" && profile != "debug" {
        return Err("--profile is release or debug".into());
    }
    let rustc = std::env::var("RUSTC").unwrap_or_else(|_| "rustc".into());
    let output = Command::new(&rustc)
        .arg("-vV")
        .output()
        .map_err(|e| format!("{rustc} -vV: {e}"))?;
    if !output.status.success() {
        return Err(format!("{rustc} -vV exited {}", output.status));
    }
    let rustc_vv = String::from_utf8(output.stdout).map_err(|_| "rustc -vV is not UTF-8")?;
    let target = match target {
        Some(t) => t,
        None => rustc_vv
            .lines()
            .find_map(|l| l.strip_prefix("host: "))
            .map(str::to_owned)
            .ok_or("rustc -vV has no host line; pass --target")?,
    };
    let attestation = write_sidecar(&binary, &manifest, &rustc_vv, &target, features, &profile)?;
    Ok(format!(
        "{} {}",
        sidecar_path(&binary).display(),
        attestation.executable_sha256
    ))
}
