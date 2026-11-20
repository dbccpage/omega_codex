//! Check the conditional Lean proofs and the Rust inquiry fixtures separately.

use sha2::{Digest, Sha256};
use std::{
    collections::{BTreeMap, BTreeSet},
    env,
    error::Error,
    fs::{self, File},
    io,
    path::{Path, PathBuf},
    process::{self, Command, ExitCode, Stdio},
    thread,
    time::{Duration, Instant, SystemTime, UNIX_EPOCH},
};

const TOOLCHAIN: &str = "+leanprover/lean4:v4.33.0";
const PROOF: &str = "lean4/CognitiveWarfare/Source/InquiryBoundary.lean";
const CORE: &str = "lean4/CognitiveWarfare/Source/InstitutionsCore.lean";
const MANIFEST: &str = "code/rust/src/cognitive_warfare/Cargo.toml";
const SOURCES: [&str; 8] = [
    PROOF,
    CORE,
    MANIFEST,
    "code/rust/Cargo.toml",
    "code/rust/Cargo.lock",
    "code/rust/src/cognitive_warfare/src/lib.rs",
    "code/rust/src/cognitive_warfare/tests/inquiry_boundary.rs",
    "code/rust/src/cognitive_warfare/src/bin/replay_inquiry_boundary.rs",
];
const THEOREMS: [&str; 8] = [
    "old_questions_ignore_second",
    "second_not_old_definable",
    "expanded_second",
    "current_recoverable_future_not",
    "postprocess_cannot_repair_collision",
    "calibration_does_not_force_transfer",
    "no_mandate_no_authorization",
    "present_can_be_invalid",
];
const ALLOWED_AXIOMS: [&str; 2] = ["propext", "Quot.sound"];
const TRUSTED_SHORTCUTS: [&str; 4] = ["sorry", "admit", "axiom", "native_decide"];
const TIMEOUT: Duration = Duration::from_secs(120);

struct Scratch {
    parent: PathBuf,
    path: PathBuf,
}

impl Scratch {
    fn create() -> io::Result<Self> {
        let parent = env::temp_dir().canonicalize()?;
        let stamp = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .unwrap_or_default()
            .as_nanos();
        let path = parent.join(format!("inquiry_boundary_{}_{}", process::id(), stamp));
        fs::create_dir(&path)?;
        Ok(Self { parent, path })
    }
}

impl Drop for Scratch {
    fn drop(&mut self) {
        if let Ok(resolved) = self.path.canonicalize() {
            if resolved == self.path && resolved.parent() == Some(self.parent.as_path()) {
                let _ = fs::remove_dir_all(resolved);
            }
        }
    }
}

fn execute(command: &mut Command, root: &Path, scratch: &Path) -> Result<String, Box<dyn Error>> {
    let stdout = scratch.join("stdout");
    let stderr = scratch.join("stderr");
    // Write to temporary files so a command cannot block on a full output pipe.
    let mut child = command
        .current_dir(root)
        .stdin(Stdio::null())
        .stdout(File::create(&stdout)?)
        .stderr(File::create(&stderr)?)
        .spawn()?;
    let start = Instant::now();
    let status = loop {
        if let Some(status) = child.try_wait()? {
            break status;
        }
        if start.elapsed() >= TIMEOUT {
            let _ = child.kill();
            let _ = child.wait();
            return Err(
                format!("{command:?} timed out after {} seconds", TIMEOUT.as_secs()).into(),
            );
        }
        thread::sleep(Duration::from_millis(10));
    };
    let output = fs::read_to_string(stdout)? + &fs::read_to_string(stderr)?;
    if !status.success() {
        return Err(format!("{command:?} exited with {status}\n{output}").into());
    }
    Ok(output.replace("\r\n", "\n"))
}

fn words(source: &str) -> impl Iterator<Item = &str> {
    source
        .split(|c: char| !(c.is_alphanumeric() || c == '_'))
        .filter(|word| !word.is_empty())
}

fn check_source(source: &str) -> Result<(), Box<dyn Error>> {
    let declared: BTreeSet<_> = source
        .lines()
        .filter_map(|line| line.trim_start().strip_prefix("theorem"))
        .filter(|tail| tail.starts_with(char::is_whitespace))
        .filter_map(|tail| words(tail).next())
        .collect();
    if declared != BTreeSet::from(THEOREMS)
        || words(source).any(|word| TRUSTED_SHORTCUTS.contains(&word))
    {
        return Err("unexpected declaration or trusted shortcut in review proof".into());
    }
    Ok(())
}

fn axiom_census(output: &str) -> Result<BTreeMap<&str, Vec<&str>>, Box<dyn Error>> {
    let mut census = BTreeMap::new();
    for line in output.lines() {
        let Some(entry) = line.trim().strip_prefix("'InquiryBoundary.") else {
            continue;
        };
        let (name, result) = entry
            .split_once("' ")
            .ok_or("malformed axiom census line")?;
        let axioms: Vec<_> = if result == "does not depend on any axioms" {
            Vec::new()
        } else {
            result
                .strip_prefix("depends on axioms: [")
                .and_then(|list| list.strip_suffix(']'))
                .ok_or("malformed axiom list")?
                .split(',')
                .map(str::trim)
                .collect()
        };
        if !THEOREMS.contains(&name)
            || axioms.iter().any(|axiom| !ALLOWED_AXIOMS.contains(axiom))
            || census.insert(name, axioms).is_some()
        {
            return Err(format!("unexpected declaration or axiom in: {line}").into());
        }
    }
    if census.len() != THEOREMS.len() {
        return Err("missing theorem in the axiom census".into());
    }
    Ok(census)
}

fn run() -> Result<(), Box<dyn Error>> {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../../..")
        .canonicalize()?;
    check_source(&fs::read_to_string(root.join(PROOF))?)?;
    let scratch = Scratch::create()?;
    execute(
        Command::new("lean")
            .args([TOOLCHAIN, "-o"])
            .arg({ let o = scratch.path.join("CognitiveWarfare/Source/InstitutionsCore.olean"); fs::create_dir_all(o.parent().unwrap())?; o })
            .arg(CORE),
        &root,
        &scratch.path,
    )?;
    let output = execute(
        Command::new("lean")
            .args([TOOLCHAIN, PROOF])
            .env("LEAN_PATH", &scratch.path),
        &root,
        &scratch.path,
    )?;
    let census = axiom_census(&output)?;
    let rust_tests = execute(
        Command::new("cargo").args([
            "test",
            "--locked",
            "--manifest-path",
            MANIFEST,
            "--test",
            "inquiry_boundary",
        ]),
        &root,
        &scratch.path,
    )?;
    let toolchain = execute(
        Command::new("lean").args([TOOLCHAIN, "--version"]),
        &root,
        &scratch.path,
    )?;
    let mut sha256 = BTreeMap::new();
    for path in SOURCES {
        sha256.insert(
            path,
            format!("{:x}", Sha256::digest(fs::read(root.join(path))?)),
        );
    }
    let report = serde_json::json!({
        "toolchain": toolchain.trim(),
        "axioms": census,
        "rust_tests": rust_tests,
        "sha256": sha256,
        "scope": "Conditional Lean proofs and finite Rust fixtures checked separately.",
    });
    println!("{}", serde_json::to_string_pretty(&report)?);
    Ok(())
}

fn main() -> ExitCode {
    if let Err(error) = run() {
        eprintln!("{error}");
        return ExitCode::FAILURE;
    }
    ExitCode::SUCCESS
}
