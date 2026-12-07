//! Replay the source-bound QOne laws using the pinned source closure or a supplied 19L57G1 checkout.
use codex_check_common::repo_root;
use sha2::{Digest, Sha256};
use std::fs;
use std::path::PathBuf;
use std::process::{Command, Output};

const PIN: &str = "217130a61a1c591d42f746f7508ffa27b6f7b03b";
const BASELINE_PIN: &str = "10f3346a481c132021f9f1745357cba772fbfb43";

fn checked(output: Output) -> Result<Vec<u8>, String> {
    if output.status.success() {
        return Ok(output.stdout);
    }
    Err(format!(
        "{}\n{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    ))
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let checkout = std::env::args_os().nth(1);
    let root = repo_root();
    let manifest = root.join("dag/derivations/integration/grade2_agent4/receiver_sources.tsv");
    let temp = std::env::temp_dir().join(format!("omega-grade2-receiver-{}", std::process::id()));
    fs::create_dir(&temp)?;
    struct Cleanup(PathBuf);
    impl Drop for Cleanup {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }
    let _cleanup = Cleanup(temp.clone());
    for line in fs::read_to_string(manifest)?.lines() {
        let (module, sha) = line.split_once('\t').ok_or("malformed module digest")?;
        let rel = PathBuf::from(module.replace(".", "/")).with_extension("lean");
        let tree = if module.starts_with("Derivation.") {
            "lean4"
        } else {
            "research/natural_sections/lean"
        };
        let bytes = if let Some(checkout) = &checkout {
            checked(
                Command::new("git")
                    .arg("-C")
                    .arg(checkout)
                    .args(["show", &format!("{PIN}:{tree}/{}", rel.display())])
                    .output()?,
            )?
        } else {
            if module.starts_with("Derivation.") {
                let git_rel = format!(
                    "{BASELINE_PIN}:atlas/papers/000_genesis/003_u1_genesis/lean4/{}",
                    rel.to_string_lossy().replace('\\', "/")
                );
                checked(
                    Command::new("git")
                        .arg("-C")
                        .arg(&root)
                        .args(["show", &git_rel])
                        .output()?,
                )?
            } else {
                let file_name = rel.file_name().ok_or("missing NaturalSections file name")?;
                fs::read(root.join("fm/lean/Archive").join(file_name))?
            }
        };
        if format!("{:x}", Sha256::digest(&bytes)) != sha {
            return Err(format!("source digest mismatch: {module}").into());
        }
        let path = temp.join(&rel);
        fs::create_dir_all(path.parent().unwrap())?;
        fs::write(path, bytes)?;
        checked(
            Command::new("lean")
                .current_dir(&temp)
                .env("LEAN_PATH", &temp)
                .arg("-o")
                .arg(rel.with_extension("olean"))
                .arg(rel)
                .output()?,
        )?;
    }
    let proof = root.join("fm/lean/ProofChecks/Reasoning/GradeTwo/ReceiverReplay.lean");
    let output = checked(
        Command::new("lean")
            .env("LEAN_PATH", &temp)
            .arg(proof)
            .output()?,
    )?;
    let report = String::from_utf8(output)?;
    for name in ["receiver", "classical_balance"] {
        let expected = format!(
            "'Reasoning.GradeTwo.ReceiverReplay.{name}' depends on axioms: [propext, Quot.sound]"
        );
        if !report.lines().any(|l| l == expected) {
            return Err(format!("unexpected axiom census for {name}").into());
        }
    }
    print!("{report}");
    Ok(())
}
