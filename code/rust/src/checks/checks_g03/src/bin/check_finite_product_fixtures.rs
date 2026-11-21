//! Replay the published finite product fixtures through their original Cargo targets.
// The product gate and this registration use the same TSV translator.
#[allow(dead_code, reason = "the product also exports an independent endpoint oracle")]
#[path = "../../../../atpu/atpu_c5/src/circuit.rs"]
mod circuit;

use codex_check_common::{repo_root, sha256_hex};
use std::{env, path::Path, process::Command};

fn replay(
    root: &Path,
    package: &str,
    target: &str,
    case: &str,
    ignored: bool,
) -> Result<(), String> {
    let mut cmd = Command::new(env::var_os("CARGO").unwrap_or_else(|| "cargo".into()));
    cmd.current_dir(root)
        .env_remove("OMEGA_S4_REVIEW_RECORD_RECEIPTS")
        .args([
            "test",
            "--locked",
            "--offline",
            "--manifest-path",
            "code/rust/Cargo.toml",
            "-p",
            package,
            "--test",
            target,
            case,
            "--",
            "--exact",
            "--format",
            "pretty",
            "--color",
            "never",
        ]);
    if ignored {
        cmd.arg("--ignored");
    }
    let result = cmd.output().map_err(|err| format!("{case}: {err}"))?;
    let stdout = String::from_utf8_lossy(&result.stdout);
    let expected = format!("test {case} ... ok");
    if !result.status.success() || !stdout.lines().any(|line| line == expected) {
        return Err(format!(
            "{package}/{target}/{case}: {}\n{stdout}{}",
            result.status,
            String::from_utf8_lossy(&result.stderr)
        ));
    }
    println!("{package}/{target}/{case} passed");
    Ok(())
}

fn main() -> Result<(), String> {
    let root = repo_root();
    // The resource tests use the configured limits. Pin their numeric values and
    // the public programs that observed them to the same inputs as this replay.
    let manifest = std::fs::read_to_string(
        root.join("dag/derivations/integration/agent3_grade_one/finite_product_fixtures.sha256"),
    )
    .map_err(|err| err.to_string())?;
    if manifest.is_empty() {
        return Err("empty fixture source manifest".into());
    }
    for line in manifest.lines() {
        let (expected, path) = line
            .split_once("  ")
            .ok_or("invalid fixture digest entry")?;
        let source =
            std::fs::read_to_string(root.join(path)).map_err(|err| format!("{path}: {err}"))?;
        if sha256_hex(source.replace("\r\n", "\n").as_bytes()) != expected {
            return Err(format!(
                "fixture source differs from its recorded digest: {path}"
            ));
        }
    }
    let proof = std::fs::read_to_string(root.join("lean4/Reasoning/FiniteProductObligations.lean"))
        .map_err(|err| err.to_string())?
        .replace("\r\n", "\n");
    let generated = circuit::lean_network(circuit::NETLIST)?;
    if !proof.contains(&format!("\n{generated}\ntheorem netlist_matches ")) {
        return Err("registered Lean definition differs from the TSV translation".into());
    }
    for (target, case) in [
        ("semantics", "exhaustive_independent_set_oracle"),
        ("resources", "bounded_join_stops_during_construction"),
        (
            "resources",
            "cumulative_rows_json_nodes_and_output_bytes_are_bounded",
        ),
        (
            "review_regressions",
            "inferred_shared_record_types_cannot_bypass_schema_limits",
        ),
    ] {
        replay(&root, "omega_autop_s2", target, case, false)?;
    }
    replay(
        &root,
        "omega_atpu_c5",
        "protocol",
        "frame_integrity_lengths_and_stream_boundaries",
        false,
    )?;
    replay(
        &root,
        "omega_atpu_c5",
        "lean",
        "real_lean_circuit_census_and_source_bound_theorems",
        true,
    )
}
