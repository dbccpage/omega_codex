//! Count unsupported reserve acceptances from a live replay of the pinned zip.
//! The count is the bin's stdout. results.json is not the source. AuthorityEffect: None.
use serde_json::Value;
use std::process::Command;

const ZIP: &str = r"C:\.ana\cognitive_warfare-main.zip";
const PREFIX: &str = "cognitive_warfare-main";

fn live_stdout() -> Vec<u8> {
    let tmp = tempfile::tempdir().expect("tempdir");
    let extracted = Command::new("tar")
        .args(["-xf", ZIP, "-C"])
        .arg(tmp.path())
        .status()
        .unwrap_or_else(|error| panic!("tar failed to start: {error}"));
    assert!(extracted.success(), "tar extract failed: {extracted}");
    let root = tmp.path().join(PREFIX);
    let manifest = root.join("code/rust/Cargo.toml");
    let output = Command::new("cargo")
        .args([
            "run",
            "-j",
            "1",
            "--offline",
            "--locked",
            "--quiet",
            "--manifest-path",
        ])
        .arg(&manifest)
        .args(["--bin", "replay_reserve_obligations"])
        .env_remove("CARGO_TARGET_DIR")
        .env_remove("CARGO_MANIFEST_DIR")
        .output()
        .unwrap_or_else(|error| panic!("cargo run failed to start: {error}"));
    assert!(
        output.status.success(),
        "replay_reserve_obligations status {}\n{}",
        output.status,
        String::from_utf8_lossy(&output.stderr)
    );
    output.stdout
}

#[test]
fn reserve_cases_have_zero_unsupported_acceptances() {
    let stdout = live_stdout();
    let live: Value = serde_json::from_slice(&stdout).unwrap_or_else(|error| {
        panic!(
            "stdout is not the replay object: {error}\n{}",
            String::from_utf8_lossy(&stdout)
        )
    });
    let cases = live["cases"].as_array().unwrap_or_else(|| panic!("stdout has no cases array"));
    assert_eq!(cases.len(), 11);
    let unsupported = |column: &str| {
        let pool: Vec<&Value> = cases.iter().filter(|case| case["expected"][0] != "supported").collect();
        let count = pool.iter().filter(|case| case[column][0] == "supported").count();
        (count, pool.len())
    };
    assert_eq!(unsupported("executable"), (0, 9));
    assert_eq!(unsupported("checklist"), (0, 9));
    assert_eq!(unsupported("proof_promotion"), (8, 9));
    let wrong_actor = cases
        .iter()
        .find(|case| case["case"] == "wrong_actor")
        .expect("wrong_actor");
    assert_eq!(
        (
            wrong_actor["executable"][0].as_str(),
            wrong_actor["executable"][1].as_bool()
        ),
        (Some("supported"), Some(false))
    );
}
