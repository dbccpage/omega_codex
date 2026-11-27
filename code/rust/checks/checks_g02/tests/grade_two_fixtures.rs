//! DAG entry point for the original-host examples and library tests used by the grade-two rows.
use codex_check_common::repo_root;
use std::process::{Command, Output};

fn cargo(args: &[&str]) -> Output {
    let out = Command::new(env!("CARGO"))
        .current_dir(repo_root().join("code/rust"))
        .args(args)
        .output()
        .expect("launch Cargo for the named fixture");
    assert!(
        out.status.success(),
        "cargo {args:?} failed\n{}\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    out
}

#[test]
fn named_quantum_and_probability_fixtures() {
    for name in ["grade_two_readouts", "grade_two_pauli"] {
        cargo(&[
            "run",
            "--locked",
            "--offline",
            "-p",
            "engine_quantum_physics",
            "--example",
            name,
        ]);
    }
    for (package, filter, count) in [
        (
            "engine_quantum_physics",
            "campaigns::channel_census::tests::test_channel_census",
            1,
        ),
        (
            "engine_quantum_physics",
            "campaigns::busch_effects::tests::test_state_recovery_all_10_combinations",
            1,
        ),
        ("engine_finite_probability", "entropy_exact::tests::", 3),
    ] {
        let out = cargo(&[
            "test",
            "--locked",
            "--offline",
            "-p",
            package,
            "--lib",
            filter,
        ]);
        let summary = format!("test result: ok. {count} passed; 0 failed; 0 ignored;");
        assert!(
            String::from_utf8_lossy(&out.stdout).contains(&summary),
            "{package} must execute {count} fixture tests for {filter}"
        );
    }
}
