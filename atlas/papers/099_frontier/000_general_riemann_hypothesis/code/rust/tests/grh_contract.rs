#[test]
fn cli_refuses_ambiguous_requests_and_wrong_input_before_issuing_a_receipt() {
    use std::process::Command;
    let bin = env!("CARGO_BIN_EXE_check_grh");
    for args in [
        vec![],
        vec!["--jobs", "0"],
        vec!["--jobs", "-1"],
        vec!["--jobs", "1", "--jobs", "1"],
        vec!["--solution"],
        vec!["--transcript", "out.log"],
    ] {
        let run = Command::new(bin).args(&args).output().unwrap();
        assert!(!run.status.success(), "accepted arguments {args:?}");
        assert!(run.stdout.is_empty());
        assert!(!run.stderr.is_empty());
    }

    let small = concat!(env!("CARGO_MANIFEST_DIR"), "/Cargo.toml");
    let run = Command::new(bin)
        .args([
            "--kernel-source",
            env!("CARGO_MANIFEST_DIR"),
            "--challenge",
            small,
            "--solution",
            small,
        ])
        .output()
        .unwrap();
    assert!(!run.status.success());
    assert!(run.stdout.is_empty());
    assert!(String::from_utf8_lossy(&run.stderr).contains("challenge.ndjson"));
}
