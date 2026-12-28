use std::{
    fs,
    path::PathBuf,
    process::{Command, Output},
    time::{SystemTime, UNIX_EPOCH},
};
fn example(n: &str) -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("examples")
        .join(n)
}
fn run(args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_autop-s2"))
        .args(args)
        .output()
        .unwrap()
}
fn text(p: &std::path::Path) -> &str {
    p.to_str().unwrap()
}
#[test]
fn cli_evaluation_two_fixtures_and_explicit_replay() {
    let src = example("resolve.autop");
    let input = example("board.json");
    let zero = example("fixture-zero.json");
    let one = example("fixture-one.json");
    let dir = std::env::temp_dir().join(format!(
        "omega_s2_{}_{}",
        std::process::id(),
        SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .unwrap()
            .as_nanos()
    ));
    fs::create_dir_all(&dir).unwrap();
    let saved = dir.join("receipt.json");
    let r = run(&[
        "run",
        text(&src),
        "resolve",
        text(&input),
        "--fixture",
        text(&zero),
        "--request",
        "19",
        "--out",
        text(&saved),
    ]);
    assert!(r.status.success(), "{}", String::from_utf8_lossy(&r.stderr));
    let receipt: serde_json::Value = serde_json::from_slice(&fs::read(&saved).unwrap()).unwrap();
    assert_eq!(
        receipt["body"]["outcome"]["record"]["payload"]["outcome"]["certificate"]["edit_mask"],
        4
    );
    let r = run(&[
        "run",
        text(&src),
        "resolve",
        text(&input),
        "--fixture",
        text(&one),
        "--request",
        "20",
    ]);
    assert!(r.status.success());
    let receipt: serde_json::Value = serde_json::from_slice(&r.stdout).unwrap();
    assert_eq!(
        receipt["body"]["outcome"]["record"]["payload"]["outcome"]["certificate"]["edit_mask"],
        1
    );
    let r = run(&[
        "replay-fixture",
        text(&src),
        "resolve",
        text(&input),
        "--fixture",
        text(&zero),
        "--request",
        "19",
        "--receipt",
        text(&saved),
    ]);
    assert!(r.status.success(), "{}", String::from_utf8_lossy(&r.stderr));
    assert!(String::from_utf8(r.stdout)
        .unwrap()
        .contains("not historical authentication"));
    for args in [
        vec![
            "replay-fixture",
            text(&src),
            "resolve",
            text(&input),
            "--fixture",
            text(&one),
            "--request",
            "19",
            "--receipt",
            text(&saved),
        ],
        vec![
            "replay-fixture",
            text(&src),
            "resolve",
            text(&input),
            "--fixture",
            text(&zero),
            "--request",
            "20",
            "--receipt",
            text(&saved),
        ],
        vec![
            "run",
            text(&src),
            "resolve",
            text(&input),
            "--fixture",
            text(&zero),
            "--out",
            text(&saved),
        ],
        vec!["eval", text(&src), "resolve", text(&input)],
        vec![
            "run",
            text(&src),
            "resolve",
            text(&input),
            "--fixture",
            text(&zero),
            "--fuel",
            "1",
        ],
    ] {
        assert!(!run(&args).status.success());
    }
    let retained: serde_json::Value = serde_json::from_slice(&fs::read(saved).unwrap()).unwrap();
    assert_eq!(retained["body"]["request_id"], 19);
    let pure = example("relations.autop");
    let data = example("relations.json");
    let r = run(&["eval", text(&pure), "stats", text(&data)]);
    assert!(r.status.success());
    let v: serde_json::Value = serde_json::from_slice(&r.stdout).unwrap();
    assert_eq!(v["body"]["outcome"]["value"]["count"], 3);
    assert_eq!(v["body"]["outcome"]["value"]["sum"], 2);
    let pure_saved = dir.join("ordinary-receipt.json");
    let r = run(&[
        "eval",
        text(&pure),
        "stats",
        text(&data),
        "--request",
        "21",
        "--out",
        text(&pure_saved),
    ]);
    assert!(r.status.success(), "{}", String::from_utf8_lossy(&r.stderr));
    let r = run(&[
        "replay-fixture",
        text(&pure),
        "stats",
        text(&data),
        "--fixture",
        text(&zero),
        "--request",
        "21",
        "--receipt",
        text(&pure_saved),
    ]);
    assert!(r.status.success(), "{}", String::from_utf8_lossy(&r.stderr));
    let replay: serde_json::Value = serde_json::from_slice(&r.stdout).unwrap();
    assert_eq!(replay["verification"], "EvaluationReplayed");
}
