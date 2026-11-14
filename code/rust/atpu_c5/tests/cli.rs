mod support;
use omega_atpu_c5::run;
use std::{fs, path::Path, process::Command};
fn cmd(args: &[&str]) -> std::process::Output {
    Command::new(env!("CARGO_BIN_EXE_atpu-c5"))
        .args(args)
        .output()
        .unwrap()
}
#[test]
fn public_cli_prepares_exact_context_and_never_relabels_saved_replay_as_live() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .ancestors()
        .nth(3)
        .unwrap();
    let dir = root.join(format!(
        ".lake/s4/cli-{}-{}",
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos()
    ));
    fs::create_dir_all(&dir).unwrap();
    let src = dir.join("source.autop");
    let inp = dir.join("input.json");
    let spec = dir.join("spec.json");
    let saved = dir.join("saved.json");
    fs::write(&src, support::SOURCE).unwrap();
    fs::write(&inp, support::INPUT).unwrap();
    let args = [
        "spec",
        src.to_str().unwrap(),
        "resolve",
        inp.to_str().unwrap(),
        "7",
        "1000000",
        spec.to_str().unwrap(),
    ];
    let o = cmd(&args);
    assert!(o.status.success(), "{}", String::from_utf8_lossy(&o.stderr));
    let original = fs::read(&spec).unwrap();
    let data: serde_json::Value = serde_json::from_slice(&original).unwrap();
    assert_eq!(data["board"]["outer"], 8);
    assert_eq!(data["invocation"]["request_id"], 7);
    assert!(!data.to_string().contains("hidden"));
    assert!(!cmd(&args).status.success());
    assert_eq!(fs::read(&spec).unwrap(), original);
    let m = omega_autop_s2::compile(support::SOURCE).unwrap();
    let inv = omega_autop_s2::Invocation::new("resolve", support::INPUT, 7);
    let report = run::manual(
        support::client(support::Sim::new(false)),
        support::spec(&m, inv),
        &m,
        inv,
    )
    .unwrap();
    fs::write(&saved, serde_json::to_vec(&report).unwrap()).unwrap();
    let o = cmd(&["replay", saved.to_str().unwrap()]);
    assert!(o.status.success());
    let reply: serde_json::Value = serde_json::from_slice(&o.stdout).unwrap();
    assert_eq!(reply["status"], "RecordedReplay");
    assert_eq!(reply["live_authority"], false);
    let mut broken = report;
    broken.traces[2].rx.replace_range(0..2, "ff");
    fs::write(&saved, serde_json::to_vec(&broken).unwrap()).unwrap();
    assert!(!cmd(&["replay", saved.to_str().unwrap()]).status.success());
    assert!(!cmd(&["bench"]).status.success());
    // An unusable output destination is rejected before identity/USB setup.
    let missing = dir.join("missing/receipt.json");
    let absent_identity = dir.join("absent-identity.json");
    let o = cmd(&[
        "bench",
        "UNUSED",
        absent_identity.to_str().unwrap(),
        missing.to_str().unwrap(),
    ]);
    assert!(!o.status.success());
    assert!(String::from_utf8_lossy(&o.stderr).contains("receipt.json"));
    assert!(!String::from_utf8_lossy(&o.stderr).contains("absent-identity"));
    // Setup failure is retained without any observation claim or opening a port.
    let failed = dir.join("setup-failure.json");
    let args = [
        "bench",
        "UNUSED",
        absent_identity.to_str().unwrap(),
        failed.to_str().unwrap(),
    ];
    assert!(!cmd(&args).status.success());
    let original = fs::read(&failed).unwrap();
    let data: serde_json::Value = serde_json::from_slice(&original).unwrap();
    assert_eq!(data["schema"], "omega.atpu.c5.setup-failure.v1");
    assert!(!cmd(&args).status.success());
    assert_eq!(fs::read(&failed).unwrap(), original);
}
