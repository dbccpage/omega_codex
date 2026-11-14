use std::path::PathBuf;
use std::process::Command;

use serde_json::Value;

fn workspace_root() -> PathBuf {
    let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    manifest_dir
        .parent()
        .and_then(|p| p.parent())
        .and_then(|p| p.parent())
        .expect("resolve omega_codex workspace root")
        .to_path_buf()
}

#[test]
fn bench_behavioral_quotient_quick_json_passes() {
    let bin = env!("CARGO_BIN_EXE_bench_behavioral_quotient");
    let out = Command::new(bin)
        .args(["--quick", "--json"])
        .current_dir(workspace_root())
        .output()
        .expect("run bench_behavioral_quotient --quick --json");
    assert!(
        out.status.success(),
        "bench_behavioral_quotient --quick --json failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    let parsed: Value =
        serde_json::from_slice(&out.stdout).expect("parse bench_behavioral_quotient JSON");
    assert_eq!(parsed["ok"].as_bool(), Some(true));
    assert_eq!(parsed["summary"]["all_controls_passed"].as_bool(), Some(true));
    assert_eq!(parsed["summary"]["all_zero_alloc"].as_bool(), Some(true));
    assert_eq!(parsed["summary"]["all_oracle_matched"].as_bool(), Some(true));

    let grid = parsed["scaling_grid"]
        .as_array()
        .expect("scaling_grid array");
    assert_eq!(grid.len(), 4);
    let r128 = grid
        .iter()
        .find(|r| r["n"].as_u64() == Some(128))
        .expect("N=128 row present");
    assert!(
        r128["refiner_ops"].as_u64().unwrap() < r128["bfs_ops"].as_u64().unwrap(),
        "expected N=128 signature refiner ops < product BFS ops"
    );
    assert!(
        r128["depth1_classes"].as_u64().unwrap() < r128["true_classes"].as_u64().unwrap(),
        "expected depth-1 aliasing to strictly under-separate vs true behavioral quotient at N=128"
    );
}

#[test]
#[ignore = "runs full scaling grid up to N=1024; invoke with --include-ignored"]
fn bench_behavioral_quotient_full_grid_json_passes() {
    let bin = env!("CARGO_BIN_EXE_bench_behavioral_quotient");
    let out = Command::new(bin)
        .args(["--json"])
        .current_dir(workspace_root())
        .output()
        .expect("run bench_behavioral_quotient --json");
    assert!(
        out.status.success(),
        "bench_behavioral_quotient --json failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    let parsed: Value = serde_json::from_slice(&out.stdout).expect("parse full JSON");
    assert_eq!(parsed["ok"].as_bool(), Some(true));
    assert_eq!(parsed["summary"]["all_controls_passed"].as_bool(), Some(true));
    assert_eq!(parsed["summary"]["all_zero_alloc"].as_bool(), Some(true));
    assert_eq!(parsed["summary"]["all_oracle_matched"].as_bool(), Some(true));
}
