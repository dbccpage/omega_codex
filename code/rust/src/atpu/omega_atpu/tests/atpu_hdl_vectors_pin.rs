//! The committed FPGA reference vectors (`omega_atpu/hdl/vectors`) must be
//! exactly what `atpu_hdl_vectors` regenerates from the Rust checker today.
//! A change to the checker, the generator or the hardware envelope that is not
//! followed by `make vectors` fails here, under `cargo test`, without any HDL
//! tool installed. The second test shows the pin is live: one changed byte in
//! a copy of the vectors makes `--check` fail.

use std::path::PathBuf;
use std::process::Command;

fn vectors_dir() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("hdl")
        .join("vectors")
}

fn check(dir: &PathBuf) -> std::process::Output {
    Command::new(env!("CARGO_BIN_EXE_atpu_hdl_vectors"))
        .arg("--check")
        .arg(dir)
        .output()
        .expect("run atpu_hdl_vectors")
}

#[test]
fn committed_vectors_equal_regenerated() {
    let out = check(&vectors_dir());
    assert!(
        out.status.success(),
        "atpu_hdl_vectors --check failed; run `make vectors` in omega_atpu/hdl\n{}{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
}

#[test]
fn one_changed_byte_fails_the_check() {
    let src = vectors_dir();
    let dst = std::env::temp_dir().join(format!("atpu_hdl_vectors_pin_{}", std::process::id()));
    std::fs::create_dir_all(&dst).unwrap();
    for name in [
        "counts.vh",
        "demo_frames.hex",
        "demo_expected.hex",
        "manifest.json",
    ] {
        std::fs::copy(src.join(name), dst.join(name)).unwrap();
    }
    let path = dst.join("demo_expected.hex");
    let mut bytes = std::fs::read(&path).unwrap();
    let i = bytes.iter().position(|b| b.is_ascii_hexdigit()).unwrap();
    bytes[i] = if bytes[i] == b'0' { b'1' } else { b'0' };
    std::fs::write(&path, bytes).unwrap();
    let out = check(&dst);
    let _ = std::fs::remove_dir_all(&dst);
    assert!(
        !out.status.success(),
        "a corrupted demo_expected.hex passed --check"
    );
}
