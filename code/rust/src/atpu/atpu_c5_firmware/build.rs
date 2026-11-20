use sha2::{Digest, Sha256};
use std::{env, fs, path::PathBuf, process::Command};
fn main() {
    let dir = PathBuf::from(env::var("CARGO_MANIFEST_DIR").unwrap());
    let out = PathBuf::from(env::var("OUT_DIR").unwrap());
    let mut hash = Sha256::new();
    for name in [
        "src/main.rs",
        "memory.x",
        "build.rs",
        "Cargo.toml",
        "../atpu_c5_protocol/src/lib.rs",
        "../atpu_c5_protocol/Cargo.toml",
        "../../../Cargo.toml",
        "../../../Cargo.lock",
    ] {
        println!("cargo:rerun-if-changed={name}");
        let content = fs::read_to_string(dir.join(name))
            .unwrap()
            .replace("\r\n", "\n");
        hash.update(name.as_bytes());
        hash.update([0]);
        hash.update(content.as_bytes());
        hash.update([0]);
    }
    let compiler = Command::new(env::var("RUSTC").unwrap())
        .arg("--version")
        .output()
        .unwrap();
    assert!(compiler.status.success());
    hash.update(&compiler.stdout);
    for name in ["TARGET", "PROFILE", "OPT_LEVEL", "CARGO_ENCODED_RUSTFLAGS"] {
        println!("cargo:rerun-if-env-changed={name}");
        hash.update(env::var(name).unwrap_or_default().as_bytes());
        hash.update([0]);
    }
    let fingerprint: [u8; 32] = hash.finalize().into();
    let hex = fingerprint
        .iter()
        .map(|b| format!("{b:02x}"))
        .collect::<String>();
    fs::write(
        out.join("identity.rs"),
        format!("pub const FINGERPRINT: [u8;32] = {fingerprint:?};\n"),
    )
    .unwrap();
    fs::write(out.join("firmware-identity.json"),format!("{{\"schema\":\"omega.atpu.c5.firmware-identity.v1\",\"fingerprint\":\"{hex}\",\"wiring_revision\":1,\"target\":\"{}\",\"meaning\":\"source/build fingerprint, not image attestation\"}}\n",env::var("TARGET").unwrap())).unwrap();
    if env::var("CARGO_CFG_TARGET_OS").as_deref() == Ok("none") {
        fs::copy(dir.join("memory.x"), out.join("memory.x")).unwrap();
        println!("cargo:rustc-link-search={}", out.display());
        println!("cargo:rustc-link-arg-bins=-Tlink.x");
        println!("cargo:rustc-link-arg-bins=--nmagic");
    }
}
