use sha2::{Digest, Sha256};
use std::{env, fs, path::PathBuf};

const SOURCE_ENV: &str = "OMEGA_ANOMALON_ACTION_OBSERVATION";
const EXPECTED_SHA256: &str = "4eed0c3c962706d4771914c65450e4ab5f89434a61f8699a743831ddbdf0378f";

fn main() {
    println!("cargo:rerun-if-env-changed={SOURCE_ENV}");
    let source = PathBuf::from(env::var_os(SOURCE_ENV).expect(
        "set OMEGA_ANOMALON_ACTION_OBSERVATION to the pinned Anomalon action_observation.rs",
    ));
    let source = source.canonicalize().expect("resolve Anomalon source file");
    println!("cargo:rerun-if-changed={}", source.display());
    let bytes = fs::read(&source).expect("read Anomalon source file");
    let digest = format!("{:x}", Sha256::digest(&bytes));
    assert_eq!(digest, EXPECTED_SHA256, "Anomalon source digest differs");

    let output = PathBuf::from(env::var_os("OUT_DIR").expect("Cargo build directory"));
    fs::write(output.join("anomalon_action_observation.rs"), bytes)
        .expect("stage unchanged Anomalon source for compilation");
    fs::write(
        output.join("reference_binding.rs"),
        "#[allow(dead_code)]\n#[path = \"anomalon_action_observation.rs\"]\nmod action_observation;\n",
    )
    .expect("bind the pinned solver module");
    println!("cargo:rustc-env=DER117_REFERENCE_SHA256={digest}");
}
