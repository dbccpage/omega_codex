//! Check the distributed image's source/build identity without opening hardware.
//! This is artifact consistency, not binary correctness or device attestation.
use omega_atpu_c5::unhex;
use omega_autop_s1::digest;
use serde_json::Value;
use std::{collections::BTreeMap, fs, path::PathBuf};

const INPUTS: [&str; 8] = [
    "src/main.rs",
    "memory.x",
    "build.rs",
    "Cargo.toml",
    "../atpu_c5_protocol/src/lib.rs",
    "../atpu_c5_protocol/Cargo.toml",
    "../Cargo.toml",
    "../Cargo.lock",
];
fn root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .ancestors()
        .nth(3)
        .unwrap()
        .to_owned()
}
fn sources() -> BTreeMap<String, String> {
    INPUTS
        .into_iter()
        .map(|name| {
            let path = root().join("code/rust/atpu_c5_firmware").join(name);
            (
                name.into(),
                fs::read_to_string(path).unwrap().replace("\r\n", "\n"),
            )
        })
        .collect()
}
fn bundle(dir: &str) -> (Value, Vec<u8>, Vec<u8>) {
    let dir = root()
        .join("dag/derivations/integration/omega_products_2026-11-13/s4/firmware")
        .join(dir);
    read_bundle(dir)
}
fn current_bundle() -> (Value, Vec<u8>, Vec<u8>) {
    read_bundle(root().join("operations/cicd/receipts/hypothesis_h_review/firmware"))
}
fn read_bundle(dir: PathBuf) -> (Value, Vec<u8>, Vec<u8>) {
    (
        serde_json::from_slice(&fs::read(dir.join("manifest.json")).unwrap()).unwrap(),
        fs::read(dir.join("firmware-identity.json")).unwrap(),
        fs::read(dir.join("atpu-c5.uf2")).unwrap(),
    )
}
fn verify(
    m: &Value,
    identity: &[u8],
    uf2: &[u8],
    sources: &BTreeMap<String, String>,
) -> Result<(), String> {
    let id: Value = serde_json::from_slice(identity).map_err(|e| e.to_string())?;
    if m["schema"] != "omega.atpu.c5.firmware-artifact.v1"
        || id["schema"] != "omega.atpu.c5.firmware-identity.v1"
        || id["wiring_revision"] != 1
        || m["wiring_revision"] != 1
        || id["target"] != "thumbv8m.main-none-eabihf"
        || m["build_environment"]["TARGET"] != id["target"]
        || m["fingerprint_input_order"] != serde_json::json!(INPUTS)
    {
        return Err("artifact identity/schema/inputs".into());
    }
    let mut bytes = Vec::new();
    for name in INPUTS {
        let source = sources.get(name).ok_or("missing source")?;
        if m["source_hashes_lf_sha256"][name] != digest(source.as_bytes()) {
            return Err(format!("stale firmware source: {name}"));
        }
        bytes.extend_from_slice(name.as_bytes());
        bytes.push(0);
        bytes.extend_from_slice(source.as_bytes());
        bytes.push(0);
    }
    bytes.extend_from_slice(m["compiler_stdout"].as_str().ok_or("compiler")?.as_bytes());
    for key in ["TARGET", "PROFILE", "OPT_LEVEL", "CARGO_ENCODED_RUSTFLAGS"] {
        bytes.extend_from_slice(
            m["build_environment"][key]
                .as_str()
                .ok_or("build environment")?
                .as_bytes(),
        );
        bytes.push(0);
    }
    let fingerprint = digest(&bytes);
    if m["fingerprint"] != fingerprint || id["fingerprint"] != fingerprint {
        return Err("source/build fingerprint".into());
    }
    if m["uf2_sha256"] != digest(uf2)
        || m["uf2_bytes"] != uf2.len()
        || m["identity_sha256"] != digest(identity)
    {
        return Err("artifact bytes".into());
    }
    if uf2.is_empty() || uf2.len() % 512 != 0 {
        return Err("UF2 length".into());
    }
    let mut payload = Vec::new();
    for block in uf2.chunks_exact(512) {
        let word = |at| u32::from_le_bytes(block[at..at + 4].try_into().unwrap());
        let size = word(16) as usize;
        if word(0) != 0x0a324655 || word(4) != 0x9e5d5157 || word(508) != 0x0ab16f30 || size > 476 {
            return Err("UF2 block".into());
        }
        payload.extend_from_slice(&block[32..32 + size]);
    }
    let expected = unhex::<32>(&fingerprint)?;
    if !payload.windows(32).any(|w| w == expected) {
        return Err("image lacks fingerprint".into());
    }
    Ok(())
}

#[test]
fn current_review_firmware_matches_current_sources_and_identity() {
    let (m, id, uf2) = current_bundle();
    verify(&m, &id, &uf2, &sources()).unwrap();
}

#[test]
fn stale_firmware_and_changed_source_are_rejected() {
    let current = sources();
    for archived in ["", "review"] {
        let (old, old_id, old_image) = bundle(archived);
        assert!(verify(&old, &old_id, &old_image, &current)
            .unwrap_err()
            .contains("stale firmware source"));
    }
    let (m, id, uf2) = current_bundle();
    let mut changed = current;
    changed
        .get_mut("src/main.rs")
        .unwrap()
        .push_str("\n// changed\n");
    assert!(verify(&m, &id, &uf2, &changed)
        .unwrap_err()
        .contains("stale firmware source"));
}

#[test]
fn changed_image_identity_or_build_metadata_are_rejected() {
    let (m, id, uf2) = current_bundle();
    let s = sources();
    let mut changed = uf2.clone();
    changed[100] ^= 1;
    assert_eq!(verify(&m, &id, &changed, &s).unwrap_err(), "artifact bytes");
    let mut wrong_id: Value = serde_json::from_slice(&id).unwrap();
    wrong_id["fingerprint"] = "00".repeat(32).into();
    assert_eq!(
        verify(&m, &serde_json::to_vec(&wrong_id).unwrap(), &uf2, &s).unwrap_err(),
        "source/build fingerprint"
    );
    let mut wrong_build = m;
    wrong_build["build_environment"]["OPT_LEVEL"] = "0".into();
    assert_eq!(
        verify(&wrong_build, &id, &uf2, &s).unwrap_err(),
        "source/build fingerprint"
    );
}
