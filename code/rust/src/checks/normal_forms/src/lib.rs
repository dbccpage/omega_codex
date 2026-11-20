//! Rust port of the simplex-normal-forms Python package (source commit 17a9adf).
//!
//! The contracts are read from the one-time JSON conversion in
//! `dag/derivations/10_snf_retirement/contracts_json/`.

pub mod cochain;
pub mod composition;
pub mod contracts;
pub mod domain;
pub mod ir;

/// Repository root, found from this crate's manifest directory.
pub fn repo_root() -> std::path::PathBuf {
    std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../../..")
}

/// Directory holding the JSON copies of the source YAML contracts.
pub fn contracts_json_dir() -> std::path::PathBuf {
    repo_root().join("dag/derivations/10_snf_retirement/contracts_json")
}
