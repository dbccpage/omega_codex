//! Canonical paths for the normal-form contract tree.
//!
//! Ports `normal_forms/contract_paths.py`. The Python constants point at the
//! YAML files in the package; here they point at the one-time JSON copies under
//! [`crate::contracts_json_dir`], which keep the same relative layout with a
//! `.json` extension.
//!
//! AuthorityEffect: None.

use std::path::PathBuf;

/// `NORMAL_FORMS_DIR`: the directory holding the contract tree.
pub fn normal_forms_dir() -> PathBuf {
    crate::contracts_json_dir()
}

/// `CONTRACTS_DIR`: the catalog directory (same as [`normal_forms_dir`]).
pub fn contracts_dir() -> PathBuf {
    normal_forms_dir()
}

/// `INDEX_PATH`: `index.json` (from `index.yaml`).
pub fn index_path() -> PathBuf {
    contracts_dir().join("index.json")
}

/// The `_golden_nfs` directory.
pub fn golden_dir() -> PathBuf {
    normal_forms_dir().join("_golden_nfs")
}

/// `STANDARD_PATH`: `_golden_nfs/standard.json`.
pub fn standard_path() -> PathBuf {
    golden_dir().join("standard.json")
}

/// `SCHEMA_V1_PATH`: `_golden_nfs/normal_form_contract_schema.json`.
pub fn schema_v1_path() -> PathBuf {
    golden_dir().join("normal_form_contract_schema.json")
}

/// `NAMING_RULE_PATH`: `_golden_nfs/naming_rule.json`.
pub fn naming_rule_path() -> PathBuf {
    golden_dir().join("naming_rule.json")
}

/// `_golden_nfs/normal_form_definitions.json`, read by
/// [`super::golden::NormalFormDefinitions`].
pub fn definitions_path() -> PathBuf {
    golden_dir().join("normal_form_definitions.json")
}

/// The JSON manifest that lists every converted file.
pub fn manifest_path() -> PathBuf {
    normal_forms_dir().join("MANIFEST.json")
}
