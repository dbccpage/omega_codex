//! Shareable d=10 extension receipt for the Zenodo MUB(6) artifact line.
//!
//! This module does not verify a new theorem. It binds the published d=10
//! baseline receipt from the Invariant Systems bundle to the local extension
//! scripts that improve the precision/recognition attack and correct the
//! stabilizer mechanism.

use serde::Serialize;
use serde_json::Value;
use std::fs;
use std::path::Path;

use crate::omega_comparison::artifact_manifest::{check_manifest_hashes, ManifestCheckError};

pub const SOURCE_ZENODO_RECORD: &str = "20682233";
pub const SOURCE_DOI: &str = "10.5281/zenodo.20682233";
pub const SOURCE_TITLE: &str =
    "The exact fourth-vector feasibility wall of the canonical MUB triple in dimension six";
pub const BASELINE_RECEIPT: &str =
    "kits/isolated-wall/evidence/d10-wall-closed-form-hunt-2026-06-11.json";
pub const BASELINE_SCHEMA: &str = "invariant_systems.mub6_d10_wall_closed_form_hunt.v1";
pub const BASELINE_WALL_VALUE_50: &str = "0.977554318518754902764547046932516478532498129172";
pub const EXTENSION_RECEIPT: &str = "kits/d10-upgrade/d10_extension/evidence/d10_phase_a_460_20260620.json";
pub const PHASE_A_DEFAULT_DPS: u64 = 400;
pub const EXTENSION_RECEIPT_DPS: u64 = 460;
pub const EXTENSION_STATIONARITY_RESIDUAL: &str = "4.6721e-462";
pub const EXTENSION_ANCHOR_ERROR: &str = "1.9606e-51";
pub const EXTENSION_CENSUS_RECEIPT: &str =
    "evidence/d10/d10_clifford_census_20260728.json";

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
pub enum D10ExtensionAuthority {
    EvidenceOnlyCriticalValue,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct D10ExtensionReport {
    pub source_zenodo_record: &'static str,
    pub source_doi: &'static str,
    pub source_title: &'static str,
    pub baseline_receipt: &'static str,
    pub baseline_schema: String,
    pub baseline_dps: u64,
    pub baseline_wall_value_50: String,
    pub baseline_stationarity_residual: String,
    pub baseline_closed_form_found: bool,
    pub extension_receipt: &'static str,
    pub phase_a_default_dps: u64,
    pub extension_receipt_dps: u64,
    pub extension_wall_value_120: String,
    pub extension_stationarity_residual: String,
    pub extension_anchor_error: String,
    pub extension_any_pslq_hit: bool,
    pub full_clifford_census_size: usize,
    pub nontrivial_unitary_fixers: usize,
    pub antiunitary_fixers: usize,
    pub real_fixed_locus_dimension: usize,
    pub improvements_over_baseline: Vec<&'static str>,
    pub non_claims: Vec<&'static str>,
    pub authority: D10ExtensionAuthority,
}

#[derive(Debug, thiserror::Error)]
pub enum D10ExtensionError {
    #[error("manifest hash check failed: {0:?}")]
    Manifest(ManifestCheckError),
    #[error("missing artifact {relative_path}")]
    Missing { relative_path: &'static str },
    #[error("could not read {relative_path}: {message}")]
    Io {
        relative_path: &'static str,
        message: String,
    },
    #[error("invalid baseline receipt: {0}")]
    InvalidBaseline(String),
    #[error("extension artifact {relative_path} is missing required marker {marker}")]
    MissingMarker {
        relative_path: &'static str,
        marker: &'static str,
    },
}

pub fn d10_extension_report(crate_root: &Path) -> Result<D10ExtensionReport, D10ExtensionError> {
    check_manifest_hashes(crate_root).map_err(D10ExtensionError::Manifest)?;

    let baseline = read_json(crate_root, BASELINE_RECEIPT)?;
    let extension = read_json(crate_root, EXTENSION_RECEIPT)?;
    let phase_a = read_text(crate_root, "code/python/d10/d10_phase_a.py")?;
    let census = read_text(crate_root, "code/python/d10/d10_full_clifford_census.py")?;
    let census_verify = read_text(crate_root, "code/python/d10/d10_census_verify.py")?;
    let symmetry = read_text(crate_root, "code/python/d10/d10_symmetry_characterize.py")?;
    let findings = read_text(crate_root, "kits/d10-upgrade/d10_extension/FINDINGS.md")?;

    // Bind the committed Clifford-census receipt so the census counts reported
    // below are sourced from a machine-checkable artifact, not a prose literal.
    let census_receipt = read_json(crate_root, EXTENSION_CENSUS_RECEIPT)?;
    let census_unitary = u64_at(&census_receipt, &["nontrivial_unitary_fixers"])? as usize;
    let census_antiunitary = u64_at(&census_receipt, &["antiunitary_fixers"])? as usize;
    let census_locus = census_receipt
        .get("survivors")
        .and_then(|s| s.get(0))
        .and_then(|s| s.get("real_fixed_locus_dim"))
        .and_then(|v| v.as_u64())
        .ok_or_else(|| {
            D10ExtensionError::InvalidBaseline(
                "census receipt missing survivors[0].real_fixed_locus_dim".to_string(),
            )
        })? as usize;
    if census_unitary != 0 || census_antiunitary != 1 || census_locus != 10 {
        return Err(D10ExtensionError::InvalidBaseline(format!(
            "census receipt disagrees with pinned wall census: \
             unitary={census_unitary}, antiunitary={census_antiunitary}, locus={census_locus}"
        )));
    }

    require_marker("code/python/d10/d10_phase_a.py", &phase_a, "D10_PHASE_A_DPS")?;
    require_marker("code/python/d10/d10_phase_a.py", &phase_a, "D10_PHASE_A_OUT")?;
    require_marker(
        "code/python/d10/d10_phase_a.py",
        &phase_a,
        "Noah's 50-digit anchors",
    )?;
    require_marker("code/python/d10/d10_phase_a.py", &phase_a, "degree up to 16")?;
    require_marker("code/python/d10/d10_phase_a.py", &phase_a, "schmidt_disc")?;
    require_marker(
        "code/python/d10/d10_full_clifford_census.py",
        &census,
        "72,000",
    )?;
    require_marker(
        "code/python/d10/d10_census_verify.py",
        &census_verify,
        "HIGH-PRECISION v*",
    )?;
    require_marker(
        "code/python/d10/d10_symmetry_characterize.py",
        &symmetry,
        "REAL fixed-locus dimension",
    )?;
    require_marker(
        "kits/d10-upgrade/d10_extension/FINDINGS.md",
        &findings,
        "dps=460",
    )?;
    require_marker(
        "kits/d10-upgrade/d10_extension/FINDINGS.md",
        &findings,
        "antiunitary fixers = 1",
    )?;
    require_marker(
        "kits/d10-upgrade/d10_extension/FINDINGS.md",
        &findings,
        "not a MUB(10) existence or nonexistence theorem",
    )?;

    let schema = string_at(&baseline, &["schema"])?;
    if schema != BASELINE_SCHEMA {
        return Err(D10ExtensionError::InvalidBaseline(format!(
            "schema {schema:?} != {BASELINE_SCHEMA:?}"
        )));
    }
    let baseline_dps = u64_at(&baseline, &["mp_stage", "dps"])?;
    if baseline_dps != 60 {
        return Err(D10ExtensionError::InvalidBaseline(format!(
            "expected 60 baseline dps, got {baseline_dps}"
        )));
    }
    let baseline_wall_value_50 = string_at(&baseline, &["mp_stage", "wall_value_50"])?;
    if baseline_wall_value_50 != BASELINE_WALL_VALUE_50 {
        return Err(D10ExtensionError::InvalidBaseline(
            "baseline wall value changed".to_string(),
        ));
    }
    let baseline_closed_form_found = bool_at(&baseline, &["closed_form_found"])?;
    let extension_dps = u64_at(&extension, &["dps"])?;
    if extension_dps != EXTENSION_RECEIPT_DPS {
        return Err(D10ExtensionError::InvalidBaseline(format!(
            "expected {EXTENSION_RECEIPT_DPS} extension dps, got {extension_dps}"
        )));
    }
    let extension_stationarity_residual = string_at(&extension, &["stationarity_residual"])?;
    if extension_stationarity_residual != EXTENSION_STATIONARITY_RESIDUAL {
        return Err(D10ExtensionError::InvalidBaseline(format!(
            "extension residual {extension_stationarity_residual:?} != {EXTENSION_STATIONARITY_RESIDUAL:?}"
        )));
    }
    let extension_wall_value_120 = string_at(&extension, &["W_120"])?;
    if !extension_wall_value_120.starts_with(BASELINE_WALL_VALUE_50) {
        return Err(D10ExtensionError::InvalidBaseline(
            "extension W_120 does not extend the baseline 50-digit value".to_string(),
        ));
    }
    let extension_anchor_error = string_at(&extension, &["abs_err_vs_noah_W"])?;
    if extension_anchor_error != EXTENSION_ANCHOR_ERROR {
        return Err(D10ExtensionError::InvalidBaseline(format!(
            "extension anchor error {extension_anchor_error:?} != {EXTENSION_ANCHOR_ERROR:?}"
        )));
    }
    let extension_any_pslq_hit = contains_non_null(at(&extension, &["pslq_hits"])?);
    if extension_any_pslq_hit {
        return Err(D10ExtensionError::InvalidBaseline(
            "extension PSLQ menu unexpectedly contains a hit".to_string(),
        ));
    }

    Ok(D10ExtensionReport {
        source_zenodo_record: SOURCE_ZENODO_RECORD,
        source_doi: SOURCE_DOI,
        source_title: SOURCE_TITLE,
        baseline_receipt: BASELINE_RECEIPT,
        baseline_schema: schema,
        baseline_dps,
        baseline_wall_value_50,
        baseline_stationarity_residual: string_at(&baseline, &[
            "mp_stage",
            "newton",
            "final_residual",
        ])?,
        baseline_closed_form_found,
        extension_receipt: EXTENSION_RECEIPT,
        phase_a_default_dps: PHASE_A_DEFAULT_DPS,
        extension_receipt_dps: extension_dps,
        extension_wall_value_120,
        extension_stationarity_residual,
        extension_anchor_error,
        extension_any_pslq_hit,
        full_clifford_census_size: 72_000,
        nontrivial_unitary_fixers: census_unitary,
        antiunitary_fixers: census_antiunitary,
        real_fixed_locus_dimension: census_locus,
        improvements_over_baseline: vec![
            "raises the executable precision/PSLQ attack from the published 60-dps receipt to a 400-dps default script, with a 460-dps committed replay receipt",
            "extends the recognition menu to degree 16 and a wider radical/field menu motivated by Q(zeta_40)",
            "isolates the Schmidt discriminant as an additional recognition target",
            "replaces the earlier trivial-stabilizer mechanism with a full 72,000-element Cl(2) tensor Cl(5) census",
            "identifies one antiunitary Clifford involution and the 10-real-dimensional fixed locus for the next exact-elimination attempt",
        ],
        non_claims: vec![
            "not an independent rediscovery of the published Zenodo bundle",
            "not a certified global d=10 wall maximum",
            "not a proof that no closed form exists",
            "not a MUB(10) existence or nonexistence theorem",
        ],
        authority: D10ExtensionAuthority::EvidenceOnlyCriticalValue,
    })
}

fn read_text(crate_root: &Path, relative_path: &'static str) -> Result<String, D10ExtensionError> {
    let path = crate_root.join(relative_path);
    if !path.exists() {
        return Err(D10ExtensionError::Missing { relative_path });
    }
    fs::read_to_string(&path).map_err(|e| D10ExtensionError::Io {
        relative_path,
        message: e.to_string(),
    })
}

fn read_json(crate_root: &Path, relative_path: &'static str) -> Result<Value, D10ExtensionError> {
    let text = read_text(crate_root, relative_path)?;
    serde_json::from_str(&text)
        .map_err(|e| D10ExtensionError::InvalidBaseline(format!("{relative_path}: {}", e)))
}

fn require_marker(
    relative_path: &'static str,
    text: &str,
    marker: &'static str,
) -> Result<(), D10ExtensionError> {
    if text.contains(marker) {
        Ok(())
    } else {
        Err(D10ExtensionError::MissingMarker {
            relative_path,
            marker,
        })
    }
}

fn at<'a>(value: &'a Value, path: &[&str]) -> Result<&'a Value, D10ExtensionError> {
    let mut current = value;
    for key in path {
        current = current.get(*key).ok_or_else(|| {
            D10ExtensionError::InvalidBaseline(format!("missing key {}", path.join(".")))
        })?;
    }
    Ok(current)
}

fn string_at(value: &Value, path: &[&str]) -> Result<String, D10ExtensionError> {
    at(value, path)?.as_str().map(str::to_owned).ok_or_else(|| {
        D10ExtensionError::InvalidBaseline(format!("expected string at {}", path.join(".")))
    })
}

fn u64_at(value: &Value, path: &[&str]) -> Result<u64, D10ExtensionError> {
    at(value, path)?.as_u64().ok_or_else(|| {
        D10ExtensionError::InvalidBaseline(format!("expected integer at {}", path.join(".")))
    })
}

fn bool_at(value: &Value, path: &[&str]) -> Result<bool, D10ExtensionError> {
    at(value, path)?.as_bool().ok_or_else(|| {
        D10ExtensionError::InvalidBaseline(format!("expected bool at {}", path.join(".")))
    })
}

fn contains_non_null(value: &Value) -> bool {
    match value {
        Value::Null => false,
        Value::Array(items) => items.iter().any(contains_non_null),
        Value::Object(map) => map.values().any(contains_non_null),
        _ => true,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn crate_root() -> std::path::PathBuf {
        super::experiments_root()
    }

    #[test]
    fn d10_extension_binds_published_baseline_to_local_improvements() {
        let report = d10_extension_report(&crate_root()).expect("d10 extension report");

        assert_eq!(report.source_zenodo_record, "20682233");
        assert_eq!(report.source_doi, "10.5281/zenodo.20682233");
        assert_eq!(report.baseline_schema, BASELINE_SCHEMA);
        assert_eq!(report.baseline_dps, 60);
        assert_eq!(report.baseline_wall_value_50, BASELINE_WALL_VALUE_50);
        assert!(!report.baseline_closed_form_found);
        assert_eq!(report.phase_a_default_dps, 400);
        assert_eq!(report.extension_receipt, EXTENSION_RECEIPT);
        assert_eq!(report.extension_receipt_dps, 460);
        assert_eq!(
            report.extension_stationarity_residual,
            EXTENSION_STATIONARITY_RESIDUAL
        );
        assert_eq!(report.extension_anchor_error, EXTENSION_ANCHOR_ERROR);
        assert!(report
            .extension_wall_value_120
            .starts_with(BASELINE_WALL_VALUE_50));
        assert!(!report.extension_any_pslq_hit);
        assert_eq!(report.full_clifford_census_size, 72_000);
        assert_eq!(report.nontrivial_unitary_fixers, 0);
        assert_eq!(report.antiunitary_fixers, 1);
        assert_eq!(report.real_fixed_locus_dimension, 10);
        assert!(report
            .improvements_over_baseline
            .iter()
            .any(|item| item.contains("full 72,000-element")));
    }

    #[test]
    fn d10_extension_keeps_mub10_authority_closed() {
        let report = d10_extension_report(&crate_root()).expect("d10 extension report");

        assert_eq!(
            report.authority,
            D10ExtensionAuthority::EvidenceOnlyCriticalValue
        );
        assert!(report
            .non_claims
            .iter()
            .any(|claim| claim.contains("not a certified global d=10 wall maximum")));
        assert!(report
            .non_claims
            .iter()
            .any(|claim| claim.contains("not a MUB(10) existence or nonexistence theorem")));
    }
}

#[cfg(test)]
fn experiments_root() -> std::path::PathBuf {
    let manifest_dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR"));
    if let Some(parent) = manifest_dir.parent() {
        if parent.join("kits").is_dir() || parent.join("evidence").is_dir() {
            return parent.to_path_buf();
        }
    }
    for ancestor in manifest_dir.ancestors() {
        let candidate = ancestor.join("atlas/papers/006_quantum_mechanics_and_gravity/006_mub");
        if candidate.join("kits").is_dir() || candidate.join("evidence").is_dir() {
            return candidate;
        }
    }
    manifest_dir.to_path_buf()
}
