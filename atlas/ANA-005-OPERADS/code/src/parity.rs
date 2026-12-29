//! Parity helpers for verifying `omega_moscow_operads` against `parity_vectors.json`.
//!
//! Zero floating-point arithmetic. AuthorityEffect: None.

use std::path::PathBuf;

use ana054_operads::subcolours::{FACET_NAMES, SETTLED_SUBCOLOURS};
use omega_operad_canon::{OperadColour, SUBCOLOUR_SCHEMAS};
use serde_json::Value;

pub fn parity_vectors_path() -> PathBuf {
    // Fixture lives outside this crate (historical path; absent in current tree).
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../../experiments/pfp/operads/code/tests/parity_vectors.json")
}

pub fn load_parity_vectors() -> Result<Value, String> {
    let path = parity_vectors_path();
    let raw = std::fs::read_to_string(&path)
        .map_err(|e| format!("failed to read {}: {e}", path.display()))?;
    serde_json::from_str(&raw).map_err(|e| format!("failed to parse parity_vectors.json: {e}"))
}

pub fn verify_canon_parity(root: &Value) -> Result<(), String> {
    let canon_colours: Vec<&str> = root["canonical_colours"]
        .as_array()
        .ok_or("canonical_colours missing")?
        .iter()
        .map(|v| v.as_str().ok_or("colour must be str"))
        .collect::<Result<_, _>>()?;
    if canon_colours.as_slice() != OperadColour::NAMES {
        return Err("canonical_colours mismatch against omega_operad_canon::OperadColour::NAMES".to_owned());
    }

    let settled: Vec<&str> = root["subcolours_op18"]["settled_subcolours"]
        .as_array()
        .ok_or("settled_subcolours missing")?
        .iter()
        .map(|v| v.as_str().ok_or("subcolour must be str"))
        .collect::<Result<_, _>>()?;
    if settled.as_slice() != SETTLED_SUBCOLOURS {
        return Err("settled_subcolours mismatch".to_owned());
    }
    let mut schema_names: Vec<&str> = SUBCOLOUR_SCHEMAS.iter().map(|(name, _)| *name).collect();
    schema_names.sort_unstable();
    let mut settled_sorted = settled.clone();
    settled_sorted.sort_unstable();
    if schema_names != settled_sorted {
        return Err("omega_operad_canon::SUBCOLOUR_SCHEMAS mismatch against settled_subcolours".to_owned());
    }

    let facets: Vec<&str> = root["subcolours_op18"]["facet_names"]
        .as_array()
        .ok_or("facet_names missing")?
        .iter()
        .map(|v| v.as_str().ok_or("facet must be str"))
        .collect::<Result<_, _>>()?;
    if facets.as_slice() != FACET_NAMES {
        return Err("facet_names mismatch".to_owned());
    }
    Ok(())
}
