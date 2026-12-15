//! --- yaml
//! title: meta10_axioms
//! file_name: lib.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/meta10_axioms/lib.rs
//! status: Goo
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! ---
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;

/// ---- 4E Embodiment primitives (RULE 004 references this) ----

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "UPPERCASE")]
pub enum CognitionMode {
    EMBODIED,
    EMBEDDED,
    ENACTED,
    EXTENDED,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct EmbodimentAnchor {
    pub tier: u32,
    pub mode: CognitionMode,
}

/// ---- Meta10 core notions ----

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct Distinction {
    pub label: String,
    #[serde(default)]
    pub meta: BTreeMap<String, serde_json::Value>,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct Field {
    pub name: String,
    #[serde(default)]
    pub properties: BTreeMap<String, serde_json::Value>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Route {
    pub path: Vec<String>, // e.g., ["λ-050", "λ-058"]
    #[serde(default)]
    pub constraints: Vec<String>,
    #[serde(default)]
    pub rationale: Option<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct LawRef {
    pub name: String,                  // e.g., "monad.associativity"
    #[serde(default)]
    pub version: Option<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct TypeRef {
    pub name: String,                  // e.g., "Adjunction L R"
    #[serde(default)]
    pub args: Vec<String>,             // lightweight descriptor
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Signature {
    pub id: String,                    // "λ-058"
    pub tier: u32,
    pub inputs: Vec<TypeRef>,
    pub outputs: Vec<TypeRef>,
    pub laws: Vec<LawRef>,
    pub embodiment: EmbodimentAnchor,  // RULE 004: must be consistent
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct Evidence {
    #[serde(default)]
    pub items: BTreeMap<String, serde_json::Value>,
    #[serde(default)]
    pub proofs: Vec<String>, // URIs/paths to proofs/certs
    #[serde(default)]
    pub notes: Option<String>,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct Intent {
    pub analyst_header: String,   // human/task intent
    pub sovereign_header: String, // governed/skill header
    #[serde(default)]
    pub purpose: Option<String>,
    #[serde(default)]
    pub meta: BTreeMap<String, serde_json::Value>,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct KernelCall {
    pub signature: Signature,
    pub intent: Intent,
    pub route: Route,
    #[serde(default)]
    pub payload: BTreeMap<String, serde_json::Value>,
    #[serde(default)]
    pub evidence: Option<Evidence>,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct KernelResult {
    pub payload: BTreeMap<String, serde_json::Value>,
    pub evidence: Evidence,
    #[serde(default)]
    pub trace: BTreeMap<String, serde_json::Value>,
    #[serde(default)]
    pub ok: bool,
}

/// ---- Minimal shape checks (no policies) ----

#[derive(Debug)]
pub enum ShapeError {
    EmptyId,
    TierTooLow,
    NoOutputs,
    MissingHeaders,
}

pub fn assert_signature_shape(sig: &Signature) -> Result<(), ShapeError> {
    if sig.id.trim().is_empty() {
        return Err(ShapeError::EmptyId);
    }
    if sig.tier < 1 {
        return Err(ShapeError::TierTooLow);
    }
    if sig.outputs.is_empty() {
        return Err(ShapeError::NoOutputs);
    }
    Ok(())
}

pub fn assert_intent_dual_header(intent: &Intent) -> Result<(), ShapeError> {
    if intent.analyst_header.trim().is_empty() || intent.sovereign_header.trim().is_empty() {
        return Err(ShapeError::MissingHeaders);
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn shape_ok() {
        let sig = Signature {
            id: "λ-058".into(),
            tier: 7,
            inputs: vec![],
            outputs: vec![TypeRef { name: "Monad".into(), args: vec![] }],
            laws: vec![],
            embodiment: EmbodimentAnchor { tier: 7, mode: CognitionMode::ENACTED },
        };
        assert_signature_shape(&sig).unwrap();
    }

    #[test]
    fn intent_dual_header_ok() {
        let it = Intent {
            analyst_header: "A".into(),
            sovereign_header: "B".into(),
            purpose: None,
            meta: Default::default(),
        };
        assert_intent_dual_header(&it).unwrap();
    }
}
