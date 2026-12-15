//! --- yaml
//! title: meta9_rules
//! file_name: lib.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/meta9_rules/lib.rs
//! status: Goo
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! ---
use crate::meta10_axioms::{
    assert_intent_dual_header, assert_signature_shape, CognitionMode, Intent, Signature,
};
use serde::{Deserialize, Serialize};
use std::collections::HashMap;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize, Default)]
#[serde(rename_all = "UPPERCASE")]
pub enum Severity {
    #[default]
    ERROR,
    WARN,
    INFO,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct Issue {
    pub code: String,          // e.g., "RULE_004"
    pub message: String,
    pub subject: String,       // e.g., "λ-058" or "intent"
    #[serde(default)]
    pub severity: Severity,    // default: ERROR
    #[serde(default)]
    pub details: Option<serde_json::Value>,
}

impl Default for Issue {
    fn default() -> Self {
        Self {
            code: "GENERIC".into(),
            message: String::new(),
            subject: String::new(),
            severity: Severity::ERROR,
            details: None,
        }
    }
}

/// ---------- RULE 004: Embodiment governance ----------
/// Policy is injected via `tier_to_mode`.
pub fn validate_rule_004(sig: &Signature, tier_to_mode: &HashMap<u32, CognitionMode>) -> Vec<Issue> {
    let mut issues = Vec::new();

    if let Err(e) = assert_signature_shape(sig) {
        issues.push(Issue {
            code: "SHAPE".into(),
            message: format!("Invalid signature shape: {:?}", e),
            subject: sig.id.clone(),
            severity: Severity::ERROR,
            details: None,
        });
        return issues;
    }

    match tier_to_mode.get(&sig.tier) {
        None => issues.push(Issue {
            code: "RULE_004".into(),
            message: format!("No embodiment policy configured for tier={}", sig.tier),
            subject: sig.id.clone(),
            severity: Severity::WARN,
            details: None,
        }),
        Some(expected) => {
            let actual = sig.embodiment.mode;
            if &actual != expected {
                issues.push(Issue {
                    code: "RULE_004".into(),
                    message: format!(
                        "Embodiment mismatch for tier={}: expected {:?}, got {:?}",
                        sig.tier, expected, actual
                    ),
                    subject: sig.id.clone(),
                    severity: Severity::ERROR,
                    details: Some(serde_json::json!({
                        "expected": format!("{:?}", expected),
                        "actual": format!("{:?}", actual)
                    })),
                });
            }
        }
    }

    issues
}

/// ---------- RULE 009: Dual-Header Protocol ----------
pub fn validate_rule_009(intent_like: &Intent) -> Vec<Issue> {
    let mut issues = Vec::new();
    if let Err(e) = assert_intent_dual_header(intent_like) {
        issues.push(Issue {
            code: "RULE_009".into(),
            message: format!("Dual-Header violation: {:?}", e),
            subject: "intent".into(),
            severity: Severity::ERROR,
            details: None,
        });
    }
    issues
}

/// ---------- Composite signature validator ----------
pub fn validate_signature(sig: &Signature, tier_to_mode: &HashMap<u32, CognitionMode>) -> Vec<Issue> {
    let mut issues = Vec::new();
    issues.extend(validate_rule_004(sig, tier_to_mode));
    // Add more Meta9 rules as they crystallize
    issues
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::meta10_axioms::{CognitionMode, EmbodimentAnchor, Signature, TypeRef};

    #[test]
    fn rule004_mismatch_is_error() {
        let sig = Signature {
            id: "λ-058".into(),
            tier: 7,
            inputs: vec![],
            outputs: vec![TypeRef { name: "Monad".into(), args: vec![] }],
            laws: vec![],
            embodiment: EmbodimentAnchor { tier: 7, mode: CognitionMode::EMBEDDED },
        };
        let mut policy = HashMap::new();
        policy.insert(7u32, CognitionMode::ENACTED);

        let issues = validate_rule_004(&sig, &policy);
        assert!(issues.iter().any(|i| i.severity == Severity::ERROR));
    }
}
