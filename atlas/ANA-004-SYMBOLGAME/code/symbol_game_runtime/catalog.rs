//! The prompt anti-pattern / healthy-operation catalog, read from JSON.
//!
//! The data lives in `catalog/prompt_operads.v1.json` and is embedded at build
//! time, so a deployed binary carries exactly the catalog it was built with.
//! AuthorityEffect: None.

use serde::Deserialize;

pub const CATALOG_JSON: &str = include_str!("catalog/prompt_operads.v1.json");
pub const REVIEW_CHECKS_JSON: &str = include_str!("catalog/review_checks.v1.json");
pub const WORK_PRICES_JSON: &str = include_str!("catalog/work_prices.v1.json");

#[derive(Debug, Clone, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Catalog {
    pub schema_version: String,
    pub authority_effect: String,
    pub scope: String,
    pub duality: String,
    pub colours: Vec<ColourDef>,
    pub anti_patterns: Vec<AntiPattern>,
    pub healthy_operations: Vec<HealthyOperation>,
}

#[derive(Debug, Clone, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ColourDef {
    pub id: String,
    pub description: String,
    pub cues: Vec<String>,
}

#[derive(Debug, Clone, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct OpposedPair {
    pub left: Vec<String>,
    pub right: Vec<String>,
    pub label: String,
}

#[derive(Debug, Clone, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct AntiPattern {
    pub id: String,
    pub name: String,
    pub kind: String,
    pub weight: u64,
    pub pfp_class: Option<String>,
    pub explanation: String,
    #[serde(default)]
    pub pairs: Vec<OpposedPair>,
    #[serde(default)]
    pub triggers: Vec<String>,
    #[serde(default)]
    pub phrases: Vec<String>,
    #[serde(default)]
    pub unless: Vec<String>,
    #[serde(default)]
    pub min_distinct: Option<usize>,
    pub healthy: String,
}

#[derive(Debug, Clone, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct HealthyOperation {
    pub id: String,
    pub name: String,
    pub proposal: String,
}

const KINDS: [&str; 6] = [
    "opposed_pair",
    "negation_reuse",
    "phrase",
    "phrase_without",
    "count_distinct",
    "absent",
];

impl Catalog {
    /// Parse and check internal references. A malformed catalog is refused,
    /// never partially loaded.
    pub fn parse(text: &str) -> Result<Self, String> {
        let catalog: Catalog =
            serde_json::from_str(text).map_err(|e| format!("CATALOG_INVALID: {e}"))?;
        if catalog.authority_effect != "None" {
            return Err("CATALOG_INVALID: authority_effect must be None".into());
        }
        for ap in &catalog.anti_patterns {
            if !KINDS.contains(&ap.kind.as_str()) {
                return Err(format!(
                    "CATALOG_INVALID: {} has unknown kind {}",
                    ap.id, ap.kind
                ));
            }
            if catalog.healthy(&ap.healthy).is_none() {
                return Err(format!(
                    "CATALOG_INVALID: {} names missing {}",
                    ap.id, ap.healthy
                ));
            }
            if ap.weight == 0 {
                return Err(format!("CATALOG_INVALID: {} has zero weight", ap.id));
            }
        }
        if !catalog.colours.iter().any(|c| c.id == "Task") {
            return Err("CATALOG_INVALID: default colour Task missing".into());
        }
        Ok(catalog)
    }

    pub fn embedded() -> Result<Self, String> {
        Self::parse(CATALOG_JSON)
    }

    pub fn healthy(&self, id: &str) -> Option<&HealthyOperation> {
        self.healthy_operations.iter().find(|h| h.id == id)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn embedded_catalog_parses_and_every_anti_pattern_has_a_dual() {
        let catalog = Catalog::embedded().expect("catalog");
        assert_eq!(catalog.schema_version, "omega.pfp.prompt-operads.v1");
        assert!(!catalog.anti_patterns.is_empty());
        for ap in &catalog.anti_patterns {
            assert!(catalog.healthy(&ap.healthy).is_some(), "{}", ap.id);
        }
    }

    #[test]
    fn a_dangling_dual_is_refused() {
        let broken =
            CATALOG_JSON.replace("\"healthy\": \"HP_PROMPT_001\"", "\"healthy\": \"HP_NOPE\"");
        assert!(Catalog::parse(&broken).unwrap_err().contains("HP_NOPE"));
    }
}
