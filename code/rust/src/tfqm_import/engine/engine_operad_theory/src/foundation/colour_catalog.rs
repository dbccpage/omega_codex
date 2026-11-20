//! The one operad colour catalog (`catalog/operad_colours.v1.json`).
//!
//! Every colour name used by an operad in the estate is listed in that file,
//! either in a closed family (owned by the code named in the family's `owner`
//! field) or as a declared extension carrying the files that use it. Any other
//! name is refused by name with `UNDECLARED_COLOUR`. The file's SHA-256 is
//! pinned by a test, so an admission is always a reviewed change.
//!
//! AuthorityEffect: None.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use std::sync::OnceLock;

use serde::Deserialize;
use sha2::{Digest, Sha256};

/// The embedded catalog bytes.
pub const COLOUR_CATALOG_JSON: &str = include_str!("../catalog/operad_colours.v1.json");

/// Schema the catalog must declare.
pub const COLOUR_CATALOG_SCHEMA: &str = "omega.operad.colour-catalog.v1";

/// One closed family of colours.
#[derive(Debug, Clone, PartialEq, Eq, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ColourFamily {
    pub owner: String,
    pub colours: Vec<String>,
}

/// One colour admitted outside every family.
#[derive(Debug, Clone, PartialEq, Eq, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct DeclaredExtension {
    pub id: String,
    pub declared_on: String,
    pub used_in: Vec<String>,
}

/// The parsed catalog.
#[derive(Debug, Clone, PartialEq, Eq, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ColourCatalog {
    pub schema: String,
    pub authority_effect: String,
    pub scope: String,
    pub admission_rule: String,
    pub families: BTreeMap<String, ColourFamily>,
    pub declared_extensions: Vec<DeclaredExtension>,
}

/// Why a colour or the catalog itself was refused.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ColourCatalogRefusal {
    /// The name is in no family and is not a declared extension.
    UndeclaredColour { name: String },
    /// The embedded catalog is malformed.
    CatalogInvalid { detail: String },
}

impl fmt::Display for ColourCatalogRefusal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::UndeclaredColour { name } => write!(
                f,
                "UNDECLARED_COLOUR: '{name}' is not in the operad colour catalog \
                 (engine_operad_theory/src/catalog/operad_colours.v1.json); \
                 declare it there as an extension"
            ),
            Self::CatalogInvalid { detail } => write!(f, "COLOUR_CATALOG_INVALID: {detail}"),
        }
    }
}

impl std::error::Error for ColourCatalogRefusal {}

fn is_colour_identifier(name: &str) -> bool {
    let mut chars = name.chars();
    matches!(chars.next(), Some(c) if c.is_ascii_alphabetic())
        && chars.all(|c| c.is_ascii_alphanumeric() || c == '_')
}

fn check_name(name: &str, locus: &str) -> Result<(), ColourCatalogRefusal> {
    if is_colour_identifier(name) {
        Ok(())
    } else {
        Err(ColourCatalogRefusal::CatalogInvalid {
            detail: format!("{locus}: '{name}' is not an ASCII identifier"),
        })
    }
}

impl ColourCatalog {
    /// Parse and validate catalog text.
    pub fn parse(text: &str) -> Result<Self, ColourCatalogRefusal> {
        let catalog: Self =
            serde_json::from_str(text).map_err(|e| ColourCatalogRefusal::CatalogInvalid {
                detail: e.to_string(),
            })?;
        catalog.validate()?;
        Ok(catalog)
    }

    fn validate(&self) -> Result<(), ColourCatalogRefusal> {
        let invalid = |detail: String| Err(ColourCatalogRefusal::CatalogInvalid { detail });
        if self.schema != COLOUR_CATALOG_SCHEMA {
            return invalid(format!(
                "schema is '{}', expected '{COLOUR_CATALOG_SCHEMA}'",
                self.schema
            ));
        }
        if self.authority_effect != "None" {
            return invalid(format!(
                "authority_effect is '{}', expected 'None'",
                self.authority_effect
            ));
        }
        if self.families.is_empty() {
            return invalid("no families".to_owned());
        }
        let mut in_families = BTreeSet::new();
        for (family, entry) in &self.families {
            if entry.colours.is_empty() {
                return invalid(format!("family '{family}' is empty"));
            }
            let mut seen = BTreeSet::new();
            for name in &entry.colours {
                check_name(name, &format!("family '{family}'"))?;
                if !seen.insert(name.as_str()) {
                    return invalid(format!("family '{family}' lists '{name}' twice"));
                }
                in_families.insert(name.as_str());
            }
        }
        let mut extensions = BTreeSet::new();
        for ext in &self.declared_extensions {
            check_name(&ext.id, "declared_extensions")?;
            if in_families.contains(ext.id.as_str()) {
                return invalid(format!("extension '{}' is already in a family", ext.id));
            }
            if !extensions.insert(ext.id.as_str()) {
                return invalid(format!("extension '{}' is declared twice", ext.id));
            }
            if ext.used_in.is_empty() {
                return invalid(format!("extension '{}' names no file that uses it", ext.id));
            }
            if ext.declared_on.len() != 10 {
                return invalid(format!(
                    "extension '{}' declared_on is not YYYY-MM-DD",
                    ext.id
                ));
            }
        }
        Ok(())
    }

    /// The colours of one family, in catalog order.
    pub fn family(&self, name: &str) -> Option<&[String]> {
        self.families.get(name).map(|f| f.colours.as_slice())
    }

    /// Every admitted name: family colours and declared extensions.
    pub fn admitted(&self) -> BTreeSet<&str> {
        self.families
            .values()
            .flat_map(|f| f.colours.iter().map(String::as_str))
            .chain(self.declared_extensions.iter().map(|e| e.id.as_str()))
            .collect()
    }

    /// Admit `name`, or refuse it by name.
    pub fn admit(&self, name: &str) -> Result<(), ColourCatalogRefusal> {
        let listed = self
            .families
            .values()
            .any(|f| f.colours.iter().any(|c| c == name))
            || self.declared_extensions.iter().any(|e| e.id == name);
        if listed {
            Ok(())
        } else {
            Err(ColourCatalogRefusal::UndeclaredColour {
                name: name.to_owned(),
            })
        }
    }
}

/// The embedded catalog, parsed once.
pub fn colour_catalog() -> Result<&'static ColourCatalog, ColourCatalogRefusal> {
    static CATALOG: OnceLock<Result<ColourCatalog, ColourCatalogRefusal>> = OnceLock::new();
    CATALOG
        .get_or_init(|| ColourCatalog::parse(COLOUR_CATALOG_JSON))
        .as_ref()
        .map_err(Clone::clone)
}

/// Admit `name` against the embedded catalog.
pub fn admit_colour(name: &str) -> Result<(), ColourCatalogRefusal> {
    colour_catalog()?.admit(name)
}

/// Lower-case hex SHA-256 of the embedded catalog bytes.
pub fn colour_catalog_sha256() -> String {
    hex::encode(Sha256::digest(COLOUR_CATALOG_JSON.as_bytes()))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn embedded_catalog_parses() {
        let catalog = colour_catalog().expect("embedded catalog");
        assert!(catalog.admit("Code").is_ok());
        assert!(catalog.admit("TorusBox5D").is_ok());
    }

    #[test]
    fn undeclared_colour_is_refused_by_name() {
        let refusal = admit_colour("Equaton").expect_err("typo must be refused");
        assert_eq!(
            refusal,
            ColourCatalogRefusal::UndeclaredColour {
                name: "Equaton".into()
            }
        );
        assert!(refusal
            .to_string()
            .starts_with("UNDECLARED_COLOUR: 'Equaton'"));
    }

    #[test]
    fn malformed_catalogs_are_refused() {
        let base: serde_json::Value = serde_json::from_str(COLOUR_CATALOG_JSON).unwrap();
        let mutate = |f: &dyn Fn(&mut serde_json::Value)| {
            let mut v = base.clone();
            f(&mut v);
            ColourCatalog::parse(&v.to_string())
        };
        assert!(mutate(&|v| v["schema"] = "x".into()).is_err());
        assert!(mutate(&|v| v["authority_effect"] = "Grant".into()).is_err());
        assert!(
            mutate(&|v| v["families"]["prompt"]["colours"] = serde_json::json!(["A", "A"]))
                .is_err()
        );
        assert!(
            mutate(&|v| v["families"]["prompt"]["colours"] = serde_json::json!(["1bad"])).is_err()
        );
        assert!(mutate(&|v| v["families"]["prompt"]["colours"] = serde_json::json!([])).is_err());
        assert!(mutate(&|v| v["declared_extensions"][0]["id"] = "Code".into()).is_err());
        assert!(
            mutate(&|v| v["declared_extensions"][0]["used_in"] = serde_json::json!([])).is_err()
        );
        assert!(mutate(&|v| v["declared_extensions"][0]["declared_on"] = "soon".into()).is_err());
        assert!(mutate(&|v| v["extra"] = 1.into()).is_err());
        let dup = base["declared_extensions"][0].clone();
        assert!(mutate(&|v| v["declared_extensions"]
            .as_array_mut()
            .unwrap()
            .push(dup.clone()))
        .is_err());
    }
}
