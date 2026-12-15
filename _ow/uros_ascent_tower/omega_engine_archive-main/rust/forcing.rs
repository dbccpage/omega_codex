// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l260__forcing.rs bytes=692 sha256=64f1c8ffd905f1bd0276396aff90bb508e3e73fd9ce5f1765dbc47f3c23a08c2
//! # L260 — Forcing — Cohen's method for independence proofs
//!
//! Status: Coal (types + key operations, awaiting full implementation).
//!
//! ## Tower bridges
//! ```text
//! See lambdas.yaml for bridge documentation.
//! ```

use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct L260Core {
    pub name: String,
}

impl L260Core {
    pub fn new(name: &str) -> Self {
        Self {
            name: name.to_string(),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn test_l260_exists() {
        let c = L260Core::new("test");
        assert!(!c.name.is_empty());
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l260__forcing.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__forcing.rs bytes=449 sha256=8955e76aa54c56b4027486ea24e0890dbdbdc71f73972a818322cde9c62bedb6

use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct L260Core {
    pub name: String,
}

impl L260Core {
    pub fn new(name: &str) -> Self {
        Self {
            name: name.to_string(),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn test_l260_exists() {
        let c = L260Core::new("test");
        assert!(!c.name.is_empty());
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__forcing.rs
