// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l230__definability.rs bytes=803 sha256=96ee2ee516e177087ca9544939bbed6e55aeb188b46a43779dbd44ecbed808c0
//! # L230 — Definability — Beth theorem (implicit → explicit definability)
//!
//! Status: Coal (types + key operations, awaiting full implementation).
//!
//! ## Tower bridges
//! ```text
//! See lambdas.yaml for bridge documentation.
//! ```

use serde::{Deserialize, Serialize};

/// Definability — Beth theorem (implicit → explicit definability) — core type.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct L230Core {
    pub name: String,
}

impl L230Core {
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
    fn test_l230_exists() {
        let core = L230Core::new("test");
        assert!(!core.name.is_empty());
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l230__definability.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__definability.rs bytes=457 sha256=565db5e2a6cd62bcbea6ff6bdf321dc01c579305e5a7bb65cccf8f39fe0ce4de

use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct L230Core {
    pub name: String,
}

impl L230Core {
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
    fn test_l230_exists() {
        let core = L230Core::new("test");
        assert!(!core.name.is_empty());
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__definability.rs
