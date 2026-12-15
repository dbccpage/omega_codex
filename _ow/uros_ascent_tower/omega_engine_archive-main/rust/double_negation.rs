// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l233__double_negation.rs bytes=807 sha256=0758a9187bc13c1aff6551cd5d790936778949740b05b18a7f19be54d4b586ef
//! # L233 — Double Negation Translation — Gödel-Gentzen embedding CPC ↪ IPC
//!
//! Status: Coal (types + key operations, awaiting full implementation).
//!
//! ## Tower bridges
//! ```text
//! See lambdas.yaml for bridge documentation.
//! ```

use serde::{Deserialize, Serialize};

/// Double Negation Translation — Gödel-Gentzen embedding CPC ↪ IPC — core type.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct L233Core {
    pub name: String,
}

impl L233Core {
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
    fn test_l233_exists() {
        let core = L233Core::new("test");
        assert!(!core.name.is_empty());
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l233__double_negation.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__double_negation.rs bytes=457 sha256=79de9e7ed4d60585c663caa4d4d2636f4cfeccb217b4aebe13092994e30e9c4d

use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct L233Core {
    pub name: String,
}

impl L233Core {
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
    fn test_l233_exists() {
        let core = L233Core::new("test");
        assert!(!core.name.is_empty());
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__double_negation.rs
