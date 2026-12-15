// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l193__t_structure.rs bytes=795 sha256=ce577c6b4cab07a754526df99ea1e9890a44847cdb0c4ffe0cf086a3722b4903
//! # L193 — t-Structures — truncation and heart of stable ∞-categories
//!
//! Status: Coal (types + key operations, awaiting full implementation).
//!
//! ## Tower bridges
//! ```text
//! See lambdas.yaml for bridge documentation.
//! ```

use serde::{Deserialize, Serialize};

/// t-Structures — truncation and heart of stable ∞-categories — core type.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct L193Core {
    pub name: String,
}

impl L193Core {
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
    fn test_l193_exists() {
        let core = L193Core::new("test");
        assert!(!core.name.is_empty());
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l193__t_structure.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__t_structure.rs bytes=457 sha256=8069757d744acd883e213253f0d5f7d472023fcba337358a1f2bf4c9e92bdd92

use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct L193Core {
    pub name: String,
}

impl L193Core {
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
    fn test_l193_exists() {
        let core = L193Core::new("test");
        assert!(!core.name.is_empty());
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__t_structure.rs
