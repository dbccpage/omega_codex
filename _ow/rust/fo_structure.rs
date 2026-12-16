// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l222__fo_structure.rs bytes=781 sha256=34a90d33c0c173b52ef95be38635d1e25c47d7586ade5f780f934a8d38a1e7d4
//! # L222 — First-Order Structure — interpretation of a signature
//!
//! Status: Coal (types + key operations, awaiting full implementation).
//!
//! ## Tower bridges
//! ```text
//! See lambdas.yaml for bridge documentation.
//! ```

use serde::{Deserialize, Serialize};

/// First-Order Structure — interpretation of a signature — core type.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct L222Core {
    pub name: String,
}

impl L222Core {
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
    fn test_l222_exists() {
        let core = L222Core::new("test");
        assert!(!core.name.is_empty());
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l222__fo_structure.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__fo_structure.rs bytes=457 sha256=3a32ab1ed19365f6492e08513a3f827328f895a9b5e066be40b1f25607759b9a

use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct L222Core {
    pub name: String,
}

impl L222Core {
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
    fn test_l222_exists() {
        let core = L222Core::new("test");
        assert!(!core.name.is_empty());
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__fo_structure.rs
