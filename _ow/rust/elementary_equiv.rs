// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l224__elementary_equiv.rs bytes=773 sha256=8a06079a46812a80bf043d8193e75a95737028eeae4243d0a16cf66f37966c71
//! # L224 — Elementary Equivalence — M ≡ N (same FO theory)
//!
//! Status: Coal (types + key operations, awaiting full implementation).
//!
//! ## Tower bridges
//! ```text
//! See lambdas.yaml for bridge documentation.
//! ```

use serde::{Deserialize, Serialize};

/// Elementary Equivalence — M ≡ N (same FO theory) — core type.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct L224Core {
    pub name: String,
}

impl L224Core {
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
    fn test_l224_exists() {
        let core = L224Core::new("test");
        assert!(!core.name.is_empty());
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l224__elementary_equiv.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__elementary_equiv.rs bytes=457 sha256=b2922ebc4846393c8473f44545ee8128250743f4ba25e2ee9a527cdbedfc3870

use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct L224Core {
    pub name: String,
}

impl L224Core {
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
    fn test_l224_exists() {
        let core = L224Core::new("test");
        assert!(!core.name.is_empty());
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__elementary_equiv.rs
