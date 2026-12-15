// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l237__choice_sequence.rs bytes=769 sha256=4aa89a9fc44f9c877129ffef89b7c79f7bcbdc2bc4207123b82723e40448678f
//! # L237 — Choice Sequences — Brouwer continuity principle
//!
//! Status: Coal (types + key operations, awaiting full implementation).
//!
//! ## Tower bridges
//! ```text
//! See lambdas.yaml for bridge documentation.
//! ```

use serde::{Deserialize, Serialize};

/// Choice Sequences — Brouwer continuity principle — core type.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct L237Core {
    pub name: String,
}

impl L237Core {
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
    fn test_l237_exists() {
        let core = L237Core::new("test");
        assert!(!core.name.is_empty());
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l237__choice_sequence.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__choice_sequence.rs bytes=457 sha256=21abf40d776c16fbd9190ff26b3a99c132f0e2a709fd35c5c4ef4940be3fa2b5

use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct L237Core {
    pub name: String,
}

impl L237Core {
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
    fn test_l237_exists() {
        let core = L237Core::new("test");
        assert!(!core.name.is_empty());
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__choice_sequence.rs
