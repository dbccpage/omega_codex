// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l239__proof_relevance.rs bytes=795 sha256=3d7cb1bf196c41e8249bceded1aa04b2e4890bba48a2eaeabd141a0a2b489bd8
//! # L239 — Proof Relevance — proofs as first-class mathematical objects
//!
//! Status: Coal (types + key operations, awaiting full implementation).
//!
//! ## Tower bridges
//! ```text
//! See lambdas.yaml for bridge documentation.
//! ```

use serde::{Deserialize, Serialize};

/// Proof Relevance — proofs as first-class mathematical objects — core type.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct L239Core {
    pub name: String,
}

impl L239Core {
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
    fn test_l239_exists() {
        let core = L239Core::new("test");
        assert!(!core.name.is_empty());
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l239__proof_relevance.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__proof_relevance.rs bytes=457 sha256=34d809fa734fadc39e7dfed64e1da47791547e31e8d1b4490253c5e1d40aa185

use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct L239Core {
    pub name: String,
}

impl L239Core {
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
    fn test_l239_exists() {
        let core = L239Core::new("test");
        assert!(!core.name.is_empty());
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__proof_relevance.rs
