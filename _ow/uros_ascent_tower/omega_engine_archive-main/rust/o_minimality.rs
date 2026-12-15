// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l229__o_minimality.rs bytes=763 sha256=9233c9d340a92c41a86da8c1f4357433baa562919c3c00a4542f28f86e653716
//! # L229 — O-Minimality — tame geometry (Van den Dries)
//!
//! Status: Coal (types + key operations, awaiting full implementation).
//!
//! ## Tower bridges
//! ```text
//! See lambdas.yaml for bridge documentation.
//! ```

use serde::{Deserialize, Serialize};

/// O-Minimality — tame geometry (Van den Dries) — core type.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct L229Core {
    pub name: String,
}

impl L229Core {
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
    fn test_l229_exists() {
        let core = L229Core::new("test");
        assert!(!core.name.is_empty());
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l229__o_minimality.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__o_minimality.rs bytes=457 sha256=c6b016c7f6a1324d2a202282d10df37a2da549a87854c6aab3336cdb1e3335d5

use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct L229Core {
    pub name: String,
}

impl L229Core {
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
    fn test_l229_exists() {
        let core = L229Core::new("test");
        assert!(!core.name.is_empty());
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__o_minimality.rs
