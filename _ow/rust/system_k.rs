// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l206__system_k.rs bytes=640 sha256=4d5d2f8399afbde5d430f5316f19134f36d06936840df74a7b97daadff52ef04
//! # L206 — System K — minimal normal modal logic
//!
//! ## Tower bridges
//! ```text
//! down → L201 (Kripke Frame), L202 (Kripke Model)
//! up   → See lambdas.yaml
//! ```

use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct L206Core {
    pub name: String,
}

impl L206Core {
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
    fn test_l206_exists() {
        let c = L206Core::new("test");
        assert!(!c.name.is_empty());
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l206__system_k.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__system_k.rs bytes=449 sha256=69ed3e2b015c441ac4536a9b841befb79ff3dd63de5428408cb5b09534aa7bd3

use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct L206Core {
    pub name: String,
}

impl L206Core {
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
    fn test_l206_exists() {
        let c = L206Core::new("test");
        assert!(!c.name.is_empty());
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__system_k.rs
