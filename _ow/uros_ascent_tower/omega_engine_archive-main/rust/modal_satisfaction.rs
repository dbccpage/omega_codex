// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l205__modal_satisfaction.rs bytes=661 sha256=5f86f97c58ec208bb778dd8b9ce2b2a7ef95739df75917edb705507041823335
//! # L205 — Modal Satisfaction — recursive truth definition M,w ⊨ φ
//!
//! ## Tower bridges
//! ```text
//! down → L201 (Kripke Frame), L202 (Kripke Model)
//! up   → See lambdas.yaml
//! ```

use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct L205Core {
    pub name: String,
}

impl L205Core {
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
    fn test_l205_exists() {
        let c = L205Core::new("test");
        assert!(!c.name.is_empty());
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l205__modal_satisfaction.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__modal_satisfaction.rs bytes=449 sha256=2fcb451553ce19c30ab4db91efd83365bae2aed53c39213f786b264eaed69371

use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct L205Core {
    pub name: String,
}

impl L205Core {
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
    fn test_l205_exists() {
        let c = L205Core::new("test");
        assert!(!c.name.is_empty());
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__modal_satisfaction.rs
