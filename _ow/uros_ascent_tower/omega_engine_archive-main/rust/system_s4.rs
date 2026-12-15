// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l207__system_s4.rs bytes=671 sha256=9eb216d0e69e0158cba00637760c995bd5ba22cb114608832a05f805957d01f0
//! # L207 — System S4 — reflexive+transitive frames (topological interpretation)
//!
//! ## Tower bridges
//! ```text
//! down → L201 (Kripke Frame), L202 (Kripke Model)
//! up   → See lambdas.yaml
//! ```

use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct L207Core {
    pub name: String,
}

impl L207Core {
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
    fn test_l207_exists() {
        let c = L207Core::new("test");
        assert!(!c.name.is_empty());
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l207__system_s4.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__system_s4.rs bytes=449 sha256=6c98c64b8f24f60f8a8a969c0212c5e3d7f1d4576440a11cd325d363b95b346d

use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct L207Core {
    pub name: String,
}

impl L207Core {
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
    fn test_l207_exists() {
        let c = L207Core::new("test");
        assert!(!c.name.is_empty());
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__system_s4.rs
