// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l208__system_s5.rs bytes=633 sha256=21242cfbc630bc2c168949d8efe633887cf55dc1e1948d094378d25ac520f951
//! # L208 — System S5 — equivalence frames
//!
//! ## Tower bridges
//! ```text
//! down → L201 (Kripke Frame), L202 (Kripke Model)
//! up   → See lambdas.yaml
//! ```

use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct L208Core {
    pub name: String,
}

impl L208Core {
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
    fn test_l208_exists() {
        let c = L208Core::new("test");
        assert!(!c.name.is_empty());
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l208__system_s5.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__system_s5.rs bytes=449 sha256=6f589c4726849ffcc32a700e81fafd27b267e9414d614a9ca198412dc635f8f7

use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct L208Core {
    pub name: String,
}

impl L208Core {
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
    fn test_l208_exists() {
        let c = L208Core::new("test");
        assert!(!c.name.is_empty());
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__system_s5.rs
