// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l196__segal_space.rs bytes=757 sha256=b5fd58f771eaa6d9bc90ddaae3e2c39ae484d9e06cdab5ed8b4da1821db37840
//! # L196 — Segal Spaces (bisimplicial Segal condition)
//!
//! Status: Coal (types + key operations, awaiting full implementation).
//!
//! ## Tower bridges
//! ```text
//! See lambdas.yaml for bridge documentation.
//! ```

use serde::{Deserialize, Serialize};

/// Segal Spaces (bisimplicial Segal condition) — core type.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct L196Core {
    pub name: String,
}

impl L196Core {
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
    fn test_l196_exists() {
        let core = L196Core::new("test");
        assert!(!core.name.is_empty());
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l196__segal_space.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__segal_space.rs bytes=457 sha256=28b74ff7f038173934d9d04c2bf1c798489ba01d2c701debd87235867b0112ea

use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct L196Core {
    pub name: String,
}

impl L196Core {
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
    fn test_l196_exists() {
        let core = L196Core::new("test");
        assert!(!core.name.is_empty());
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__segal_space.rs
