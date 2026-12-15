// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l296__saying_showing.rs bytes=699 sha256=26cf217fe036850a546729e824101342e1db2a7b5e0db433bc9014447a829ccb
//! # L296 — Saying vs Showing — metalogical expressibility boundary
//!
//! Status: Coal (types + key operations, awaiting full implementation).
//!
//! ## Tower bridges
//! ```text
//! See lambdas.yaml for bridge documentation.
//! ```

use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct L296Core {
    pub name: String,
}

impl L296Core {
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
    fn test_l296_exists() {
        let c = L296Core::new("test");
        assert!(!c.name.is_empty());
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l296__saying_showing.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__saying_showing.rs bytes=449 sha256=2cc8581f23ab181265d19c3b17f549b7cc119595a4f0cde73491f749572cef9c

use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct L296Core {
    pub name: String,
}

impl L296Core {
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
    fn test_l296_exists() {
        let c = L296Core::new("test");
        assert!(!c.name.is_empty());
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__saying_showing.rs
