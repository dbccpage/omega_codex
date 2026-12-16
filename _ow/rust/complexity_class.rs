// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l280__complexity_class.rs bytes=693 sha256=45f23e379ef1c1fdb6d53d4d817ffe7d994702a548fc371929e87955e77eeac0
//! # L280 — Complexity Classes — P, NP, PSPACE, EXP hierarchy
//!
//! Status: Coal (types + key operations, awaiting full implementation).
//!
//! ## Tower bridges
//! ```text
//! See lambdas.yaml for bridge documentation.
//! ```

use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct L280Core {
    pub name: String,
}

impl L280Core {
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
    fn test_l280_exists() {
        let c = L280Core::new("test");
        assert!(!c.name.is_empty());
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l280__complexity_class.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__complexity_class.rs bytes=449 sha256=06733756eeb940f10ff4f9a9ce6c65ad08f5b37200249f7da31e3594d4620420

use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct L280Core {
    pub name: String,
}

impl L280Core {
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
    fn test_l280_exists() {
        let c = L280Core::new("test");
        assert!(!c.name.is_empty());
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__complexity_class.rs
