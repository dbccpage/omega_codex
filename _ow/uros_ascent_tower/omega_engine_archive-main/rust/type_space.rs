// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l226__type_space.rs bytes=777 sha256=91b1a55f79a2c9f17ccbf551e0a5254148bf1745397059a3ea7957515ba75951
//! # L226 — Type Space — Stone space of complete types (Shelah)
//!
//! Status: Coal (types + key operations, awaiting full implementation).
//!
//! ## Tower bridges
//! ```text
//! See lambdas.yaml for bridge documentation.
//! ```

use serde::{Deserialize, Serialize};

/// Type Space — Stone space of complete types (Shelah) — core type.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct L226Core {
    pub name: String,
}

impl L226Core {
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
    fn test_l226_exists() {
        let core = L226Core::new("test");
        assert!(!core.name.is_empty());
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l226__type_space.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__type_space.rs bytes=457 sha256=173384240799a967eafa8d8758d57e579d4f23d13e09116e33c2753c2dc0df29

use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct L226Core {
    pub name: String,
}

impl L226Core {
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
    fn test_l226_exists() {
        let core = L226Core::new("test");
        assert!(!core.name.is_empty());
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__type_space.rs
