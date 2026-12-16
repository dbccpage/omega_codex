// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l293__language_game.rs bytes=686 sha256=c006580dfce3a2528bb02af554c2306de2960fe801b48af2330a5fca6851c891
//! # L293 — Language Games — meaning as use in context
//!
//! Status: Coal (types + key operations, awaiting full implementation).
//!
//! ## Tower bridges
//! ```text
//! See lambdas.yaml for bridge documentation.
//! ```

use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct L293Core {
    pub name: String,
}

impl L293Core {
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
    fn test_l293_exists() {
        let c = L293Core::new("test");
        assert!(!c.name.is_empty());
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l293__language_game.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__language_game.rs bytes=449 sha256=3fb23f6ca289b97181f16a05f028052d2dc7acb1737881344a3664a42b569be2

use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct L293Core {
    pub name: String,
}

impl L293Core {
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
    fn test_l293_exists() {
        let c = L293Core::new("test");
        assert!(!c.name.is_empty());
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__language_game.rs
