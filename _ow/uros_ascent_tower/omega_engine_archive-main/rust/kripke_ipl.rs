// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l232__kripke_ipl.rs bytes=793 sha256=d0c72e4ea3497a0867492e193f586c34f86e780d37b7f2dcafd37198d686113a
//! # L232 — Kripke Semantics for IPL — monotone valuations on preorders
//!
//! Status: Coal (types + key operations, awaiting full implementation).
//!
//! ## Tower bridges
//! ```text
//! See lambdas.yaml for bridge documentation.
//! ```

use serde::{Deserialize, Serialize};

/// Kripke Semantics for IPL — monotone valuations on preorders — core type.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct L232Core {
    pub name: String,
}

impl L232Core {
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
    fn test_l232_exists() {
        let core = L232Core::new("test");
        assert!(!core.name.is_empty());
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l232__kripke_ipl.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__kripke_ipl.rs bytes=457 sha256=cedafd53b24dfe0c8f816bbc00717787b08cc2d291ee1eab8a8fdeef7da87e46

use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct L232Core {
    pub name: String,
}

impl L232Core {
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
    fn test_l232_exists() {
        let core = L232Core::new("test");
        assert!(!core.name.is_empty());
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__kripke_ipl.rs
