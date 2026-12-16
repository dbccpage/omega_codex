// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l276__busy_beaver.rs bytes=709 sha256=256f034d5c67f36890544dac9487a24c3aa2524802ba69595741867d059ad664
//! # L276 — Busy Beaver — Σ(n), Rado's fastest-growing uncomputable function
//!
//! Status: Coal (types + key operations, awaiting full implementation).
//!
//! ## Tower bridges
//! ```text
//! See lambdas.yaml for bridge documentation.
//! ```

use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct L276Core {
    pub name: String,
}

impl L276Core {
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
    fn test_l276_exists() {
        let c = L276Core::new("test");
        assert!(!c.name.is_empty());
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l276__busy_beaver.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__busy_beaver.rs bytes=449 sha256=4bdcfa7551aec12dc4c94f5930ede8aa79c4e2534e333753332d15b303b07616

use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct L276Core {
    pub name: String,
}

impl L276Core {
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
    fn test_l276_exists() {
        let c = L276Core::new("test");
        assert!(!c.name.is_empty());
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__busy_beaver.rs
