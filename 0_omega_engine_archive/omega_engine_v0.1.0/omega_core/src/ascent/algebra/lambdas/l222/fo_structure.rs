//! # L222 — First-Order Structure — interpretation of a signature
//!
//! Status: Coal (types + key operations, awaiting full implementation).
//!
//! ## Tower bridges
//! ```text
//! See lambdas.yaml for bridge documentation.
//! ```

use serde::{Deserialize, Serialize};

/// First-Order Structure — interpretation of a signature — core type.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct L222Core {
    pub name: String,
}

impl L222Core {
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
    fn test_l222_exists() {
        let core = L222Core::new("test");
        assert!(!core.name.is_empty());
    }
}
