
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
