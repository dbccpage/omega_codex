
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct L299Core {
    pub name: String,
}

impl L299Core {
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
    fn test_l299_exists() {
        let c = L299Core::new("test");
        assert!(!c.name.is_empty());
    }
}
