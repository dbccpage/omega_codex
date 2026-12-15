
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct L252Core {
    pub name: String,
}

impl L252Core {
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
    fn test_l252_exists() {
        let c = L252Core::new("test");
        assert!(!c.name.is_empty());
    }
}
