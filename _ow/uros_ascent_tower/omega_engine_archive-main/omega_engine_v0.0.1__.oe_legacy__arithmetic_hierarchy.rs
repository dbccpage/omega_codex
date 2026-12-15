
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct L270Core {
    pub name: String,
}

impl L270Core {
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
    fn test_l270_exists() {
        let c = L270Core::new("test");
        assert!(!c.name.is_empty());
    }
}
