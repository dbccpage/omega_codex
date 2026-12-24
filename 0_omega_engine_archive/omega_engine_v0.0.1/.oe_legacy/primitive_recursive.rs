
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct L262Core {
    pub name: String,
}

impl L262Core {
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
    fn test_l262_exists() {
        let c = L262Core::new("test");
        assert!(!c.name.is_empty());
    }
}
