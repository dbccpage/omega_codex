
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct L256Core {
    pub name: String,
}

impl L256Core {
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
    fn test_l256_exists() {
        let c = L256Core::new("test");
        assert!(!c.name.is_empty());
    }
}
