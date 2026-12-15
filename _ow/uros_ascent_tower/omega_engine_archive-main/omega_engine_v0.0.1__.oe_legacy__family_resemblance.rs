
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct L295Core {
    pub name: String,
}

impl L295Core {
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
    fn test_l295_exists() {
        let c = L295Core::new("test");
        assert!(!c.name.is_empty());
    }
}
