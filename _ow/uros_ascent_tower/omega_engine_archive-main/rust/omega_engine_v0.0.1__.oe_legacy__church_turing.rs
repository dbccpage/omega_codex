
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct L273Core {
    pub name: String,
}

impl L273Core {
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
    fn test_l273_exists() {
        let c = L273Core::new("test");
        assert!(!c.name.is_empty());
    }
}
