
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct L283Core {
    pub name: String,
}

impl L283Core {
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
    fn test_l283_exists() {
        let c = L283Core::new("test");
        assert!(!c.name.is_empty());
    }
}
