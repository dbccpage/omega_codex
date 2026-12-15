
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct L298Core {
    pub name: String,
}

impl L298Core {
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
    fn test_l298_exists() {
        let c = L298Core::new("test");
        assert!(!c.name.is_empty());
    }
}
