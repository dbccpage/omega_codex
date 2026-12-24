
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct L288Core {
    pub name: String,
}

impl L288Core {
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
    fn test_l288_exists() {
        let c = L288Core::new("test");
        assert!(!c.name.is_empty());
    }
}
