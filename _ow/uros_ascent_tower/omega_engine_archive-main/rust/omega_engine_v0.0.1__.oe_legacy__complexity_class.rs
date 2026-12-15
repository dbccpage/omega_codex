
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct L280Core {
    pub name: String,
}

impl L280Core {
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
    fn test_l280_exists() {
        let c = L280Core::new("test");
        assert!(!c.name.is_empty());
    }
}
