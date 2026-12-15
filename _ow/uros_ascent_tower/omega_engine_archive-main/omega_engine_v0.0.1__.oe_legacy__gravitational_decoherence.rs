
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct L284Core {
    pub name: String,
}

impl L284Core {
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
    fn test_l284_exists() {
        let c = L284Core::new("test");
        assert!(!c.name.is_empty());
    }
}
