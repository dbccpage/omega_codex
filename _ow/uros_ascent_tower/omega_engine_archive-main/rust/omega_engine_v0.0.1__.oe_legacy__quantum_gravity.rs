
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct L289Core {
    pub name: String,
}

impl L289Core {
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
    fn test_l289_exists() {
        let c = L289Core::new("test");
        assert!(!c.name.is_empty());
    }
}
