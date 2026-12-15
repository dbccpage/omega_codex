
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct L210Core {
    pub name: String,
}

impl L210Core {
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
    fn test_l210_exists() {
        let c = L210Core::new("test");
        assert!(!c.name.is_empty());
    }
}
