
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct L208Core {
    pub name: String,
}

impl L208Core {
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
    fn test_l208_exists() {
        let c = L208Core::new("test");
        assert!(!c.name.is_empty());
    }
}
