
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct L237Core {
    pub name: String,
}

impl L237Core {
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
    fn test_l237_exists() {
        let core = L237Core::new("test");
        assert!(!core.name.is_empty());
    }
}
