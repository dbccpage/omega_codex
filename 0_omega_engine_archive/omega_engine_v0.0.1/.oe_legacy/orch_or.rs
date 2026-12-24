
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct L287Core {
    pub name: String,
}

impl L287Core {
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
    fn test_l287_exists() {
        let c = L287Core::new("test");
        assert!(!c.name.is_empty());
    }
}
