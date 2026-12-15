
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct L268Core {
    pub name: String,
}

impl L268Core {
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
    fn test_l268_exists() {
        let c = L268Core::new("test");
        assert!(!c.name.is_empty());
    }
}
