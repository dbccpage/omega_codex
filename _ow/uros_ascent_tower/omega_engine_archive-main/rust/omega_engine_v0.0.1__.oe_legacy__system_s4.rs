
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct L207Core {
    pub name: String,
}

impl L207Core {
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
    fn test_l207_exists() {
        let c = L207Core::new("test");
        assert!(!c.name.is_empty());
    }
}
