
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct L255Core {
    pub name: String,
}

impl L255Core {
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
    fn test_l255_exists() {
        let c = L255Core::new("test");
        assert!(!c.name.is_empty());
    }
}
