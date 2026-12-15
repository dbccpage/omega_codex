
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct L292Core {
    pub name: String,
}

impl L292Core {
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
    fn test_l292_exists() {
        let c = L292Core::new("test");
        assert!(!c.name.is_empty());
    }
}
