
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct L293Core {
    pub name: String,
}

impl L293Core {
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
    fn test_l293_exists() {
        let c = L293Core::new("test");
        assert!(!c.name.is_empty());
    }
}
