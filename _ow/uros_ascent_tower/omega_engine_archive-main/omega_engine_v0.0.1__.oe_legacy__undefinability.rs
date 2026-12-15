
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct L267Core {
    pub name: String,
}

impl L267Core {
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
    fn test_l267_exists() {
        let c = L267Core::new("test");
        assert!(!c.name.is_empty());
    }
}
