
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct L290Core {
    pub name: String,
}

impl L290Core {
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
    fn test_l290_exists() {
        let c = L290Core::new("test");
        assert!(!c.name.is_empty());
    }
}
