
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct L278Core {
    pub name: String,
}

impl L278Core {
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
    fn test_l278_exists() {
        let c = L278Core::new("test");
        assert!(!c.name.is_empty());
    }
}
