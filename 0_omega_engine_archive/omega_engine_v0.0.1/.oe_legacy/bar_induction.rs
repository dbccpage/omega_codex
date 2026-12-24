
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct L238Core {
    pub name: String,
}

impl L238Core {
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
    fn test_l238_exists() {
        let core = L238Core::new("test");
        assert!(!core.name.is_empty());
    }
}
