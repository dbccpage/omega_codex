
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct L243Core {
    pub name: String,
}

impl L243Core {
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
    fn test_l243_exists() {
        let core = L243Core::new("test");
        assert!(!core.name.is_empty());
    }
}
