
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct L244Core {
    pub name: String,
}

impl L244Core {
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
    fn test_l244_exists() {
        let core = L244Core::new("test");
        assert!(!core.name.is_empty());
    }
}
