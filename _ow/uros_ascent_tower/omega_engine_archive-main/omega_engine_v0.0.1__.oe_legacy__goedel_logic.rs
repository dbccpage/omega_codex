
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct L214Core {
    pub name: String,
}

impl L214Core {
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
    fn test_l214_exists() {
        let core = L214Core::new("test");
        assert!(!core.name.is_empty());
    }
}
