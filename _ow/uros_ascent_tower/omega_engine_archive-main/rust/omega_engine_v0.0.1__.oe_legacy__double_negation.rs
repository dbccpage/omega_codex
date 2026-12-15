
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct L233Core {
    pub name: String,
}

impl L233Core {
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
    fn test_l233_exists() {
        let core = L233Core::new("test");
        assert!(!core.name.is_empty());
    }
}
