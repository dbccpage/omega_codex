
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct L245Core {
    pub name: String,
}

impl L245Core {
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
    fn test_l245_exists() {
        let core = L245Core::new("test");
        assert!(!core.name.is_empty());
    }
}
