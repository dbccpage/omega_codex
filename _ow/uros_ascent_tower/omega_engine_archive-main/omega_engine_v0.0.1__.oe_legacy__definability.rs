
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct L230Core {
    pub name: String,
}

impl L230Core {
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
    fn test_l230_exists() {
        let core = L230Core::new("test");
        assert!(!core.name.is_empty());
    }
}
