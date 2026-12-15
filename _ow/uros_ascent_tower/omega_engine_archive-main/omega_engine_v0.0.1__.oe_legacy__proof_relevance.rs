
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct L239Core {
    pub name: String,
}

impl L239Core {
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
    fn test_l239_exists() {
        let core = L239Core::new("test");
        assert!(!core.name.is_empty());
    }
}
