
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct L212Core {
    pub name: String,
}

impl L212Core {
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
    fn test_l212_exists() {
        let core = L212Core::new("test");
        assert!(!core.name.is_empty());
    }
}
