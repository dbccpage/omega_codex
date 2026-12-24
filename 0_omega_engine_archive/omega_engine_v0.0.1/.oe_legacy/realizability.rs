
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct L234Core {
    pub name: String,
}

impl L234Core {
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
    fn test_l234_exists() {
        let core = L234Core::new("test");
        assert!(!core.name.is_empty());
    }
}
