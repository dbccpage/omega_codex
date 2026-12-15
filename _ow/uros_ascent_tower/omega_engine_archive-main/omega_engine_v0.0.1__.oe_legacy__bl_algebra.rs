
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct L217Core {
    pub name: String,
}

impl L217Core {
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
    fn test_l217_exists() {
        let core = L217Core::new("test");
        assert!(!core.name.is_empty());
    }
}
