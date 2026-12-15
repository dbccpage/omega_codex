
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct L258Core {
    pub name: String,
}

impl L258Core {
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
    fn test_l258_exists() {
        let c = L258Core::new("test");
        assert!(!c.name.is_empty());
    }
}
