
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct L269Core {
    pub name: String,
}

impl L269Core {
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
    fn test_l269_exists() {
        let c = L269Core::new("test");
        assert!(!c.name.is_empty());
    }
}
