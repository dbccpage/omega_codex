
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct L282Core {
    pub name: String,
}

impl L282Core {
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
    fn test_l282_exists() {
        let c = L282Core::new("test");
        assert!(!c.name.is_empty());
    }
}
