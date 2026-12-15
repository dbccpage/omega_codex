
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct L205Core {
    pub name: String,
}

impl L205Core {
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
    fn test_l205_exists() {
        let c = L205Core::new("test");
        assert!(!c.name.is_empty());
    }
}
