
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct L228Core {
    pub name: String,
}

impl L228Core {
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
    fn test_l228_exists() {
        let core = L228Core::new("test");
        assert!(!core.name.is_empty());
    }
}
