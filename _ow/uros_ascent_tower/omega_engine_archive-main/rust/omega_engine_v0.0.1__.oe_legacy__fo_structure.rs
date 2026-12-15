
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct L222Core {
    pub name: String,
}

impl L222Core {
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
    fn test_l222_exists() {
        let core = L222Core::new("test");
        assert!(!core.name.is_empty());
    }
}
