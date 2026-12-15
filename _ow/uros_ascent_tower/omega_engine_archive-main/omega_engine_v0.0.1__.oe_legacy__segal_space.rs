
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct L196Core {
    pub name: String,
}

impl L196Core {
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
    fn test_l196_exists() {
        let core = L196Core::new("test");
        assert!(!core.name.is_empty());
    }
}
