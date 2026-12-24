
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct L193Core {
    pub name: String,
}

impl L193Core {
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
    fn test_l193_exists() {
        let core = L193Core::new("test");
        assert!(!core.name.is_empty());
    }
}
