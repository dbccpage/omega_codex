
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct L248Core {
    pub name: String,
}

impl L248Core {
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
    fn test_l248_exists() {
        let core = L248Core::new("test");
        assert!(!core.name.is_empty());
    }
}
