
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct L215Core {
    pub name: String,
}

impl L215Core {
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
    fn test_l215_exists() {
        let core = L215Core::new("test");
        assert!(!core.name.is_empty());
    }
}
