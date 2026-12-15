
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct L198Core {
    pub name: String,
}

impl L198Core {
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
    fn test_l198_exists() {
        let core = L198Core::new("test");
        assert!(!core.name.is_empty());
    }
}
