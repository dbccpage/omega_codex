
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct L216Core {
    pub name: String,
}

impl L216Core {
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
    fn test_l216_exists() {
        let core = L216Core::new("test");
        assert!(!core.name.is_empty());
    }
}
