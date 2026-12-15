
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct L274Core {
    pub name: String,
}

impl L274Core {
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
    fn test_l274_exists() {
        let c = L274Core::new("test");
        assert!(!c.name.is_empty());
    }
}
