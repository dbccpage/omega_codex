use serde::{Deserialize, Serialize};

#[derive(Clone, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct MorphismId(pub String);

impl MorphismId {
    pub fn new(id: impl Into<String>) -> Self {
        let s = id.into();
        assert!(!s.trim().is_empty(), "MorphismId cannot be empty");
        MorphismId(s)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_valid_morphism_id() {
        let id = MorphismId::new("L123");
        assert_eq!(id.0, "L123");
    }

    #[test]
    #[should_panic(expected = "MorphismId cannot be empty")]
    fn test_empty_morphism_id() {
        MorphismId::new("   ");
    }
}
