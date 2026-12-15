
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ObjectClassifier {
    pub name: String,
    pub level: usize,
    pub univalent: bool,
}

#[derive(Debug, Clone)]
pub struct ClassifiedFibration {
    pub base_name: String,
    pub fiber_dim: usize,
    pub classifying_map: String,
}

impl ObjectClassifier {
    pub fn universe(n: usize) -> Self {
        Self {
            name: format!("U_{}", n),
            level: n,
            univalent: true,
        }
    }

    pub fn classify(&self, base: &str, fiber_dim: usize) -> ClassifiedFibration {
        ClassifiedFibration {
            base_name: base.to_string(),
            fiber_dim,
            classifying_map: format!("φ: {} → {}", base, self.name),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_universe_creation() {
        let u = ObjectClassifier::universe(0);
        assert!(u.univalent);
        assert_eq!(u.level, 0);
    }
}
