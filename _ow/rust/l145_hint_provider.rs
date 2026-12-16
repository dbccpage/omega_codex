//! --- yaml
//! title: L145 Hint Provider
//! file_name: l145_hint_provider.rs
//! status: Coal
//! invariance_level: Tier 10
//! logic_system: Meta Verification
//! substrate: Rust
//! version: 1
//! ---

//! L145 — Hint Provider (RU-TEXTBOOK)
//!
//! **Operator:** Generates progressive hints for an exercise based on its steps.
//!
//! ```text
//! generate_hints: (Exercise, Steps) → Vec<Hint>
//! ```

use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Hint {
    pub level: usize,
    pub text: String,
}

pub fn generate_hints(steps: &[String]) -> Vec<Hint> {
    steps
        .iter()
        .enumerate()
        .map(|(i, step)| Hint {
            level: i + 1,
            text: format!("Hint {}: Focus on {}", i + 1, step),
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_hint_generation() {
        let steps = vec!["the denominator".to_string(), "canceling terms".to_string()];
        let hints = generate_hints(&steps);
        assert_eq!(hints.len(), 2);
        assert_eq!(hints[0].level, 1);
        assert!(hints[0].text.contains("the denominator"));
    }
}
