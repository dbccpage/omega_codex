//! # L202 — Kripke Model
//!
//! A Kripke model M = (W, R, V) extends a frame with a valuation:
//! V: Prop × W → {true, false}
//!
//! V(p, w) = true means "proposition p is true at world w."
//!
//! ## Tower bridges
//! ```text
//! down → L201 (Kripke frame: the underlying structure)
//! up   → L203 (necessity □), L205 (modal satisfaction)
//! ```

use crate::ascent::lambdas::l201::kripke_frame::KripkeFrame;
use std::collections::{HashMap, HashSet};

/// A Kripke model: frame + propositional valuation.
#[derive(Debug, Clone)]
pub struct KripkeModel {
    pub frame: KripkeFrame,
    /// Valuation: proposition → set of worlds where it's true.
    pub valuation: HashMap<String, HashSet<usize>>,
}

impl KripkeModel {
    pub fn new(frame: KripkeFrame) -> Self {
        Self {
            frame,
            valuation: HashMap::new(),
        }
    }

    /// Set proposition p to be true at world w.
    pub fn set_true(&mut self, prop: &str, w: usize) {
        self.valuation
            .entry(prop.to_string())
            .or_default()
            .insert(w);
    }

    /// Check if p is true at w.
    pub fn is_true(&self, prop: &str, w: usize) -> bool {
        self.valuation
            .get(prop)
            .map(|s| s.contains(&w))
            .unwrap_or(false)
    }

    /// The extension of p: {w ∈ W | V(p, w) = true}.
    pub fn extension(&self, prop: &str) -> HashSet<usize> {
        self.valuation.get(prop).cloned().unwrap_or_default()
    }

    /// Number of worlds where p is true.
    pub fn support_size(&self, prop: &str) -> usize {
        self.extension(prop).len()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ascent::lambdas::l201::kripke_frame::s5_frame;

    #[test]
    fn test_valuation() {
        let mut m = KripkeModel::new(s5_frame(3));
        m.set_true("p", 0);
        m.set_true("p", 1);
        assert!(m.is_true("p", 0));
        assert!(!m.is_true("p", 2));
        assert_eq!(m.support_size("p"), 2);
    }
}
