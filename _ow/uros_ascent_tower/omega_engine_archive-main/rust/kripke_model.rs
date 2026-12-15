// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l202__kripke_model.rs bytes=2081 sha256=490462b8bb56f68350852269d918cfb10b7e5f2ee7c5c9fa37ce139ec82d17ba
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
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l202__kripke_model.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__kripke_model.rs bytes=1400 sha256=01634875ad6b71cc744c9553634ded651c993941d6c86f2866978c63cd2bf619

use crate::ascent::lambdas::l201::kripke_frame::KripkeFrame;
use std::collections::{HashMap, HashSet};

#[derive(Debug, Clone)]
pub struct KripkeModel {
    pub frame: KripkeFrame,
    pub valuation: HashMap<String, HashSet<usize>>,
}

impl KripkeModel {
    pub fn new(frame: KripkeFrame) -> Self {
        Self {
            frame,
            valuation: HashMap::new(),
        }
    }

    pub fn set_true(&mut self, prop: &str, w: usize) {
        self.valuation
            .entry(prop.to_string())
            .or_default()
            .insert(w);
    }

    pub fn is_true(&self, prop: &str, w: usize) -> bool {
        self.valuation
            .get(prop)
            .map(|s| s.contains(&w))
            .unwrap_or(false)
    }

    pub fn extension(&self, prop: &str) -> HashSet<usize> {
        self.valuation.get(prop).cloned().unwrap_or_default()
    }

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
// --- end source: omega_engine_v0.0.1__.oe_legacy__kripke_model.rs
