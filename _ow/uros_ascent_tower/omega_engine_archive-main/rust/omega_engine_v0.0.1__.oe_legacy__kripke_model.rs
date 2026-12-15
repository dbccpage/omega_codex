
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
