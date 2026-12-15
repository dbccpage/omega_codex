// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l204__possibility.rs bytes=2565 sha256=f827a3de8d144f5ed82d364db0ca948d1735259309915b1cf9590a250db4cbe4
//! # L204 — Modal Possibility Operator ◇
//!
//! ◇φ is true at world w iff φ is true at SOME world accessible from w:
//!
//! M, w ⊨ ◇φ  ⟺  ∃v: (wRv ∧ M, v ⊨ φ)
//!
//! Dual: ◇φ ≡ ¬□¬φ.
//!
//! ## Tower bridges
//! ```text
//! down → L201 (Kripke frame), L202 (Kripke model)
//! up   → L205 (modal satisfaction combines □ and ◇)
//! ```

use crate::ascent::lambdas::l202::kripke_model::KripkeModel;
use std::collections::HashSet;

/// Compute ◇p — the set of worlds where ◇p is true.
///
/// ◇p is true at w iff p is true at SOME world accessible from w.
pub fn possibility(model: &KripkeModel, prop: &str) -> HashSet<usize> {
    let ext = model.extension(prop);
    model
        .frame
        .worlds
        .iter()
        .filter(|&&w| model.frame.accessible(w).iter().any(|v| ext.contains(v)))
        .copied()
        .collect()
}

/// The modal degree of p: how many accessible worlds satisfy p.
/// Returns (world, count) pairs.
pub fn modal_degree(model: &KripkeModel, prop: &str) -> Vec<(usize, usize)> {
    let ext = model.extension(prop);
    model
        .frame
        .worlds
        .iter()
        .map(|&w| {
            let count = model
                .frame
                .accessible(w)
                .iter()
                .filter(|v| ext.contains(v))
                .count();
            (w, count)
        })
        .collect()
}

/// Modal probability: |{v : wRv ∧ v ⊨ p}| / |{v : wRv}|.
/// This is the "ease" of p at w — how likely p is across accessible worlds.
pub fn modal_probability(model: &KripkeModel, prop: &str, w: usize) -> f64 {
    let ext = model.extension(prop);
    let acc = model.frame.accessible(w);
    if acc.is_empty() {
        return 0.0;
    }
    let hits = acc.iter().filter(|v| ext.contains(v)).count();
    hits as f64 / acc.len() as f64
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ascent::lambdas::l201::kripke_frame::s5_frame;

    #[test]
    fn test_possibility() {
        let mut m = KripkeModel::new(s5_frame(3));
        m.set_true("p", 0);
        let pos = possibility(&m, "p");
        assert_eq!(pos.len(), 3); // All worlds can see world 0
    }

    #[test]
    fn test_modal_probability() {
        let mut m = KripkeModel::new(s5_frame(4));
        m.set_true("p", 0);
        m.set_true("p", 1);
        let prob = modal_probability(&m, "p", 0);
        assert!((prob - 0.5).abs() < 1e-10); // 2/4 worlds satisfy p
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l204__possibility.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__possibility.rs bytes=1795 sha256=5fbec8d39c00b9b89830b38b34ad15df8db10aca264c833f86b24a5ad1dc31a2

use crate::ascent::lambdas::l202::kripke_model::KripkeModel;
use std::collections::HashSet;

pub fn possibility(model: &KripkeModel, prop: &str) -> HashSet<usize> {
    let ext = model.extension(prop);
    model
        .frame
        .worlds
        .iter()
        .filter(|&&w| model.frame.accessible(w).iter().any(|v| ext.contains(v)))
        .copied()
        .collect()
}

pub fn modal_degree(model: &KripkeModel, prop: &str) -> Vec<(usize, usize)> {
    let ext = model.extension(prop);
    model
        .frame
        .worlds
        .iter()
        .map(|&w| {
            let count = model
                .frame
                .accessible(w)
                .iter()
                .filter(|v| ext.contains(v))
                .count();
            (w, count)
        })
        .collect()
}

pub fn modal_probability(model: &KripkeModel, prop: &str, w: usize) -> f64 {
    let ext = model.extension(prop);
    let acc = model.frame.accessible(w);
    if acc.is_empty() {
        return 0.0;
    }
    let hits = acc.iter().filter(|v| ext.contains(v)).count();
    hits as f64 / acc.len() as f64
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ascent::lambdas::l201::kripke_frame::s5_frame;

    #[test]
    fn test_possibility() {
        let mut m = KripkeModel::new(s5_frame(3));
        m.set_true("p", 0);
        let pos = possibility(&m, "p");
        assert_eq!(pos.len(), 3); // All worlds can see world 0
    }

    #[test]
    fn test_modal_probability() {
        let mut m = KripkeModel::new(s5_frame(4));
        m.set_true("p", 0);
        m.set_true("p", 1);
        let prob = modal_probability(&m, "p", 0);
        assert!((prob - 0.5).abs() < 1e-10); // 2/4 worlds satisfy p
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__possibility.rs
