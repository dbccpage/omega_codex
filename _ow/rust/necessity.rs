// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l203__necessity.rs bytes=3296 sha256=97d6096d4a12291ab5f8d9c733e4f1c5129fb01c9d1a93c8c63c41a0a45831d7
//! # L203 — Modal Necessity Operator □
//!
//! □φ is true at world w iff φ is true at ALL worlds accessible from w:
//!
//! M, w ⊨ □φ  ⟺  ∀v: (wRv → M, v ⊨ φ)
//!
//! This is the universal quantification over the accessibility relation.
//! The dual of ◇ (possibility): □φ ≡ ¬◇¬φ.
//!
//! ## Tower bridges
//! ```text
//! down → L201 (Kripke frame), L202 (Kripke model)
//! up   → L206-L208 (modal systems K/S4/S5)
//! ```

use crate::ascent::lambdas::l202::kripke_model::KripkeModel;
use std::collections::HashSet;

/// Compute □p — the set of worlds where □p is true.
///
/// □p is true at w iff p is true at ALL worlds accessible from w.
pub fn necessity(model: &KripkeModel, prop: &str) -> HashSet<usize> {
    let ext = model.extension(prop);
    model
        .frame
        .worlds
        .iter()
        .filter(|&&w| model.frame.accessible(w).iter().all(|v| ext.contains(v)))
        .copied()
        .collect()
}

/// Iterated necessity □ⁿp.
pub fn necessity_n(model: &KripkeModel, prop: &str, n: usize) -> HashSet<usize> {
    if n == 0 {
        return model.extension(prop);
    }
    let mut ext = model.extension(prop);
    for _ in 0..n {
        ext = model
            .frame
            .worlds
            .iter()
            .filter(|&&w| model.frame.accessible(w).iter().all(|v| ext.contains(v)))
            .copied()
            .collect();
    }
    ext
}

/// Common knowledge (infinite □): C(p) = □p ∧ □□p ∧ □□□p ∧ ...
/// Computed as the greatest fixed point.
pub fn common_knowledge(model: &KripkeModel, prop: &str) -> HashSet<usize> {
    let mut current = model.extension(prop);
    loop {
        let next: HashSet<usize> = model
            .frame
            .worlds
            .iter()
            .filter(|&&w| {
                current.contains(&w)
                    && model
                        .frame
                        .accessible(w)
                        .iter()
                        .all(|v| current.contains(v))
            })
            .copied()
            .collect();
        if next == current {
            return current;
        }
        current = next;
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ascent::lambdas::l201::kripke_frame::s5_frame;

    #[test]
    fn test_necessity_s5() {
        let mut m = KripkeModel::new(s5_frame(3));
        m.set_true("p", 0);
        m.set_true("p", 1);
        m.set_true("p", 2);
        let nec = necessity(&m, "p");
        // In S5, if p is true everywhere, □p is true everywhere
        assert_eq!(nec.len(), 3);
    }

    #[test]
    fn test_necessity_fails_when_not_universal() {
        let mut m = KripkeModel::new(s5_frame(3));
        m.set_true("p", 0);
        m.set_true("p", 1); // p false at 2
        let nec = necessity(&m, "p");
        assert!(nec.is_empty()); // No world sees p everywhere
    }

    #[test]
    fn test_common_knowledge() {
        let mut m = KripkeModel::new(s5_frame(2));
        m.set_true("p", 0);
        m.set_true("p", 1);
        let ck = common_knowledge(&m, "p");
        assert_eq!(ck.len(), 2); // Both worlds know p
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l203__necessity.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__necessity.rs bytes=2456 sha256=02f3d220fe29ad47ddb17e5f7fd620322ce9ea9dec06f982e0e9de57702ff43f

use crate::ascent::lambdas::l202::kripke_model::KripkeModel;
use std::collections::HashSet;

pub fn necessity(model: &KripkeModel, prop: &str) -> HashSet<usize> {
    let ext = model.extension(prop);
    model
        .frame
        .worlds
        .iter()
        .filter(|&&w| model.frame.accessible(w).iter().all(|v| ext.contains(v)))
        .copied()
        .collect()
}

pub fn necessity_n(model: &KripkeModel, prop: &str, n: usize) -> HashSet<usize> {
    if n == 0 {
        return model.extension(prop);
    }
    let mut ext = model.extension(prop);
    for _ in 0..n {
        ext = model
            .frame
            .worlds
            .iter()
            .filter(|&&w| model.frame.accessible(w).iter().all(|v| ext.contains(v)))
            .copied()
            .collect();
    }
    ext
}

pub fn common_knowledge(model: &KripkeModel, prop: &str) -> HashSet<usize> {
    let mut current = model.extension(prop);
    loop {
        let next: HashSet<usize> = model
            .frame
            .worlds
            .iter()
            .filter(|&&w| {
                current.contains(&w)
                    && model
                        .frame
                        .accessible(w)
                        .iter()
                        .all(|v| current.contains(v))
            })
            .copied()
            .collect();
        if next == current {
            return current;
        }
        current = next;
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ascent::lambdas::l201::kripke_frame::s5_frame;

    #[test]
    fn test_necessity_s5() {
        let mut m = KripkeModel::new(s5_frame(3));
        m.set_true("p", 0);
        m.set_true("p", 1);
        m.set_true("p", 2);
        let nec = necessity(&m, "p");
        assert_eq!(nec.len(), 3);
    }

    #[test]
    fn test_necessity_fails_when_not_universal() {
        let mut m = KripkeModel::new(s5_frame(3));
        m.set_true("p", 0);
        m.set_true("p", 1); // p false at 2
        let nec = necessity(&m, "p");
        assert!(nec.is_empty()); // No world sees p everywhere
    }

    #[test]
    fn test_common_knowledge() {
        let mut m = KripkeModel::new(s5_frame(2));
        m.set_true("p", 0);
        m.set_true("p", 1);
        let ck = common_knowledge(&m, "p");
        assert_eq!(ck.len(), 2); // Both worlds know p
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__necessity.rs
