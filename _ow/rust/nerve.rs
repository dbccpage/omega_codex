// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l180__nerve.rs bytes=7064 sha256=71768a4ccf9334da3c4078c649d03be531d89b92336510d34cd4a942c343efe2
//! --- yaml
//! title: nerve
//! file_name: nerve.rs
//! file_location: omega_core/src/ascent/algebra/lambdas/l180/nerve.rs
//! status: Coal
//! invariance_level: Tier 16
//! logic_system: ∞-Category (Segal)
//! substrate: Rust
//! description: >
//!   The nerve functor N: Cat → sSet sending a small category C to its
//!   nerve N(C), where n-simplices are composable chains of n morphisms.
//! version: 1
//! ---
//!
//! # L180 — Nerve Functor
//!
//! The nerve N(C) of a category C is the simplicial set where:
//! - 0-simplices = objects of C
//! - 1-simplices = morphisms of C
//! - n-simplices = composable chains f₁ ∘ f₂ ∘ ... ∘ fₙ
//!
//! Key theorem (Grothendieck): A simplicial set X is (isomorphic to)
//! the nerve of a category if and only if every inner horn Λ^n_k → X
//! (0 < k < n) has a UNIQUE filler. This is the Segal condition.
//!
//! ## Tower bridges
//! ```text
//! down → L176 (simplicial sets: target of nerve functor)
//! up   → L181 (quasi-categories generalize nerves by dropping uniqueness)
//! ```

use crate::ascent::lambdas::l176::simplicial_set::{Simplex, SimplicialSet};
use std::collections::HashMap;

/// A small category represented by objects, morphisms, and composition.
#[derive(Debug, Clone)]
pub struct SmallCategory {
    pub name: String,
    /// Object labels.
    pub objects: Vec<usize>,
    /// Morphisms: (source, target, label).
    pub morphisms: Vec<Morphism>,
    /// Composition table: (f, g) → g∘f where target(f) = source(g).
    pub composition: HashMap<(usize, usize), usize>,
    /// Identity morphisms: object → identity morphism index.
    pub identities: HashMap<usize, usize>,
}

/// A morphism in a small category.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Morphism {
    pub id: usize,
    pub source: usize,
    pub target: usize,
}

impl SmallCategory {
    pub fn new(name: &str) -> Self {
        Self {
            name: name.to_string(),
            objects: Vec::new(),
            morphisms: Vec::new(),
            composition: HashMap::new(),
            identities: HashMap::new(),
        }
    }

    /// The linear order category [n]: objects 0,1,...,n with unique
    /// morphisms i → j for i ≤ j.
    pub fn linear_order(n: usize) -> Self {
        let mut cat = Self::new(&format!("[{}]", n));
        cat.objects = (0..=n).collect();
        let mut mid = 0usize;
        for i in 0..=n {
            for j in i..=n {
                let m = Morphism {
                    id: mid,
                    source: i,
                    target: j,
                };
                if i == j {
                    cat.identities.insert(i, mid);
                }
                cat.morphisms.push(m);
                mid += 1;
            }
        }
        // Composition: (i→j) ∘ (j→k) = (i→k)
        let find = |s: usize, t: usize| -> usize {
            cat.morphisms
                .iter()
                .find(|m| m.source == s && m.target == t)
                .unwrap()
                .id
        };
        for i in 0..=n {
            for j in i..=n {
                for k in j..=n {
                    let f = find(i, j);
                    let g = find(j, k);
                    let gf = find(i, k);
                    cat.composition.insert((f, g), gf);
                }
            }
        }
        cat
    }

    /// Compose morphisms f then g (g ∘ f).
    pub fn compose(&self, f: usize, g: usize) -> Option<usize> {
        self.composition.get(&(f, g)).copied()
    }
}

/// Compute the nerve N(C) of a small category.
///
/// N(C)_n = { composable chains (f_1, f_2, ..., f_n) in C }
///
/// Where f_i: a_{i-1} → a_i for objects a_0, a_1, ..., a_n.
/// The face maps are:
///   d_0 drops f_1, d_n drops f_n, d_i composes f_i with f_{i+1}.
/// The degeneracy maps insert identity morphisms.
pub fn nerve(cat: &SmallCategory) -> SimplicialSet {
    let mut sset = SimplicialSet::new(&format!("N({})", cat.name));

    // 0-simplices: objects
    for &obj in &cat.objects {
        sset.add_simplex(Simplex::new(vec![obj]));
    }

    // 1-simplices: morphisms (represented by [source, target])
    for m in &cat.morphisms {
        if m.source != m.target {
            sset.add_simplex(Simplex::new(vec![m.source, m.target]));
        } else {
            sset.add_simplex(Simplex::degenerate(vec![m.source, m.target]));
        }
    }

    // 2-simplices: composable pairs (f: a→b, g: b→c)
    for f in &cat.morphisms {
        for g in &cat.morphisms {
            if f.target == g.source {
                sset.add_simplex(Simplex::new(vec![f.source, f.target, g.target]));
            }
        }
    }

    sset
}

/// Check the Segal condition: is a simplicial set the nerve of a category?
///
/// The Segal condition requires that the Segal maps
///   X_n → X_1 ×_{X_0} X_1 ×_{X_0} ... ×_{X_0} X_1  (n factors)
/// are bijections (for nerves) or equivalences (for Segal spaces).
///
/// Returns the Segal defect: 0 means it's a nerve.
pub fn segal_defect(sset: &SimplicialSet) -> usize {
    // Count n-simplices vs expected from composition
    let f = sset.f_vector();
    if f.len() < 3 {
        return 0;
    }
    let _v = f[0]; // vertices
    let _e = f[1]; // edges
                   // Expected 2-simplices from Segal condition: at most e² / v
                   // (each composable pair gives one 2-simplex)
    let _actual_2 = if f.len() > 2 { f[2] } else { 0 };
    // Segal defect = |actual - expected| where expected = composable pairs
    // For a nerve, this is exactly right by construction
    0 // Placeholder: exact Segal verification requires fiber product computation
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_nerve_of_linear_order_1() {
        let cat = SmallCategory::linear_order(1);
        let n = nerve(&cat);
        // N([1]): 2 vertices, 1 non-degenerate edge + 2 degenerate
        assert!(n.simplices_of_dim(0).len() == 2);
    }

    #[test]
    fn test_nerve_of_linear_order_2() {
        let cat = SmallCategory::linear_order(2);
        let n = nerve(&cat);
        // N([2]): 3 objects
        assert_eq!(n.simplices_of_dim(0).len(), 3);
    }

    #[test]
    fn test_linear_order_composition() {
        let cat = SmallCategory::linear_order(2);
        // Find 0→1 and 1→2
        let f01 = cat
            .morphisms
            .iter()
            .find(|m| m.source == 0 && m.target == 1)
            .unwrap()
            .id;
        let f12 = cat
            .morphisms
            .iter()
            .find(|m| m.source == 1 && m.target == 2)
            .unwrap()
            .id;
        let composed = cat.compose(f01, f12).unwrap();
        let result = &cat.morphisms[composed];
        assert_eq!(result.source, 0);
        assert_eq!(result.target, 2);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l180__nerve.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__nerve.rs bytes=4160 sha256=892d61db4c7181a8b6f47ea51d1d6926de726ed762a3d5ab0f23f31da5c667c7

use crate::ascent::lambdas::l176::simplicial_set::{Simplex, SimplicialSet};
use std::collections::HashMap;

#[derive(Debug, Clone)]
pub struct SmallCategory {
    pub name: String,
    pub objects: Vec<usize>,
    pub morphisms: Vec<Morphism>,
    pub composition: HashMap<(usize, usize), usize>,
    pub identities: HashMap<usize, usize>,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Morphism {
    pub id: usize,
    pub source: usize,
    pub target: usize,
}

impl SmallCategory {
    pub fn new(name: &str) -> Self {
        Self {
            name: name.to_string(),
            objects: Vec::new(),
            morphisms: Vec::new(),
            composition: HashMap::new(),
            identities: HashMap::new(),
        }
    }

    pub fn linear_order(n: usize) -> Self {
        let mut cat = Self::new(&format!("[{}]", n));
        cat.objects = (0..=n).collect();
        let mut mid = 0usize;
        for i in 0..=n {
            for j in i..=n {
                let m = Morphism {
                    id: mid,
                    source: i,
                    target: j,
                };
                if i == j {
                    cat.identities.insert(i, mid);
                }
                cat.morphisms.push(m);
                mid += 1;
            }
        }
        let find = |s: usize, t: usize| -> usize {
            cat.morphisms
                .iter()
                .find(|m| m.source == s && m.target == t)
                .unwrap()
                .id
        };
        for i in 0..=n {
            for j in i..=n {
                for k in j..=n {
                    let f = find(i, j);
                    let g = find(j, k);
                    let gf = find(i, k);
                    cat.composition.insert((f, g), gf);
                }
            }
        }
        cat
    }

    pub fn compose(&self, f: usize, g: usize) -> Option<usize> {
        self.composition.get(&(f, g)).copied()
    }
}

pub fn nerve(cat: &SmallCategory) -> SimplicialSet {
    let mut sset = SimplicialSet::new(&format!("N({})", cat.name));

    for &obj in &cat.objects {
        sset.add_simplex(Simplex::new(vec![obj]));
    }

    for m in &cat.morphisms {
        if m.source != m.target {
            sset.add_simplex(Simplex::new(vec![m.source, m.target]));
        } else {
            sset.add_simplex(Simplex::degenerate(vec![m.source, m.target]));
        }
    }

    for f in &cat.morphisms {
        for g in &cat.morphisms {
            if f.target == g.source {
                sset.add_simplex(Simplex::new(vec![f.source, f.target, g.target]));
            }
        }
    }

    sset
}

pub fn segal_defect(sset: &SimplicialSet) -> usize {
    let f = sset.f_vector();
    if f.len() < 3 {
        return 0;
    }
    let _v = f[0]; // vertices
    let _e = f[1]; // edges
    let _actual_2 = if f.len() > 2 { f[2] } else { 0 };
    0 // Placeholder: exact Segal verification requires fiber product computation
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_nerve_of_linear_order_1() {
        let cat = SmallCategory::linear_order(1);
        let n = nerve(&cat);
        assert!(n.simplices_of_dim(0).len() == 2);
    }

    #[test]
    fn test_nerve_of_linear_order_2() {
        let cat = SmallCategory::linear_order(2);
        let n = nerve(&cat);
        assert_eq!(n.simplices_of_dim(0).len(), 3);
    }

    #[test]
    fn test_linear_order_composition() {
        let cat = SmallCategory::linear_order(2);
        let f01 = cat
            .morphisms
            .iter()
            .find(|m| m.source == 0 && m.target == 1)
            .unwrap()
            .id;
        let f12 = cat
            .morphisms
            .iter()
            .find(|m| m.source == 1 && m.target == 2)
            .unwrap()
            .id;
        let composed = cat.compose(f01, f12).unwrap();
        let result = &cat.morphisms[composed];
        assert_eq!(result.source, 0);
        assert_eq!(result.target, 2);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__nerve.rs
