// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l020__equivalence.rs bytes=3140 sha256=76e1dd4d2b5ab4d0c7e811f3d7fca9dd2fe15a9da2aac777106bfb49c9d9dcc5
//! # Equivalence — The Identification Primitive
//!
//! The law: x ~ y means x and y are "the same" for some purpose.
//!
//! Three axioms:
//! 1. Reflexivity:  x ~ x
//! 2. Symmetry:     x ~ y ⟹ y ~ x
//! 3. Transitivity: x ~ y and y ~ z ⟹ x ~ z
//!
//! Generates: quotient spaces, homotopy, gauge symmetry, cohomology.
//! In the Tower: the Diamond/Coal/Goo/Void classifier IS an equivalence
//! relation on the set of all coboundaries.

/// Abstract equivalence relation on a type.
pub trait Equivalence {
    fn equivalent(&self, other: &Self) -> bool;
}

/// Equivalence class: the set of all x ~ representative.
#[derive(Debug, Clone)]
pub struct EquivClass<T> {
    pub representative: T,
}

impl<T: Equivalence + Clone> EquivClass<T> {
    pub fn new(x: T) -> Self {
        Self { representative: x }
    }

    pub fn contains(&self, x: &T) -> bool {
        self.representative.equivalent(x)
    }
}

/// Quotient: partition a set by an equivalence relation.
/// Returns one representative per equivalence class.
pub fn quotient<T: Equivalence + Clone>(items: Vec<T>) -> Vec<EquivClass<T>> {
    let mut classes: Vec<EquivClass<T>> = Vec::new();
    for item in items {
        if !classes.iter().any(|c| c.contains(&item)) {
            classes.push(EquivClass::new(item));
        }
    }
    classes
}

/// Z₂ equivalence: two things are equivalent iff they have the same parity.
/// This IS the FSP sign equivalence (l004/alt.rs).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Z2Parity(pub bool); // true = even, false = odd

impl Equivalence for Z2Parity {
    fn equivalent(&self, other: &Self) -> bool {
        self.0 == other.0
    }
}

/// ε-equivalence on f64: |x - y| < ε.
#[derive(Clone)]
pub struct EpsEquiv(pub f64, pub f64); // (value, epsilon)

impl Equivalence for EpsEquiv {
    fn equivalent(&self, other: &Self) -> bool {
        (self.0 - other.0).abs() < self.1.min(other.1)
    }
}

/// Gauge equivalence: two configurations related by a gauge transformation.
/// Basis for BRST/BV cohomology (l097/bv_algebra.rs).
/// Here: abstract placeholder — concrete gauge group acts on concrete configuration.
pub trait GaugeEquivalent {
    type GaugeParam;
    fn gauge_transform(&self, param: &Self::GaugeParam) -> Self;
    fn is_gauge_equivalent(&self, other: &Self, params: &[Self::GaugeParam]) -> bool
    where
        Self: Equivalence + Sized,
    {
        params
            .iter()
            .any(|g| self.gauge_transform(g).equivalent(other))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_z2_quotient() {
        let items: Vec<Z2Parity> = (0..6).map(|i| Z2Parity(i % 2 == 0)).collect();
        let classes = quotient(items);
        assert_eq!(classes.len(), 2); // even class and odd class
    }

    #[test]
    fn test_eps_equivalence() {
        let a = EpsEquiv(1.0, 1e-5);
        let b = EpsEquiv(1.0 + 1e-6, 1e-5);
        assert!(a.equivalent(&b));
        let c = EpsEquiv(2.0, 1e-5);
        assert!(!a.equivalent(&c));
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l020__equivalence.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__equivalence.rs bytes=2065 sha256=79587223d5af4ee1a998d1cfdcde5a74f175bcabb82cd577ddcc185451dfcef8

pub trait Equivalence {
    fn equivalent(&self, other: &Self) -> bool;
}

#[derive(Debug, Clone)]
pub struct EquivClass<T> {
    pub representative: T,
}

impl<T: Equivalence + Clone> EquivClass<T> {
    pub fn new(x: T) -> Self {
        Self { representative: x }
    }

    pub fn contains(&self, x: &T) -> bool {
        self.representative.equivalent(x)
    }
}

pub fn quotient<T: Equivalence + Clone>(items: Vec<T>) -> Vec<EquivClass<T>> {
    let mut classes: Vec<EquivClass<T>> = Vec::new();
    for item in items {
        if !classes.iter().any(|c| c.contains(&item)) {
            classes.push(EquivClass::new(item));
        }
    }
    classes
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Z2Parity(pub bool); // true = even, false = odd

impl Equivalence for Z2Parity {
    fn equivalent(&self, other: &Self) -> bool {
        self.0 == other.0
    }
}

#[derive(Clone)]
pub struct EpsEquiv(pub f64, pub f64); // (value, epsilon)

impl Equivalence for EpsEquiv {
    fn equivalent(&self, other: &Self) -> bool {
        (self.0 - other.0).abs() < self.1.min(other.1)
    }
}

pub trait GaugeEquivalent {
    type GaugeParam;
    fn gauge_transform(&self, param: &Self::GaugeParam) -> Self;
    fn is_gauge_equivalent(&self, other: &Self, params: &[Self::GaugeParam]) -> bool
    where
        Self: Equivalence + Sized,
    {
        params
            .iter()
            .any(|g| self.gauge_transform(g).equivalent(other))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_z2_quotient() {
        let items: Vec<Z2Parity> = (0..6).map(|i| Z2Parity(i % 2 == 0)).collect();
        let classes = quotient(items);
        assert_eq!(classes.len(), 2); // even class and odd class
    }

    #[test]
    fn test_eps_equivalence() {
        let a = EpsEquiv(1.0, 1e-5);
        let b = EpsEquiv(1.0 + 1e-6, 1e-5);
        assert!(a.equivalent(&b));
        let c = EpsEquiv(2.0, 1e-5);
        assert!(!a.equivalent(&c));
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__equivalence.rs
