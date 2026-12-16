// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l020__composition.rs bytes=2052 sha256=40be75c77ad477fb735220e4dd6955189a49205b7b09a83159cbd890cdcd3b18
//! # Composition — The Ground Primitive
//!
//! `g ∘ f : A → C` when `f : A → B` and `g : B → C`.
//!
//! Three axioms:
//! 1. Identity:      id ∘ f = f = f ∘ id
//! 2. Associativity: (h ∘ g) ∘ f = h ∘ (g ∘ f)
//! 3. Typing:        domains and codomains must match
//!
//! Everything in the Tower — functors, natural transformations, MERA
//! layers, BRST differential — is an instance of composition.

/// The one rule: if A→B and B→C, then A→C.
pub trait Composable: Sized {
    fn compose(self, other: Self) -> Self;
    fn identity() -> Self;
}

/// Iterate f n times: fⁿ(x). Connects composition → multiplication (L001).
pub fn iterate<A: Clone, F: Fn(A) -> A>(f: F, x: A, n: u32) -> A {
    (0..n).fold(x, |acc, _| f(acc))
}

/// Compose a chain [f₁, f₂, ..., fₙ] left-to-right: fₙ ∘ ... ∘ f₁.
pub fn chain<T: Composable>(steps: Vec<T>) -> T {
    steps
        .into_iter()
        .reduce(|acc, x| x.compose(acc))
        .unwrap_or_else(T::identity)
}

/// An endomorphism: a morphism f : A → A that can be composed with itself.
pub struct Endo<A>(pub Box<dyn Fn(A) -> A>);

impl<A: 'static> Endo<A> {
    pub fn new<F: Fn(A) -> A + 'static>(f: F) -> Self {
        Self(Box::new(f))
    }
    pub fn id() -> Self {
        Self::new(|x| x)
    }
    pub fn apply(&self, x: A) -> A {
        (self.0)(x)
    }
    pub fn then<F: Fn(A) -> A + 'static>(self, g: F) -> Self {
        Self::new(move |x| g(self.apply(x)))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_iterate_links_to_l001() {
        // iterate(×2, 1, n) = 2ⁿ — composition generates multiplication
        for n in 0..6u32 {
            assert!((iterate(|x: f64| x * 2.0, 1.0, n) - 2f64.powi(n as i32)).abs() < 1e-10);
        }
    }

    #[test]
    fn test_endo_then() {
        let f = Endo::new(|x: f64| x + 1.0).then(|x| x * 2.0);
        // (3+1)*2 = 8
        assert!((f.apply(3.0) - 8.0).abs() < 1e-10);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l020__composition.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__composition.rs bytes=1215 sha256=72ab96df3e0e6a6a6b7f746d4fe8703e7256925eb531393e63513d37373031fd

pub trait Composable: Sized {
    fn compose(self, other: Self) -> Self;
    fn identity() -> Self;
}

pub fn iterate<A: Clone, F: Fn(A) -> A>(f: F, x: A, n: u32) -> A {
    (0..n).fold(x, |acc, _| f(acc))
}

pub fn chain<T: Composable>(steps: Vec<T>) -> T {
    steps
        .into_iter()
        .reduce(|acc, x| x.compose(acc))
        .unwrap_or_else(T::identity)
}

pub struct Endo<A>(pub Box<dyn Fn(A) -> A>);

impl<A: 'static> Endo<A> {
    pub fn new<F: Fn(A) -> A + 'static>(f: F) -> Self {
        Self(Box::new(f))
    }
    pub fn id() -> Self {
        Self::new(|x| x)
    }
    pub fn apply(&self, x: A) -> A {
        (self.0)(x)
    }
    pub fn then<F: Fn(A) -> A + 'static>(self, g: F) -> Self {
        Self::new(move |x| g(self.apply(x)))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_iterate_links_to_l001() {
        for n in 0..6u32 {
            assert!((iterate(|x: f64| x * 2.0, 1.0, n) - 2f64.powi(n as i32)).abs() < 1e-10);
        }
    }

    #[test]
    fn test_endo_then() {
        let f = Endo::new(|x: f64| x + 1.0).then(|x| x * 2.0);
        assert!((f.apply(3.0) - 8.0).abs() < 1e-10);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__composition.rs
