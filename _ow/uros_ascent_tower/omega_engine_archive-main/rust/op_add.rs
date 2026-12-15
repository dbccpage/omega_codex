// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l000_1__op_add.rs bytes=2714 sha256=33ddf8460eb976878b57ad459ece07e546d2d4551ecc4e5f776c6a36f180a015
//! --- yaml
//! title: op_add
//! file_name: op_add.rs
//! status: Coal
//! invariance_level: Tier 0
//! logic_system: Operator Addition
//! substrate: Rust
//! version: 1
//! ---
//! # L000_1 — Operator Addition
//!
//! The pointwise sum of operators: (A + B)ψ = Aψ + Bψ.
//!
//! While L000 gives us composition f ∘ g, many structures require
//! addition of operators. Together, composition + addition give
//! operators a *-algebra structure:
//!   - (f + g) ∘ h = f∘h + g∘h   (distributivity)
//!   - α(f + g) = αf + αg         (linearity)
//!
//! **Key use:** Quantum ladder operators a = (mωx̂ + ip̂)/√(2ℏmω)
//! require adding the position and momentum operators.
//!
//! Tower bridges:
//!   down → l000 (composition is the other binary operation on operators)
//!   up   → quantum operator algebra, ladder operators

/// An operator represented as a boxed closure: A → A.
pub type Op<A> = Box<dyn Fn(A) -> A>;

/// Pointwise addition of two operators: (f + g)(x) = f(x) + g(x).
/// Requires the codomain to support addition.
pub fn op_add<A, F, G>(f: F, g: G) -> impl Fn(A) -> A
where
    A: std::ops::Add<Output = A> + Clone,
    F: Fn(A) -> A,
    G: Fn(A) -> A,
{
    move |x: A| {
        let fx = f(x.clone());
        let gx = g(x);
        fx + gx
    }
}

/// Scalar multiplication of an operator: (αf)(x) = α · f(x).
pub fn op_scale<A, F>(alpha: A, f: F) -> impl Fn(A) -> A
where
    A: std::ops::Mul<Output = A> + Clone,
    F: Fn(A) -> A,
{
    move |x: A| {
        let fx = f(x);
        alpha.clone() * fx
    }
}

/// Pointwise subtraction: (f - g)(x) = f(x) - g(x).
pub fn op_sub<A, F, G>(f: F, g: G) -> impl Fn(A) -> A
where
    A: std::ops::Sub<Output = A> + Clone,
    F: Fn(A) -> A,
    G: Fn(A) -> A,
{
    move |x: A| {
        let fx = f(x.clone());
        let gx = g(x);
        fx - gx
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_op_add() {
        let double = |x: f64| 2.0 * x;
        let square = |x: f64| x * x;
        let sum = op_add(double, square);
        // (2x + x²) at x=3: 6 + 9 = 15
        assert!((sum(3.0) - 15.0).abs() < 1e-10);
    }

    #[test]
    fn test_op_scale() {
        let square = |x: f64| x * x;
        let scaled = op_scale(3.0, square);
        // 3·x² at x=4 = 48
        assert!((scaled(4.0) - 48.0).abs() < 1e-10);
    }

    #[test]
    fn test_op_sub() {
        let f = |x: f64| x * x; // x²
        let g = |x: f64| 2.0 * x; // 2x
        let diff = op_sub(f, g);
        // x² - 2x at x=5: 25 - 10 = 15
        assert!((diff(5.0) - 15.0).abs() < 1e-10);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l000_1__op_add.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__op_add.rs bytes=1426 sha256=87c15a58b494cfc9c401f67d1be5fb8dfd940d34b5939b9615aec0406349dc24

pub type Op<A> = Box<dyn Fn(A) -> A>;

pub fn op_add<A, F, G>(f: F, g: G) -> impl Fn(A) -> A
where
    A: std::ops::Add<Output = A> + Clone,
    F: Fn(A) -> A,
    G: Fn(A) -> A,
{
    move |x: A| {
        let fx = f(x.clone());
        let gx = g(x);
        fx + gx
    }
}

pub fn op_scale<A, F>(alpha: A, f: F) -> impl Fn(A) -> A
where
    A: std::ops::Mul<Output = A> + Clone,
    F: Fn(A) -> A,
{
    move |x: A| {
        let fx = f(x);
        alpha.clone() * fx
    }
}

pub fn op_sub<A, F, G>(f: F, g: G) -> impl Fn(A) -> A
where
    A: std::ops::Sub<Output = A> + Clone,
    F: Fn(A) -> A,
    G: Fn(A) -> A,
{
    move |x: A| {
        let fx = f(x.clone());
        let gx = g(x);
        fx - gx
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_op_add() {
        let double = |x: f64| 2.0 * x;
        let square = |x: f64| x * x;
        let sum = op_add(double, square);
        assert!((sum(3.0) - 15.0).abs() < 1e-10);
    }

    #[test]
    fn test_op_scale() {
        let square = |x: f64| x * x;
        let scaled = op_scale(3.0, square);
        assert!((scaled(4.0) - 48.0).abs() < 1e-10);
    }

    #[test]
    fn test_op_sub() {
        let f = |x: f64| x * x; // x²
        let g = |x: f64| 2.0 * x; // 2x
        let diff = op_sub(f, g);
        assert!((diff(5.0) - 15.0).abs() < 1e-10);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__op_add.rs
