// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l086__commutator.rs bytes=3422 sha256=7f1dad0440e8daf8f1eef52188a0af423946d0e584fe1d58ce1a1f9901f0f199
//! --- yaml
//! title: commutator
//! file_name: commutator.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/ascent/algebra/lambdas/l086/commutator.rs
//! lambda: L086
//! status: Coal
//! invariance_level: Tier 6
//! logic_system: Lie Algebras / Commutator Bracket
//! substrate: Rust
//! version: 1
//! ---
//!
//! # L086 — Commutator Bracket (Lie Algebras)
//!
//! [A, B] = AB - BA
//!
//! Operator combinator: given two operators A and B, produces [A,B].
//! Given two operators A and B, it produces a third operator [A,B].
//!
//! The commutator is the fundamental structure of:
//!   - Quantum mechanics: [x, p] = ih (canonical commutation relation)
//!   - Lie algebras: [X, Y] = XY - YX (Lie bracket)
//!   - Gauge theory: [d_mu, d_nu] = F_mu_nu (field strength)
//!
//! Tower bridges:
//!   down -> l000 (composition: AB and BA are compositions)
//!           l000_1 (operator subtraction: AB - BA)
//!   up   -> Lie algebra structure, Heisenberg algebra, CCR/CAR

use crate::ascent::algebra::lambdas::l000_1::op_add::op_sub;

/// Commutator [A, B] = AB − BA.
///
/// Given two operators A, B: T → T, returns the operator [A,B]: T → T.
/// If [A,B] = 0, the operators commute (simultaneous eigenstates exist).
pub fn commutator<A, F, G>(a: F, b: G) -> impl Fn(A) -> A
where
    A: std::ops::Sub<Output = A> + Clone,
    F: Fn(A) -> A + Clone,
    G: Fn(A) -> A + Clone,
{
    let a1 = a.clone();
    let b1 = b.clone();
    let a2 = a;
    let b2 = b;

    // AB: first apply B, then A
    let ab = move |x: A| a1(b1(x));
    // BA: first apply A, then B
    let ba = move |x: A| b2(a2(x));

    op_sub(ab, ba)
}

/// Anti-commutator {A, B} = AB + BA.
///
/// Important for fermions (CAR algebras) and supersymmetry.
pub fn anticommutator<A, F, G>(a: F, b: G) -> impl Fn(A) -> A
where
    A: std::ops::Add<Output = A> + Clone,
    F: Fn(A) -> A + Clone,
    G: Fn(A) -> A + Clone,
{
    let a1 = a.clone();
    let b1 = b.clone();
    let a2 = a;
    let b2 = b;

    let ab = move |x: A| a1(b1(x));
    let ba = move |x: A| b2(a2(x));

    crate::ascent::algebra::lambdas::l000_1::op_add::op_add(ab, ba)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_commutator_commuting() {
        // Two commuting operators: [2x, 3x] = 6x² − 6x² = 0
        let double = |x: f64| 2.0 * x;
        let triple = |x: f64| 3.0 * x;
        let comm = commutator(double, triple);
        // [2x, 3x](5) = 2(3·5) − 3(2·5) = 30 − 30 = 0
        assert!((comm(5.0)).abs() < 1e-10);
    }

    #[test]
    fn test_commutator_noncommuting() {
        // [x², d/dx] applied to x → x²(1) − d/dx(x²) = x² − 2x
        // At x=3: 9 − 6 = 3
        let square = |x: f64| x * x;
        let deriv_at = |x: f64| 2.0 * x; // d/dx(x²) = 2x, but as operators this is tricky
                                         // Simpler: [f,g](x) = f(g(x)) - g(f(x))
                                         // f(x) = x+1, g(x) = 2x → f(g(x))=2x+1, g(f(x))=2(x+1)=2x+2
                                         // [f,g](x) = (2x+1) - (2x+2) = -1
        let f = |x: f64| x + 1.0;
        let g = |x: f64| 2.0 * x;
        let comm = commutator(f, g);
        assert!((comm(0.0) - (-1.0)).abs() < 1e-10);
        assert!((comm(100.0) - (-1.0)).abs() < 1e-10); // constant!
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l086__commutator.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__commutator.rs bytes=1536 sha256=812cc5460769c31a1e66a856c6eb65157828daac90ae0b252ba2b835db5f2df5

use crate::ascent::algebra::lambdas::l000_1::op_add::op_sub;

pub fn commutator<A, F, G>(a: F, b: G) -> impl Fn(A) -> A
where
    A: std::ops::Sub<Output = A> + Clone,
    F: Fn(A) -> A + Clone,
    G: Fn(A) -> A + Clone,
{
    let a1 = a.clone();
    let b1 = b.clone();
    let a2 = a;
    let b2 = b;

    let ab = move |x: A| a1(b1(x));
    let ba = move |x: A| b2(a2(x));

    op_sub(ab, ba)
}

pub fn anticommutator<A, F, G>(a: F, b: G) -> impl Fn(A) -> A
where
    A: std::ops::Add<Output = A> + Clone,
    F: Fn(A) -> A + Clone,
    G: Fn(A) -> A + Clone,
{
    let a1 = a.clone();
    let b1 = b.clone();
    let a2 = a;
    let b2 = b;

    let ab = move |x: A| a1(b1(x));
    let ba = move |x: A| b2(a2(x));

    crate::ascent::algebra::lambdas::l000_1::op_add::op_add(ab, ba)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_commutator_commuting() {
        let double = |x: f64| 2.0 * x;
        let triple = |x: f64| 3.0 * x;
        let comm = commutator(double, triple);
        assert!((comm(5.0)).abs() < 1e-10);
    }

    #[test]
    fn test_commutator_noncommuting() {
        let square = |x: f64| x * x;
        let deriv_at = |x: f64| 2.0 * x; // d/dx(x²) = 2x, but as operators this is tricky
        let f = |x: f64| x + 1.0;
        let g = |x: f64| 2.0 * x;
        let comm = commutator(f, g);
        assert!((comm(0.0) - (-1.0)).abs() < 1e-10);
        assert!((comm(100.0) - (-1.0)).abs() < 1e-10); // constant!
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__commutator.rs
