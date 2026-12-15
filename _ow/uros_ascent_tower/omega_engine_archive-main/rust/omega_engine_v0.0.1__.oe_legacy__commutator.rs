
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
