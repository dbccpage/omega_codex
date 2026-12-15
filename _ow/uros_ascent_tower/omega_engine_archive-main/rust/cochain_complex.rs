// Cochain Complex — Layer 3 of the algebra tower.
//
// The canonical `CochainComplex` trait is defined in `chain_complex.rs`
// beside `ChainComplex` so the dual law surfaces stay in one place.

pub use super::chain_complex::CochainComplex;

#[cfg(test)]
mod tests {
    use super::*;
    use crate::obstruction_engine::algebra::linear::module::{Graded, Module};

    #[derive(Clone, Debug, PartialEq)]
    struct Elem {
        value: i64,
        deg: i32,
    }

    impl Module<i64> for Elem {
        fn zero_module() -> Self {
            Elem { value: 0, deg: 0 }
        }
        fn add_mod(&self, rhs: &Self) -> Self {
            Elem {
                value: self.value + rhs.value,
                deg: self.deg,
            }
        }
        fn neg_mod(&self) -> Self {
            Elem {
                value: -self.value,
                deg: self.deg,
            }
        }
        fn scale(&self, r: &i64) -> Self {
            Elem {
                value: self.value * r,
                deg: self.deg,
            }
        }
    }

    impl Graded for Elem {
        type Degree = i32;
        fn degree(&self) -> i32 {
            self.deg
        }
    }

    // Trivial: δ = 0
    struct TrivialCochain;
    impl CochainComplex<i64> for TrivialCochain {
        type Element = Elem;
        fn coboundary(&self, _x: &Elem) -> Elem {
            Elem::zero_module()
        }
    }

    // Broken: δ = identity (δ² ≠ 0)
    struct BrokenCochain;
    impl CochainComplex<i64> for BrokenCochain {
        type Element = Elem;
        fn coboundary(&self, x: &Elem) -> Elem {
            x.clone()
        }
    }

    #[test]
    fn trivial_cochain_delta_squared_zero() {
        let cx = TrivialCochain;
        assert!(cx.check_delta_squared_zero(&Elem { value: 5, deg: 0 }));
    }

    #[test]
    fn broken_cochain_delta_squared_nonzero() {
        let cx = BrokenCochain;
        assert!(!cx.check_delta_squared_zero(&Elem { value: 5, deg: 0 }));
    }

    #[test]
    fn trivial_coboundary_is_zero() {
        let cx = TrivialCochain;
        assert!(cx.coboundary(&Elem { value: 42, deg: 1 }).is_zero_mod());
    }
}
