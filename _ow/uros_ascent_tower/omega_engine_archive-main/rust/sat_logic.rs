// Exact Boolean Algebra and Lattice traits.

use std::fmt::Debug;

pub trait Lattice: Clone + PartialEq + Debug {
    fn meet(&self, other: &Self) -> Self;
    fn join(&self, other: &Self) -> Self;
}

pub trait BoundedLattice: Lattice {
    fn top() -> Self;
    fn bottom() -> Self;
}

pub trait BooleanAlgebra: BoundedLattice {
    fn not(&self) -> Self;
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Dummy lattice for compilation test
    #[derive(Debug, Clone, PartialEq)]
    struct DummyBool(bool);

    impl Lattice for DummyBool {
        fn meet(&self, other: &Self) -> Self {
            DummyBool(self.0 && other.0)
        }
        fn join(&self, other: &Self) -> Self {
            DummyBool(self.0 || other.0)
        }
    }

    impl BoundedLattice for DummyBool {
        fn top() -> Self {
            DummyBool(true)
        }
        fn bottom() -> Self {
            DummyBool(false)
        }
    }

    impl BooleanAlgebra for DummyBool {
        fn not(&self) -> Self {
            DummyBool(!self.0)
        }
    }

    #[test]
    fn test_dummy_bool_evals() {
        let a = DummyBool(true);
        let b = DummyBool(false);
        assert_eq!(a.meet(&b), DummyBool(false));
        assert_eq!(a.join(&b), DummyBool(true));
        assert_eq!(a.not(), DummyBool(false));
        assert_eq!(
            DummyBool::top().meet(&DummyBool::bottom()),
            DummyBool::bottom()
        );
    }
}
