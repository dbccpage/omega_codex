// Exact mathematical Group struct.
// Defines Group traits and nothing else.

use std::fmt::Debug;

pub trait Group: Clone + PartialEq + Debug {
    fn identity() -> Self;
    fn op(&self, other: &Self) -> Self;
    fn inv(&self) -> Self;
}

pub fn index_of_subgroup(group_order: usize, subgroup_order: usize) -> Option<usize> {
    if subgroup_order == 0 || group_order % subgroup_order != 0 {
        None
    } else {
        Some(group_order / subgroup_order)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Dummy Z3 group for trait validation
    #[derive(Debug, Clone, PartialEq)]
    struct Z3(u8);

    impl Group for Z3 {
        fn identity() -> Self {
            Z3(0)
        }
        fn op(&self, other: &Self) -> Self {
            Z3((self.0 + other.0) % 3)
        }
        fn inv(&self) -> Self {
            Z3((3 - self.0) % 3)
        }
    }

    #[test]
    fn z3_is_group() {
        let a = Z3(2);
        let b = Z3(2);
        assert_eq!(a.op(&b), Z3(1));
        assert_eq!(a.op(&a.inv()), Z3::identity());
    }

    #[test]
    fn subgroup_index_is_defined_for_divisors() {
        assert_eq!(index_of_subgroup(12, 3), Some(4));
        assert_eq!(index_of_subgroup(12, 5), None);
        assert_eq!(index_of_subgroup(12, 0), None);
    }
}
