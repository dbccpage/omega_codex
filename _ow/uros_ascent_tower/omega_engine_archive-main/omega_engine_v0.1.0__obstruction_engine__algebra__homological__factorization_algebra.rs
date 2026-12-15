//! STUB: Data placeholder only. Requires structure maps and locality axioms
//! before this qualifies as a factorization algebra implementation.
//! DO NOT import this in production code until locality and associativity
//! of structure maps are implemented and tested.

#[derive(Debug, Clone, PartialEq)]
pub struct FactorizationAlgebra {
    pub region_dims: Vec<usize>,
    pub structure_maps: Vec<(usize, usize)>,
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn factorization_algebra_placeholder_construction_roundtrips() {
        let fa = FactorizationAlgebra {
            region_dims: vec![2, 3],
            structure_maps: vec![(0, 1)],
        };
        assert_eq!(fa.region_dims.len(), 2);
        assert_eq!(fa.structure_maps.len(), 1);
    }

    #[test]
    fn factorization_algebra_clone_eq() {
        let fa = FactorizationAlgebra {
            region_dims: vec![1],
            structure_maps: vec![],
        };
        let fa2 = fa.clone();
        assert_eq!(fa, fa2);
    }

    #[test]
    fn factorization_algebra_debug_smoke() {
        let fa = FactorizationAlgebra {
            region_dims: vec![],
            structure_maps: vec![],
        };
        let debug = format!("{:?}", fa);
        assert!(debug.contains("FactorizationAlgebra"));
    }
}
