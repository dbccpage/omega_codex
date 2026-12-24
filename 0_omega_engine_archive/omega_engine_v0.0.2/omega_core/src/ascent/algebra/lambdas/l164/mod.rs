pub mod everett;

// Bridge: re-export A20RootLattice from l420 to localize the upward dependency.
// l420 is the Coxeter geometry primitive (A_20 root system). Its content is
// foundational (Tier 0 math) but addressed at l420 for Dynkin mapping reasons.
// This re-export lets everett.rs use `super::` instead of reaching to l420,
// confining the dependency inversion to this single declaration.
// TODO(tower): migrate a20_root_lattice.rs to a lower tier when the Tower
//   address allocation is refactored.
pub use crate::ascent::lambdas::l420::a20_root_lattice::{
    A20RootLattice, RootVector, A20_DIMENSION, TOTAL_ROOT_LAMBDAS,
};
