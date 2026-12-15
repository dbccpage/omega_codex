//! TQFT Functor Definition

use crate::obstruction_engine::algebra::category_theory::category::Category;
use crate::obstruction_engine::algebra::physics::hilbert::HilbertCategory;

pub trait TQFTFunctor {
    type BordismCat: Category; // Should be SymmetricMonoidal
    type HilbCat: HilbertCategory;

    fn map_ob(&self, x: &<Self::BordismCat as Category>::Ob) -> <Self::HilbCat as Category>::Ob;

    fn map_mor(&self, f: &<Self::BordismCat as Category>::Mor) -> <Self::HilbCat as Category>::Mor;
}
