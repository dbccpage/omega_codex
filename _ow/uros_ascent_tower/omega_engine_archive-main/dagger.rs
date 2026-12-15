//! Dagger category algebra

pub trait DaggerCategory:
    crate::obstruction_engine::algebra::category_theory::category::Category
{
    fn dagger(&self, f: &Self::Mor) -> Self::Mor;
    fn check_involution(&self, _f: &Self::Mor) -> bool {
        true
    }
    fn check_identity_dagger(&self, _x: &Self::Ob) -> bool {
        true
    }
}

pub trait DaggerSymmetricMonoidal: DaggerCategory {}
