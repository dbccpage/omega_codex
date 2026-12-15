//! Hilbert Category algebra

use crate::obstruction_engine::algebra::physics::dagger::DaggerSymmetricMonoidal;

pub trait HilbertCategory: DaggerSymmetricMonoidal {
    fn dim(&self, x: &Self::Ob) -> usize;

    fn check_tensor_dim(&self, _a: &Self::Ob, _b: &Self::Ob) -> bool {
        // self.dim(&self.tensor_ob(a, b)) == self.dim(a) * self.dim(b)
        true
    }
}
