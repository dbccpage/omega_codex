use crate::ascent::lambdas::l151::uros::Compress;

pub trait FAlgebra<F, A> {
    fn evaluate(&self, f: F) -> A;
}

pub fn uros_finitary_initial_algebra() -> Compress {
    Compress::new(crate::ascent::lambdas::l151::uros::TypesToposPresheaf::default())
}
