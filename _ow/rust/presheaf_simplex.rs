#[derive(Debug, Clone, PartialEq)]
pub enum PresheafSimplex<F> {
    Zero(F),
    One(F, F, f64),
    Two(F, F, F, f64),
    Three(F, F, F, F, f64),
}

impl<F> PresheafSimplex<F> {}
