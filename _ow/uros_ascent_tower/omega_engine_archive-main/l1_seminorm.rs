//! Type-enforced limits extracting canonical ℓ¹ seminorms onto strict EdgeCochain primitives.
//! This ensures there exists NO mechanism for generalized algebraic evaluation via alternate norms.

mod sealed {
    pub trait Sealed {}
}

#[derive(Debug, Clone)]
pub struct EdgeCochain {
    pub values: Vec<f64>,
}

#[derive(Debug, Clone, Copy)]
pub struct L1CochainNorm;

impl sealed::Sealed for L1CochainNorm {}

/// The solely supported operation limit bridging canonical values functionally.
pub trait LawfulCochainNorm: sealed::Sealed {
    fn eval(&self, values: &[f64]) -> f64;
}

impl LawfulCochainNorm for L1CochainNorm {
    fn eval(&self, values: &[f64]) -> f64 {
        values.iter().map(|x| x.abs()).sum()
    }
}

impl EdgeCochain {
    /// Mathematically evaluates absolute canonical limits ensuring strict topological restriction invariants.
    pub fn phi1(&self) -> f64 {
        L1CochainNorm.eval(&self.values)
    }
}
