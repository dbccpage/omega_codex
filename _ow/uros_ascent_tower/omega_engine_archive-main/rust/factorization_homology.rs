//! Factorization homology (local-to-global integration)

use super::marker::{ResearchAlgebra, UnverifiedStructure};

pub trait FactorizationHomology: ResearchAlgebra + UnverifiedStructure {
    type Manifold;
    type Algebra;
    type Result;

    fn integrate(&self, manifold: &Self::Manifold, algebra: &Self::Algebra) -> Self::Result;
}
