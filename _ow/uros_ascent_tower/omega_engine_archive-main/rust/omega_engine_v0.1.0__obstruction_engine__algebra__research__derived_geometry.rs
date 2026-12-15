//! Derived geometry (chain-level geometry)

use super::marker::{ResearchAlgebra, UnverifiedStructure};

pub trait DerivedSpace: ResearchAlgebra + UnverifiedStructure {
    type ChainComplex;

    fn cotangent_complex(&self) -> Self::ChainComplex;
}
