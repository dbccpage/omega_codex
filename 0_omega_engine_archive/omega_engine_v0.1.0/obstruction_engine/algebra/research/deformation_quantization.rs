//! Deformation quantization (star product)

use super::marker::{ResearchAlgebra, UnverifiedStructure};

pub trait StarProduct: ResearchAlgebra + UnverifiedStructure {
    type AlgebraElement;

    fn star(&self, a: &Self::AlgebraElement, b: &Self::AlgebraElement) -> Self::AlgebraElement;
}
