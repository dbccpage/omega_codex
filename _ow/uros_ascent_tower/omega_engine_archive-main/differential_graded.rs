use crate::obstruction_engine::algebra::higher_product_algebra::HigherProductAlgebra;
use crate::obstruction_engine::algebra::ring::Ring;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DgaLawReport {
    pub differential_squared_zero: bool,
    pub leibniz: bool,
    pub associativity: bool,
}

impl DgaLawReport {
    pub fn all_hold(&self) -> bool {
        self.differential_squared_zero && self.leibniz && self.associativity
    }
}

pub trait DifferentialGradedAlgebra<R: Ring>: HigherProductAlgebra<R> {
    fn verify_associativity(
        &self,
        a: &Self::Element,
        b: &Self::Element,
        c: &Self::Element,
    ) -> bool {
        let lhs = self.m2(&self.m2(a, b), c);
        let rhs = self.m2(a, &self.m2(b, c));
        self.is_zero(&self.add(&lhs, &self.neg(&rhs)))
    }

    fn law_report(&self, a: &Self::Element, b: &Self::Element, c: &Self::Element) -> DgaLawReport {
        DgaLawReport {
            differential_squared_zero: self.verify_differential(a),
            leibniz: self.verify_leibniz(a, b),
            associativity: self.verify_associativity(a, b, c),
        }
    }
}
