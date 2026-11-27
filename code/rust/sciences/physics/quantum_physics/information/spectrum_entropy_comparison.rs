//! Quantum-state versus rational-spectrum entropy comparison.
#[cfg(test)]
mod tests {
    use engine_finite_probability::rational_spectrum_entropy::*;
    use engine_number_theory::integer_factorization::FactorizationBudget;
    use engine_number_theory::rational::{ri, rq, Rational};
    use num_bigint::BigInt;
    fn budget() -> FactorizationBudget {
        FactorizationBudget {
            max_operations: 1000000,
        }
    }
    #[test]
    fn entropy_enclosures_have_declared_width_and_intersect_density_enclosures() {
        let spectrum = RationalSpectrum::try_new(vec![(rq(3, 4), 1), (rq(1, 4), 1)]).unwrap();
        let enclosure = spectrum
            .log_reduction(budget())
            .unwrap()
            .enclosure(64)
            .unwrap();
        assert!(enclosure.diam() <= Rational::new(1.into(), BigInt::from(1) << 64));
        let rho = crate::density_matrix::ExactDensityMatrix::try_new(
            linear_algebra::exact_field::matrix::from_rows(vec![
                vec![
                    engine_functional::operator_theory::exact_hermitian::gq(3, 4, 0, 1),
                    engine_functional::operator_theory::exact_hermitian::gi(0, 0),
                ],
                vec![
                    engine_functional::operator_theory::exact_hermitian::gi(0, 0),
                    engine_functional::operator_theory::exact_hermitian::gq(1, 4, 0, 1),
                ],
            ])
            .unwrap(),
        )
        .unwrap();
        let other = crate::entropy::Entropy::von_neumann_enclosure(&rho, 32).unwrap();
        assert!(enclosure.lo() <= other.hi() && other.lo() <= enclosure.hi());
    }
}
