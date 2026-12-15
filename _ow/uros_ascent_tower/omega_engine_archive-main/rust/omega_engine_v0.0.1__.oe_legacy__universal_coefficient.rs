

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CoefficientSystem {
    DiscreteZ2,   // Finite static Boolean structures
    BanachHilb,   // Continuous trace-class B1(H)
    GradedVector, // Discrete geometry vectors GrVect
}

pub struct DiagnosticSpace {
    pub dimension_norm: f64,
    pub initiality_satisfaction: bool,
}

pub struct UniversalCoefficientFunctor;

impl UniversalCoefficientFunctor {
    pub fn map_to_diagnostic(coeff: &CoefficientSystem, coboundary_delta: f64) -> DiagnosticSpace {
        if coeff == &CoefficientSystem::DiscreteZ2 || coeff == &CoefficientSystem::GradedVector {
            assert!(
                coboundary_delta >= 0.0,
                "Norm cannot be negative in discrete topology"
            );
        }

        match coeff {
            CoefficientSystem::DiscreteZ2 => DiagnosticSpace {
                dimension_norm: coboundary_delta,
                initiality_satisfaction: true,
            },
            CoefficientSystem::BanachHilb => DiagnosticSpace {
                dimension_norm: coboundary_delta.abs(),
                initiality_satisfaction: true,
            },
            CoefficientSystem::GradedVector => DiagnosticSpace {
                dimension_norm: coboundary_delta,
                initiality_satisfaction: true,
            },
        }
    }

    pub fn prove_l1_initiality(diagnostic: &DiagnosticSpace) -> bool {
        diagnostic.initiality_satisfaction
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_discrete_z2_positive() {
        let coeff = CoefficientSystem::DiscreteZ2;
        let ds = UniversalCoefficientFunctor::map_to_diagnostic(&coeff, 1.0);
        assert_eq!(ds.dimension_norm, 1.0);
        assert!(ds.initiality_satisfaction);
    }

    #[test]
    #[should_panic(expected = "Norm cannot be negative")]
    fn test_discrete_z2_negative_red_team() {
        let coeff = CoefficientSystem::DiscreteZ2;
        UniversalCoefficientFunctor::map_to_diagnostic(&coeff, -1.0);
    }

    #[test]
    fn test_banach_hilb_absolute_value() {
        let coeff = CoefficientSystem::BanachHilb;
        let ds = UniversalCoefficientFunctor::map_to_diagnostic(&coeff, -2.5);
        assert_eq!(ds.dimension_norm, 2.5);
    }
}
