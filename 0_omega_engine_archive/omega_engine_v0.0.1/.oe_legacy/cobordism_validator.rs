
use super::tqft::{Cobordism, FrobeniusAlgebra, TQFTFunctor};
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub enum CobordismTear {
    FrobeniusViolation(String),
    BoundaryMismatch {
        step: usize,
        outgoing: usize,
        incoming: usize,
    },
    DegeneratePartition { genus: u32, value: f64 },
    FunctorialityBroken { step: usize, max_deviation: f64 },
    EmptyChain,
}

impl std::fmt::Display for CobordismTear {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            CobordismTear::FrobeniusViolation(msg) => write!(f, "Frobenius violation: {}", msg),
            CobordismTear::BoundaryMismatch {
                step,
                outgoing,
                incoming,
            } => write!(
                f,
                "Boundary mismatch at step {}: {} outgoing ≠ {} incoming",
                step, outgoing, incoming
            ),
            CobordismTear::DegeneratePartition { genus, value } => write!(
                f,
                "Degenerate partition function Z(Σ_{}) = {}",
                genus, value
            ),
            CobordismTear::FunctorialityBroken {
                step,
                max_deviation,
            } => write!(
                f,
                "Functoriality broken at step {}: deviation {:.6}",
                step, max_deviation
            ),
            CobordismTear::EmptyChain => write!(f, "Empty cobordism chain"),
        }
    }
}

pub struct CobordismValidator {
    pub functor: TQFTFunctor,
    pub tolerance: f64,
}

impl CobordismValidator {
    pub fn new(algebra: FrobeniusAlgebra) -> Self {
        Self {
            functor: TQFTFunctor::new(algebra),
            tolerance: 1e-10,
        }
    }

    pub fn with_tolerance(mut self, tol: f64) -> Self {
        self.tolerance = tol;
        self
    }

    pub fn validate_frobenius(&self) -> Result<(), CobordismTear> {
        self.functor
            .algebra
            .verify_all_axioms(self.tolerance)
            .map_err(|e| CobordismTear::FrobeniusViolation(e.to_string()))
    }

    pub fn validate_boundary_matching(&self, chain: &[Cobordism]) -> Result<(), CobordismTear> {
        if chain.is_empty() {
            return Err(CobordismTear::EmptyChain);
        }

        {
            let mut __iter = (0..(chain.len() - 1)).into_iter();
            loop {
                match __iter.next() {
                    Some(i) => {
                        let outgoing = chain[i].n_outgoing;
                        let incoming = chain[i + 1].n_incoming;
                        if outgoing != incoming {
                            return Err(CobordismTear::BoundaryMismatch {
                                step: i,
                                outgoing,
                                incoming,
                            });
                        }
                    }
                    None => break,
                }
            }
        }

        Ok(())
    }

    pub fn validate_partition(&self, genus: u32) -> Result<f64, CobordismTear> {
        let z = self.functor.partition_function(genus);
        if z.abs() < self.tolerance {
            return Err(CobordismTear::DegeneratePartition { genus, value: z });
        }
        Ok(z)
    }

    pub fn validate_functoriality(
        &self,
        cob1: &Cobordism,
        cob2: &Cobordism,
    ) -> Result<(), CobordismTear> {
        if cob1.n_outgoing != cob2.n_incoming {
            return Err(CobordismTear::BoundaryMismatch {
                step: 0,
                outgoing: cob1.n_outgoing,
                incoming: cob2.n_incoming,
            });
        }

        let input_dim = self.functor.apply_object(cob1.n_incoming);
        let mut max_dev = 0.0f64;

        {
            let mut __iter = (0..input_dim.min(20)).into_iter();
            loop {
                match __iter.next() {
                    Some(i) => {
                        let mut input = vec![0.0; input_dim];
                        input[i] = 1.0;

                        let sequential = self.functor.compose_cobordisms(cob1, cob2, &input);

                        let intermediate = self.functor.apply_cobordism(cob1, &input);
                        let composed = self.functor.apply_cobordism(cob2, &intermediate);

                        {
                            let mut __iter = (0..sequential.len()).into_iter();
                            loop {
                                match __iter.next() {
                                    Some(j) => {
                                        let dev = (sequential[j] - composed[j]).abs();
                                        max_dev = max_dev.max(dev);
                                    }
                                    None => break,
                                }
                            }
                        }
                    }
                    None => break,
                }
            }
        }

        if max_dev > self.tolerance {
            return Err(CobordismTear::FunctorialityBroken {
                step: 0,
                max_deviation: max_dev,
            });
        }

        Ok(())
    }

    pub fn validate_chain(&self, chain: &[Cobordism]) -> Result<(), CobordismTear> {
        self.validate_frobenius()?;

        self.validate_boundary_matching(chain)?;

        {
            let mut __iter = (0..(chain.len() - 1)).into_iter();
            loop {
                match __iter.next() {
                    Some(i) => {
                        self.validate_functoriality(&chain[i], &chain[i + 1])
                            .map_err(|e| match e {
                                CobordismTear::FunctorialityBroken { max_deviation, .. } => {
                                    CobordismTear::FunctorialityBroken {
                                        step: i,
                                        max_deviation,
                                    }
                                }
                                other => other,
                            })?;
                    }
                    None => break,
                }
            }
        }

        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_trivial_algebra_valid() {
        let v = CobordismValidator::new(FrobeniusAlgebra::trivial());
        assert!(v.validate_frobenius().is_ok());
    }

    #[test]
    fn test_group_algebra_valid() {
        let v = CobordismValidator::new(FrobeniusAlgebra::group_algebra(3));
        assert!(v.validate_frobenius().is_ok());
    }

    #[test]
    fn test_valid_chain_passes() {
        let v = CobordismValidator::new(FrobeniusAlgebra::trivial());
        let chain = vec![
            Cobordism::cup(),      // ∅ → S¹
            Cobordism::cylinder(), // S¹ → S¹
            Cobordism::cap(),      // S¹ → ∅
        ];
        assert!(v.validate_chain(&chain).is_ok());
    }

    #[test]
    fn test_boundary_mismatch_detected() {
        let v = CobordismValidator::new(FrobeniusAlgebra::trivial());
        let chain = vec![
            Cobordism::pants(), // S¹⊔S¹ → S¹
            Cobordism::pants(), // S¹⊔S¹ → S¹ (needs 2 incoming, gets 1)
        ];
        match v.validate_chain(&chain) {
            Err(CobordismTear::BoundaryMismatch {
                outgoing: 1,
                incoming: 2,
                ..
            }) => {}
            other => panic!("Expected BoundaryMismatch, got {:?}", other),
        }
    }

    #[test]
    fn test_empty_chain_rejected() {
        let v = CobordismValidator::new(FrobeniusAlgebra::trivial());
        match v.validate_boundary_matching(&[]) {
            Err(CobordismTear::EmptyChain) => {}
            other => panic!("Expected EmptyChain, got {:?}", other),
        }
    }

    #[test]
    fn test_partition_sphere_nonzero() {
        let v = CobordismValidator::new(FrobeniusAlgebra::trivial());
        let z = v.validate_partition(0).unwrap();
        assert!(z.abs() > 1e-12, "Z(S²) should be non-zero: {}", z);
    }

    #[test]
    fn test_partition_torus_group_algebra() {
        let v = CobordismValidator::new(FrobeniusAlgebra::group_algebra(3));
        let z = v.validate_partition(1).unwrap();
        assert!(z.abs() > 0.5, "Z(T²) for k[Z/3Z] should be non-zero: {}", z);
    }

    #[test]
    fn test_functoriality_cylinder_cylinder() {
        let v = CobordismValidator::new(FrobeniusAlgebra::group_algebra(2));
        assert!(v
            .validate_functoriality(&Cobordism::cylinder(), &Cobordism::cylinder())
            .is_ok());
    }

    #[test]
    fn test_cobordism_tear_serializable() {
        let tear = CobordismTear::BoundaryMismatch {
            step: 2,
            outgoing: 1,
            incoming: 3,
        };
        let json = serde_json::to_string(&tear).unwrap();
        let restored: CobordismTear = serde_json::from_str(&json).unwrap();
        assert_eq!(restored, tear);
    }

    #[test]
    fn test_semisimple_chain() {
        let v = CobordismValidator::new(FrobeniusAlgebra::semisimple(&[1, 1]));
        assert!(v.validate_frobenius().is_ok());
        let chain = vec![Cobordism::cup(), Cobordism::handle(), Cobordism::cap()];
        assert!(v.validate_chain(&chain).is_ok());
    }
}
