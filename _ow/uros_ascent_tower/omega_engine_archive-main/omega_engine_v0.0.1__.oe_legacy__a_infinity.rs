

use crate::ascent::theory::metas::meta_10::anomalon::OmegaVerdict;

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Lagrangian {
    pub name: String,
    pub is_exact: bool,
}

impl Lagrangian {
    pub fn self_floer_homology(&self) -> OmegaVerdict {
        if self.is_exact {
            OmegaVerdict::Diamond
        } else {
            OmegaVerdict::Coal
        }
    }
}

#[derive(Debug, Clone)]
pub struct FloerGenerator {
    pub point_id: String,
    pub orientation_sign: i32, // +1 or -1
}

#[derive(Debug, Clone)]
pub struct FloerComplex {
    pub l0: Lagrangian,
    pub l1: Lagrangian,
    pub generators: Vec<FloerGenerator>,
}

impl FloerComplex {
    pub fn new(l0: Lagrangian, l1: Lagrangian, generators: Vec<FloerGenerator>) -> Self {
        FloerComplex { l0, l1, generators }
    }
}

pub struct FukayaCategory;

impl FukayaCategory {
    pub fn mu_1(complex: &FloerComplex) -> FloerComplex {
        FloerComplex::new(
            complex.l0.clone(),
            complex.l1.clone(),
            complex
                .generators
                .iter()
                .map(|g| FloerGenerator {
                    point_id: format!("d({})", g.point_id),
                    orientation_sign: -g.orientation_sign,
                })
                .collect(),
        )
    }

    pub fn mu_2(c1: &FloerComplex, c2: &FloerComplex) -> Result<FloerComplex, String> {
        if c1.l0 != c2.l1 {
            return Err("Lagrangian bounds must match for μ_2 composition (L0->L1, L1->L2)".into());
        }

        let mut composed_gens = Vec::new();
        for g1 in &c1.generators {
            for g2 in &c2.generators {
                composed_gens.push(FloerGenerator {
                    point_id: format!("{}_{}", g2.point_id, g1.point_id),
                    orientation_sign: g1.orientation_sign * g2.orientation_sign,
                });
            }
        }

        Ok(FloerComplex::new(
            c2.l0.clone(),
            c1.l1.clone(),
            composed_gens,
        ))
    }

    pub fn test_symplectomorphism(target: &Lagrangian) -> OmegaVerdict {
        if target.is_exact {
            OmegaVerdict::Diamond
        } else {
            OmegaVerdict::Coal
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn exact_lagrangian(name: &str) -> Lagrangian {
        Lagrangian {
            name: name.to_string(),
            is_exact: true,
        }
    }

    fn non_exact_lagrangian(name: &str) -> Lagrangian {
        Lagrangian {
            name: name.to_string(),
            is_exact: false,
        }
    }

    #[test]
    fn test_exact_lagrangian_gives_diamond() {
        let l = exact_lagrangian("cotangent_fiber");
        assert_eq!(l.self_floer_homology(), OmegaVerdict::Diamond);
    }

    #[test]
    fn test_non_exact_lagrangian_gives_coal() {
        let l = non_exact_lagrangian("torus_fiber");
        assert_eq!(l.self_floer_homology(), OmegaVerdict::Coal);
    }

    #[test]
    fn test_mu_1_reverses_orientation() {
        let l0 = exact_lagrangian("L0");
        let l1 = exact_lagrangian("L1");
        let gens = vec![
            FloerGenerator {
                point_id: "p1".into(),
                orientation_sign: 1,
            },
            FloerGenerator {
                point_id: "p2".into(),
                orientation_sign: -1,
            },
        ];
        let complex = FloerComplex::new(l0, l1, gens);
        let diff = FukayaCategory::mu_1(&complex);

        assert_eq!(diff.generators.len(), 2);
        assert_eq!(diff.generators[0].orientation_sign, -1);
        assert_eq!(diff.generators[1].orientation_sign, 1);
        assert_eq!(diff.generators[0].point_id, "d(p1)");
    }

    #[test]
    fn test_mu_2_composition_success() {
        let l0 = exact_lagrangian("L0");
        let l1 = exact_lagrangian("L1");
        let l2 = exact_lagrangian("L2");

        let c1 = FloerComplex::new(
            l1.clone(),
            l2.clone(),
            vec![FloerGenerator {
                point_id: "q".into(),
                orientation_sign: 1,
            }],
        );
        let c2 = FloerComplex::new(
            l0.clone(),
            l1.clone(),
            vec![FloerGenerator {
                point_id: "p".into(),
                orientation_sign: -1,
            }],
        );

        let composed = FukayaCategory::mu_2(&c1, &c2);
        assert!(composed.is_ok());
        let result = composed.unwrap();
        assert_eq!(result.l0, l0);
        assert_eq!(result.l1, l2);
        assert_eq!(result.generators.len(), 1);
        assert_eq!(result.generators[0].orientation_sign, -1);
    }

    #[test]
    fn test_mu_2_boundary_mismatch() {
        let l0 = exact_lagrangian("L0");
        let l1 = exact_lagrangian("L1");
        let l2 = exact_lagrangian("L2");

        let c1 = FloerComplex::new(l0.clone(), l1, vec![]);
        let c2 = FloerComplex::new(l0, l2, vec![]);

        let result = FukayaCategory::mu_2(&c1, &c2);
        assert!(
            result.is_err(),
            "Mismatched Lagrangian boundaries should fail"
        );
    }

    #[test]
    fn test_symplectomorphism_exact() {
        let l = exact_lagrangian("test");
        assert_eq!(
            FukayaCategory::test_symplectomorphism(&l),
            OmegaVerdict::Diamond
        );
    }

    #[test]
    fn test_symplectomorphism_non_exact() {
        let l = non_exact_lagrangian("test");
        assert_eq!(
            FukayaCategory::test_symplectomorphism(&l),
            OmegaVerdict::Coal
        );
    }

    #[test]
    fn test_lagrangian_equality() {
        let a = exact_lagrangian("L");
        let b = exact_lagrangian("L");
        let c = non_exact_lagrangian("L");
        assert_eq!(a, b);
        assert_ne!(a, c);
    }
}
