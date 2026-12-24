

use serde::{Deserialize, Serialize};

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct LeanUnivalentEvaluation {
    pub base_state: String,
    pub loop_space_cardinality: usize,
    pub strictly_reflexive: bool,
    pub coboundary_norm: f64,
}

impl LeanUnivalentEvaluation {
    pub fn mock_sign_problem_defect() -> Self {
        Self {
            base_state: "State_A".to_string(),
            loop_space_cardinality: 2, // 1 for +1 (refl), 1 for -1 (defect)
            strictly_reflexive: false,
            coboundary_norm: 1.0,
        }
    }

    pub fn mock_trivial_commutative() -> Self {
        Self {
            base_state: "State_C".to_string(),
            loop_space_cardinality: 1, // Exclusively `refl(C)`
            strictly_reflexive: true,
            coboundary_norm: 0.0,
        }
    }
}

#[derive(Clone, Debug)]
pub struct LoopSpaceRestrictor {
    pub univalent_proof: LeanUnivalentEvaluation,
}

impl LoopSpaceRestrictor {
    pub fn new(proof: LeanUnivalentEvaluation) -> Self {
        Self {
            univalent_proof: proof,
        }
    }

    pub fn generates_intuitionistic_subobject(&self) -> bool {
        !self.univalent_proof.strictly_reflexive
    }

    pub fn calculate_forcing_cost(&self) -> f64 {
        if self.univalent_proof.strictly_reflexive {
            0.0
        } else {
            self.univalent_proof.coboundary_norm
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_trivial_commutative_identity_preserves_boolean_core() {
        let lean_proof = LeanUnivalentEvaluation::mock_trivial_commutative();
        let restrictor = LoopSpaceRestrictor::new(lean_proof);

        assert_eq!(restrictor.generates_intuitionistic_subobject(), false);
        assert_eq!(restrictor.calculate_forcing_cost(), 0.0);
    }

    #[test]
    fn test_phase_flip_defect_forces_intuitionistic_gap() {
        let lean_proof = LeanUnivalentEvaluation::mock_sign_problem_defect();
        let restrictor = LoopSpaceRestrictor::new(lean_proof);

        assert_eq!(restrictor.generates_intuitionistic_subobject(), true);
        assert!((restrictor.calculate_forcing_cost() - 1.0).abs() < 1e-10);
    }

    #[test]
    fn test_mock_trivial_commutative_values() {
        let eval = LeanUnivalentEvaluation::mock_trivial_commutative();
        assert_eq!(eval.base_state, "State_C");
        assert_eq!(eval.loop_space_cardinality, 1);
        assert!(eval.strictly_reflexive);
        assert_eq!(eval.coboundary_norm, 0.0);
    }

    #[test]
    fn test_mock_sign_problem_defect_values() {
        let eval = LeanUnivalentEvaluation::mock_sign_problem_defect();
        assert_eq!(eval.base_state, "State_A");
        assert_eq!(eval.loop_space_cardinality, 2);
        assert!(!eval.strictly_reflexive);
        assert_eq!(eval.coboundary_norm, 1.0);
    }

    #[test]
    fn test_custom_evaluation_high_cardinality() {
        let eval = LeanUnivalentEvaluation {
            base_state: "custom".to_string(),
            loop_space_cardinality: 10,
            strictly_reflexive: false,
            coboundary_norm: 5.0,
        };
        let restrictor = LoopSpaceRestrictor::new(eval);
        assert!(restrictor.generates_intuitionistic_subobject());
        assert!((restrictor.calculate_forcing_cost() - 5.0).abs() < 1e-10);
    }

    #[test]
    fn test_lean_evaluation_serde_roundtrip() {
        let eval = LeanUnivalentEvaluation::mock_sign_problem_defect();
        let json = serde_json::to_string(&eval).unwrap();
        let deserialized: LeanUnivalentEvaluation = serde_json::from_str(&json).unwrap();
        assert_eq!(deserialized.base_state, eval.base_state);
        assert_eq!(
            deserialized.loop_space_cardinality,
            eval.loop_space_cardinality
        );
        assert_eq!(deserialized.strictly_reflexive, eval.strictly_reflexive);
        assert!((deserialized.coboundary_norm - eval.coboundary_norm).abs() < 1e-10);
    }
}
