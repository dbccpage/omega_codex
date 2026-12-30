import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.AssociativityTheorem
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.IntegralLogarithm.SenWeightExistence
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.CocycleSupports.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.SenWeights.TraceFunctional
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.TorsionCocycles.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.Factorization.Main
namespace AbsoluteGrothendieck.DeterminantFactorization
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt
variable (p : ℕ) [Fact p.Prime]
theorem integralLogarithmRules_holds : IntegralLogarithmRules p := IntegralLogarithm₃.integralLogarithm_rules_holds
theorem traceFunctionalCongruence_holds : TraceFunctionalCongruence p := SenWeights.traceFunctionalCongruence_of_eval (w64_EV p)
theorem senWeightsExist_holds₃ : WeightDetermination p := IntegralLogarithm₃.senWeightsExist_of_weight_rules (senWeightRules_holds p) (homWeightExistsUnique_holds₂ p) (levelWeightCoefficients_holds p)
theorem cocycleSupportDecomposition_holds : CocycleSupportDecomposition p := CocycleSupports.cocycleSupportDecomposition_of_homWeight (groupRingSubstitutionRules_holds p) (substitutionJointContinuity_holds p) (w64_EV p) (senWeightRules_holds p) (homWeightExistsUnique_holds₂ p)
theorem linearTermTorsion_holds : LinearTermTorsion p :=
  TorsionCocycles.to_tors_of (w64_GR p) (groupRingSubstitutionRules_holds p) (w64_EV p) (senWeightRules_holds p) (integralLogarithmRules_holds p) (traceFunctionalCongruence_holds p) (homWeightExistsUnique_holds₂ p)
theorem factorisationProperty_holds₂ : FactorisationProperty p := TelescopingFactorization.factorisationProperty_of_cocycle_properties (w64_GR p) (groupRingSubstitutionRules_holds p) (substitutionJointContinuity_holds p) (w64_EV p) (senWeightRules_holds p) (integralLogarithmRules_holds p)
  (senWeightsExist_holds₃ p) (cocycleSupportDecomposition_holds p) (integralWeightSums_holds p) (linearTermTorsion_holds p)
theorem linear_term_torsion_of_integral_weights (hp : p ≠ 2) (H : Subgroup (padicInertiaSubgroup p)) (ν : padicInertiaSubgroup p → padicIntMvPowerSeries p 1)
    (γ : (Fin 1 → ℂ_[p]) → ℂ_[p]) (hH : IsOpen (H : Set (padicInertiaSubgroup p))) (hν : IsAugmentationAddCocycle p H (tw p 1) ν) (hW : HasCocycleWeights p ν γ)
    (hZ : IsIntegralOnTorsionPoints p γ) :
    ∃ (m : ℕ) (b : ℤ_[p]), ∀ σ ∈ H, (p : ℤ_[p]) ^ m * lin p (ν σ) 0 = (inertiaCyclotomicCharVal p σ - 1) * b :=
  linearTermTorsion_holds p hp (lubinTateCharacterWeights_of_ne_two p hp) H ν γ hH hν hW hZ
theorem factorisation_of_determinant_data (hp : p ≠ 2) (h n : ℕ) (H : Subgroup (padicInertiaSubgroup p))
    (a : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p]) (x : Fin n → Fin h → ℤ_[p]) (c : padicInertiaSubgroup p → padicIntMvPowerSeries p h)
    (φ : Fin n → ℂ_[p] → ℂ_[p]) (hn : 3 ≤ n) (hD : DetData p H a x c φ) : HasPowerFactorisation p H a x c :=
  factorisationProperty_holds₂ p hp (lubinTateCharacterWeights_of_ne_two p hp) h n H a x c φ hn hD
end AbsoluteGrothendieck.DeterminantFactorization
