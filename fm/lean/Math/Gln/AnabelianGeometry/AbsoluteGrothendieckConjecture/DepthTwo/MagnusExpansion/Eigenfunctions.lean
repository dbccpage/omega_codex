import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.KummerCocycle.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.TateBound.TwistedAction

namespace AbsoluteGrothendieck.SenOperatorDepthTwo.Top

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo

theorem eigenCovectorTransfer_holds (p : ℕ) [Fact p.Prime] : eigenCovectorTransfer p := by
  intro H0 V _ _ h ρ μ A hrel H' m c k hc hspan
  refine ⟨fun l σ hσ v => ?_, fun d => ?_⟩
  · have e1 : magnusCoordCombination p μ (c l) (ρ σ v) =
        ∑ w', (∑ w, c l w * repMatrixComplexPadic p A σ w w') * padicIntToComplexPadic p (μ v w'.1) := by
      simp only [magnusCoordCombination, hrel, repMatrixComplexPadic, padicIntToComplexPadic, map_sum, map_mul, Finset.mul_sum,
        Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w' _ => Finset.sum_congr rfl fun w _ => by ring
    rw [e1]
    simp only [hc l σ hσ]
    simp only [magnusCoordCombination, AbsoluteGrothendieck.MultivariableSenOperator.TA.inertia_smul_finset_sum, AbsoluteGrothendieck.MultivariableSenOperator.TA.inertia_smul_mul₂, padicIntToComplexPadic,
      AbsoluteGrothendieck.SenDataFromTilt.KummerCocycleData.padicInertiaSubgroup_smul_padicInt_coe, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w' _ => by ring
  · obtain ⟨t, rfl⟩ := hspan d
    refine ⟨t, funext fun v => ?_⟩
    simp only [magnusCoordCombination, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun w _ => by ring

end AbsoluteGrothendieck.SenOperatorDepthTwo.Top
