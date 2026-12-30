import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.CuspRelations.FirstOrderJet
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.SenMatrix.Statement

namespace AbsoluteGrothendieck.SenOperatorDepthTwo.Core
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.SenDataFromTilt.Arch
  AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B MvPowerSeries Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem firstJetMap_semilinearMatrixAction_atEveryPrime (hp2 : 2 ≤ p) {h R : ℕ} (a : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p])
    (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)) (n : ℕ) (hc : sharpRootEpsilonSubOneAtEveryPrime p hp2 n ≠ 0)
    (σ : padicInertiaSubgroup p) (v : Fin R × (Fin h →₀ ℕ) → ℂ_[p]) :
    firstJetMap (sharpRootEpsilonSubOneAtEveryPrime p hp2 n) (semilinearMatrixAction p (rescaledActionMatrixAtEveryPrime p hp2 a U n) σ v) =
      semilinearMatrixAction p (firstJetAction a U) σ (firstJetMap (sharpRootEpsilonSubOneAtEveryPrime p hp2 n) v) := by
  have hcn : sharpRadiusElement p (cpTiltDataAtEveryPrime p hp2) (epsilonSubOneAtEveryPrime p hp2) n = sharpRootEpsilonSubOneAtEveryPrime p hp2 n := rfl
  rw [semilinearMatrixAction_eq_sum]
  funext x
  rw [firstJetMap_apply]
  unfold semilinearMatrixAction
  rw [← tsum_mul_right, tsum_eq_sum (s := Finset.univ.image jetBasisIndex)]
  · rw [Finset.sum_image (fun y _ y' _ hyy' => jetBasisIndex_inj hyy')]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [firstJetMap_apply]
    show untiltCocycleMatrix p (cpTiltDataAtEveryPrime p hp2) a U (epsilonSubOneAtEveryPrime p hp2) n σ (jetBasisIndex x) (jetBasisIndex y) *
        σ • v (jetBasisIndex y) * (sharpRootEpsilonSubOneAtEveryPrime p hp2 n ^ (jetBasisIndex x).2.degree)⁻¹ =
      firstJetAction a U σ x y * σ • (v (jetBasisIndex y) * (sharpRootEpsilonSubOneAtEveryPrime p hp2 n ^ (jetBasisIndex y).2.degree)⁻¹)
    have key : σ • (v (jetBasisIndex y) * (sharpRootEpsilonSubOneAtEveryPrime p hp2 n ^ (jetBasisIndex y).2.degree)⁻¹) =
        σ • v (jetBasisIndex y) * ((σ • sharpRootEpsilonSubOneAtEveryPrime p hp2 n) ^ (jetBasisIndex y).2.degree)⁻¹ := by
      have e0 : ∀ t : ℂ_[p], σ • t = MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ t :=
        fun _ => rfl
      rw [e0, e0, e0, map_mul, map_inv₀, map_pow]
    rw [untiltCocycleMatrix_apply, hcn, key]
    unfold firstJetAction
    have hcx : sharpRootEpsilonSubOneAtEveryPrime p hp2 n ^ (jetBasisIndex x).2.degree ≠ 0 := pow_ne_zero _ hc
    calc _ = (sharpRootEpsilonSubOneAtEveryPrime p hp2 n ^ (jetBasisIndex x).2.degree * (sharpRootEpsilonSubOneAtEveryPrime p hp2 n ^ (jetBasisIndex x).2.degree)⁻¹) *
          ((rankOneBaseCp p).ι (coeff (jetBasisIndex x).2 (U σ (jetBasisIndex x).1 (jetBasisIndex y).1 *
            ∏ k, galoisSubstSeries p a σ k ^ (jetBasisIndex y).2 k)) * (σ • v (jetBasisIndex y) *
            ((σ • sharpRootEpsilonSubOneAtEveryPrime p hp2 n) ^ (jetBasisIndex y).2.degree)⁻¹)) := by ring
      _ = _ := by rw [mul_inv_cancel₀ hcx, one_mul]
  · intro y hy
    obtain ⟨j, M⟩ := y
    have hM : M ∉ Set.range (jetMultiIndex (h := h)) := by
      rintro ⟨t, rfl⟩
      apply hy
      refine Finset.mem_image.2 ⟨finProdFinEquiv (j, t), Finset.mem_univ _, ?_⟩
      simp [jetBasisIndex]
    have hdeg : (jetBasisIndex x).2.degree < M.degree := by
      have := jetBasisIndex_deg x
      have := two_le_degree_of_not_mem_range_jetMultiIndex hM
      omega
    show untiltCocycleMatrix p (cpTiltDataAtEveryPrime p hp2) a U (epsilonSubOneAtEveryPrime p hp2) n σ (jetBasisIndex x) (j, M) *
        σ • v (j, M) * (sharpRootEpsilonSubOneAtEveryPrime p hp2 n ^ (jetBasisIndex x).2.degree)⁻¹ = 0
    rw [untiltCocycleMatrix_apply, coeff_mul_prod_pow_eq_zero_of_degree_lt _ _ (galoisSubstSeries_const a σ) hdeg]
    simp

end

end AbsoluteGrothendieck.SenOperatorDepthTwo.Core
