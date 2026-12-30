import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.LengthOneEigenvalues
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.DerivativeExists

namespace AbsoluteGrothendieck.SenOperatorDepthTwo.Top
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.SenOperatorDepthTwo
  AbsoluteGrothendieck.SenOperatorDepthTwo.Core Filter Topology

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem senDeriv_cyclotomicPowRankOneRep_eq_mul_atEveryPrime (hp2 : 2 ≤ p) (Hr : Subgroup (padicInertiaSubgroup p)) (hHr : IsOpen (Hr : Set (padicInertiaSubgroup p)))
    (k : ℤ) (hk : k = 0 ∨ k = 1) (s t : ℂ_[p])
    (hD : hasSenDerivAt p Hr (repMatrixComplexPadic p (cyclotomicPowRankOneRep p k)) (fun _ => s) (fun _ => t)) :
    t = (k : ℂ_[p]) * s := by
  obtain ⟨Θk, hΘ⟩ := continuousRep_has_derivative_atEveryPrime p Unit Hr (cyclotomicPowRankOneRep p k) hp2 hHr (isContinuousPadicRep_cyclotomicPowRankOneRep p Hr k hk)
  have hvn0 : vectorSupNorm p (fun _ : Unit => (0 : ℂ_[p])) = 0 := by
    simp [vectorSupNorm]
  have h1 : hasSenDerivAt p Hr (repMatrixComplexPadic p (cyclotomicPowRankOneRep p k)) (fun _ => (1 : ℂ_[p]))
      (fun _ => (k : ℂ_[p])) := by
    refine ⟨tendsto_cofinite_zero_of_finite p _, Hr, hHr, le_rfl, fun σ _ hχ => ?_, ?_⟩
    · rw [semilinearMatrixAction_cyclotomicPowRankOneRep, inertia_smul_one_complexPadic]
      simp [cyclotomicCharPow, hχ]
    · refine tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun σ hσ => ?_)
      dsimp only
      rw [semilinearMatrixAction_cyclotomicPowRankOneRep, inertia_smul_one_complexPadic]
      dsimp only
      have hz : (cyclotomicCharCp p σ - 1)⁻¹ * (cyclotomicCharPow p σ k * 1 - 1) - (k : ℂ_[p]) = 0 := by
        rcases hk with rfl | rfl
        · simp [cyclotomicCharPow]
        · have hc := sub_ne_zero.2 (chiC_ne p σ hσ.2)
          rw [mul_one, show cyclotomicCharPow p σ 1 = cyclotomicCharCp p σ by
            unfold cyclotomicCharPow; rw [zpow_one]; rfl, Int.cast_one, inv_mul_cancel₀ hc, sub_self]
      simp only [hz]
      exact hvn0.symm
  have a1 := congrFun (hΘ.1 _ _ (tendsto_cofinite_zero_of_finite p _) h1) ()
  have a2 := congrFun (hΘ.1 _ _ (tendsto_cofinite_zero_of_finite p _) hD) ()
  simp only [infiniteMatrixMulVec, tsum_fintype, Fintype.sum_unique, mul_one] at a1 a2
  rw [a2, ← a1]

theorem senDeriv_cyclotomic_eigen_sum_key_atEveryPrime (hp2 : 2 ≤ p) {I : Type} [Fintype I] (H0 HW : Subgroup (padicInertiaSubgroup p))
    (hWo : IsOpen (HW : Set (padicInertiaSubgroup p))) (U : padicInertiaSubgroup p → I → I → ℂ_[p]) (c : I → ℂ_[p]) (k : ℤ)
    (hk : k = 0 ∨ k = 1)
    (hc : ∀ σ ∈ H0, σ ∈ HW → ∀ w', ∑ w, c w * U σ w w' = cyclotomicCharPow p σ k * σ • c w')
    (v d : I → ℂ_[p]) (hD : hasSenDerivAt p H0 U v d) :
    ∑ w, c w * d w = (k : ℂ_[p]) * ∑ w, c w * v w := by
  obtain ⟨-, Hv, hHvo, hHvH, hfix, hlim⟩ := hD
  refine senDeriv_cyclotomicPowRankOneRep_eq_mul_atEveryPrime p hp2 HW hWo k hk _ _ ⟨tendsto_cofinite_zero_of_finite p _, Hv ⊓ HW, ?_, inf_le_right, ?_, ?_⟩
  · rw [Subgroup.coe_inf]
    exact hHvo.inter hWo
  · intro σ hσ hχ
    rw [semilinearMatrixAction_cyclotomicPowRankOneRep, ← sum_mul_semilinearMatrixAction_of_eigen p U σ c _ (hc σ (hHvH hσ.1) hσ.2), hfix σ hσ.1 hχ]
  · have hmono : 𝓝[{σ | σ ∈ Hv ⊓ HW ∧ inertiaCyclotomicChar p σ ≠ 1}] (1 : padicInertiaSubgroup p) ≤
        𝓝[{σ | σ ∈ Hv ∧ inertiaCyclotomicChar p σ ≠ 1}] 1 :=
      nhdsWithin_mono _ fun σ hσ => ⟨hσ.1.1, hσ.2⟩
    have ht := (hlim.mono_left hmono).const_mul (∑ w, ‖c w‖)
    rw [mul_zero] at ht
    refine squeeze_zero' (Eventually.of_forall fun _ => vectorSupNorm_nonneg p _)
      (eventually_nhdsWithin_of_forall fun σ hσ => ?_) ht
    dsimp only
    rw [semilinearMatrixAction_cyclotomicPowRankOneRep, vnorm_unit,
      ← sum_mul_semilinearMatrixAction_of_eigen p U σ c _ (hc σ (hHvH hσ.1.1) hσ.1.2), ← sum_mul_difference_quotient_sub]
    exact norm_sum_mul_le_vectorSupNorm p c _

end

end AbsoluteGrothendieck.SenOperatorDepthTwo.Top
