import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.FreeProPGroups.FoxMatrices
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorFreeGroup.SenMatrix.UniversalCrossedHom

namespace AbsoluteGrothendieck.SenOperatorFreeProP.SenMatrix

open AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.ActionMatrices AbsoluteGrothendieck.SecondMomentDistributions MvPowerSeries Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem exists_isSemilinearModuleData_fox_matrices (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F]
    [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
    (ρ : H0 →* MulAut F) (hH0 : IsOpen (H0 : Set (padicInertiaSubgroup p))) (hF : ProP p F)
    (hAct : isJointlyContinuousAction p H0 F ρ)
    (V : Subgroup F) (H : Subgroup (padicInertiaSubgroup p)) (d : ℕ) (g : Fin d → V)
    (hV : IsOpen (V : Set F)) (hH : IsOpen (H : Set (padicInertiaSubgroup p))) (hHH0 : H ≤ H0)
    (hK : actionPreservesSubgroup p ρ H V) (hg : IsFreeProPBasis p V d g) :
    ∃ (a : padicInertiaSubgroup p → Matrix (Fin d) (Fin d) ℤ_[p])
      (U : padicInertiaSubgroup p → Matrix (Fin d) (Fin d) (AbsoluteGrothendieck.MultivariableSenOperator.Stmt.padicIntMvPowerSeries p d)),
      AbsoluteGrothendieck.FreeProPHodgeTateWeights.B.isSemilinearModuleData p H a U ∧
      (∀ σ : H0, ∀ hσ : (σ : padicInertiaSubgroup p) ∈ H, ∀ f : V → ℤ_[p], IsContinuousPadicAddHom p f → ∀ i,
        f ⟨ρ σ (g i : F), (hK σ hσ (g i : F)).2 (g i).2⟩ = ∑ j, a σ i j * f (g j)) ∧
      ∀ σ : H0, ∀ hσ : (σ : padicInertiaSubgroup p) ∈ H, ∀ ψ : V →* ℂ_[p]ˣ, IsPPowerOrderChar p V ψ →
        ∀ φ ∈ crossedHomSubmodule p V ψ, ∀ j,
          φ ⟨ρ σ (g j : F), (hK σ hσ (g j : F)).2 (g j).2⟩ =
            ∑ i, φ (g i) * AbsoluteGrothendieck.FreeProPHodgeTateWeights.B.evalPadicIntSeries p (fun k => (ψ (g k) : ℂ_[p]) - 1) (U σ i j) := by
  refine ⟨abelianizationMatrix hg hK, foxMatrix hg hK, ⟨hH, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro σ hσ τ hτ
    exact abelianizationMatrix_mul hg hK hAct hHH0 hσ hτ
  · intro k
    filter_upwards [eventually_fixes_truncatedFoxDerivative hg hK hAct hH0 hV k] with σ hσn hσH i j
    have h0 := hHH0 hσH
    rw [← toZModPow_eq_iff_pow_dvd_sub₂, abelianizationMatrix_apply' hg hK σ h0 hσH, padicAbelianization_spec,
      (hσn h0 hσH i).1, abelianizationModPow_gen, Matrix.one_apply]
    rcases eq_or_ne i j with rfl | h
    · simp
    · simp [Pi.single_apply, h, Ne.symm h]
  · intro σ hσ τ hτ
    exact foxMatrix_mul hg hK hAct hHH0 hσ hτ
  · intro k
    filter_upwards [eventually_fixes_truncatedFoxDerivative hg hK hAct hH0 hV k] with σ hσn hσH i j
    have h0 := hHH0 hσH
    rw [foxMatrix_apply' hg hK σ h0 hσH, ← Ideal.Quotient.eq, padicFoxDerivative_spec,
      (hσn h0 hσH j).2, truncatedFoxDerivative_gen, Matrix.one_apply]
    rcases eq_or_ne i j with rfl | h
    · simp
    · simp [Pi.single_apply, h, Ne.symm h]
  · intro σ hσ f hf i
    change f (restrictedAutomorphism hK σ hσ (g i)) = _
    rw [hom_eq_sum_mul_padicAbelianization hg f hf.2 (fun k => (isLocallyConstant_toZModPow₃ k).comp_continuous hf.1)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [abelianizationMatrix_apply hg hK σ hσ, mul_comm]
  · intro σ hσ ψ hψ φ hφ j
    change φ (restrictedAutomorphism hK σ hσ (g j)) = _
    rw [eval_crossed p hF hV hg (padicFoxDerivative hg) (binomialAbelianization hg) (padicFoxDerivative_crossed hg)
      (padicFoxDerivative_gen hg) (binomialAbelianization_gen hg) (padicFoxDerivative_lc hg) (binomialAbelianization_lc hg) ψ hψ φ hφ]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [foxMatrix_apply hg hK σ hσ]

end

end AbsoluteGrothendieck.SenOperatorFreeProP.SenMatrix
