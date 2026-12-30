import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.Statements.Defs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.KummerExtension.NormAvoidance

noncomputable section

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt Filter Topology

namespace AbsoluteGrothendieck.GaussPointSenTheory.Inst

variable (p : ℕ) [hp : Fact (Nat.Prime p)]

theorem cyclotomicTwistAction_apply (σ : padicInertiaSubgroup p) (a : padicRationalSpace p (1 + 1 + 0)) (i : Fin (1 + 1 + 0)) :
    cyclotomicTwistAction₂ p σ a i = ((inertiaCyclotomicCharVal p σ : ℤ_[p]) : ℚ_[p]) * a i := rfl

theorem hodgeTateTwist_coordinate_apply (j : Fin (1 + 1)) (a : padicRationalSpace p (1 + 1 + 0)) :
    coordinateCharacterToPadicComplex p j a = algebraMap ℚ_[p] ℂ_[p] (a ⟨j.1, by omega⟩) := rfl

theorem isHodgeTateDatum_cyclotomicTwistAction : isHodgeTateDatum p 1 0 (cyclotomicTwistAction₂ p) (coordinateCharacterToPadicComplex p) (fun l => l.elim0) := by
  have halg := AbsoluteGrothendieck.MultivariableSenOperator.Inst.continuous_algebraMap_padic_padicComplex₂ (p := p)
  have hχq : Continuous fun σ : padicInertiaSubgroup p => ((inertiaCyclotomicCharVal p σ : ℤ_[p]) : ℚ_[p]) :=
    continuous_subtype_val.comp (inertiaCyclotomicChar_cont (p := p))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro σ a ha i
    rw [cyclotomicTwistAction_apply, norm_mul]
    exact mul_le_one₀ (PadicInt.norm_le_one _) (norm_nonneg _) (ha i)
  · intro a
    refine continuous_pi fun i => ?_
    simp only [cyclotomicTwistAction_apply]
    exact hχq.mul continuous_const
  · intro j
    exact halg.comp (continuous_apply _)
  · intro l
    exact l.elim0
  · intro a ha
    funext i
    have h := ha ⟨i.1, by omega⟩
    rw [hodgeTateTwist_coordinate_apply] at h
    exact (map_eq_zero_iff _ (algebraMap ℚ_[p] ℂ_[p]).injective).1 h
  · intro σ j a
    rw [hodgeTateTwist_coordinate_apply, hodgeTateTwist_coordinate_apply, cyclotomicTwistAction_apply, map_mul, AbsoluteGrothendieck.MultivariableSenOperator.Inst.padicInertia_smul_algebraMap]
    rfl
  · intro σ l
    exact l.elim0
  · intro lc lu h
    refine ⟨?_, funext fun l => l.elim0⟩
    have h1 := h (![1, 0] : Fin 2 → ℚ_[p])
    have h2 := h (![0, 1] : Fin 2 → ℚ_[p])
    simp [coordinateCharacterToPadicComplex, Fin.sum_univ_two] at h1 h2
    funext j
    fin_cases j
    · exact h1
    · exact h2

theorem tateTwist_rank_two_sup_norm_ne_omega_mul_pow (hp3 : 3 ≤ p) : SupAvoidsOmegaTimesPowersOfP p 1 0 (coordinateCharacterToPadicComplex p) := by
  intro a k h
  obtain ⟨j, hj⟩ := exists_eq_ciSup_of_finite (f := fun j : Fin (1 + 1) => ‖coordinateCharacterToPadicComplex p j a‖)
  rw [← hj, hodgeTateTwist_coordinate_apply] at h
  have hom : 0 < expConvergenceRadius p * (p : ℝ) ^ k := by
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
    unfold expConvergenceRadius
    positivity
  by_cases h0 : a ⟨j.1, by omega⟩ = 0
  · rw [h0, map_zero, norm_zero] at h
    linarith
  · obtain ⟨m, hm⟩ := AbsoluteGrothendieck.MultivariableSenOperator.Inst.norm_algebraMap_padic_eq_zpow (a ⟨j.1, by omega⟩) h0
    exact AbsoluteGrothendieck.MultivariableSenOperator.Inst.zpow_ne_expConvergenceRadius_mul_zpow hp3 m k (hm ▸ h)

end AbsoluteGrothendieck.GaussPointSenTheory.Inst
