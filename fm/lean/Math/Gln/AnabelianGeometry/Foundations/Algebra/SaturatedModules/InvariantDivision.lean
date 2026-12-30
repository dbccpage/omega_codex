import Gln.AnabelianGeometry.Foundations.Algebra.SaturatedModules.LocalizationActions
import Gln.AnabelianGeometry.Foundations.Algebra.SaturatedModules.AscendingChain

noncomputable section

namespace PadicSections
namespace G
namespace Hzk
namespace FrobeniusLevelData

open Polynomial

variable (X : FrobeniusLevelData)

theorem Dy_eq_aeval_y (P : Polynomial X.Wk) : X.EvalAtCoordinate P = aeval X.Dt.y P := by
  rw [EvalAtCoordinate, aeval_def, eval_map]

theorem act_Dy_eq_Dy (hX : X.IsFrobeniusLevelData) (de : X.LevelGaloisGroup) (P : Polynomial X.Wk) :
    X.act de (X.EvalAtCoordinate P) = X.EvalAtCoordinate P := by
  rw [Dy_eq_aeval_y, ← aeval_algHom_apply, (act_fixes_coordinate_and_commutes X hX de).1]

theorem mem_baseField_of_levelGaloisGroup_fixed (hX : X.IsFrobeniusLevelData) (z : X.K) (hz : ∀ de : X.LevelGaloisGroup, de z = z) : z ∈ X.K0 := by
  have hfd := finiteDimensional_of_isFrobeniusLevelData X hX
  have hgal := isGalois_of_isFrobeniusLevelData X hX
  have h1 := (IsGalois.mem_bot_iff_fixed z).mpr hz
  rw [IntermediateField.mem_bot] at h1
  obtain ⟨r, rfl⟩ := h1
  exact r.2

theorem exists_mul_eq_polynomial_of_invariant (hX : X.IsFrobeniusLevelData) (α : X.A) (hα : ∀ de : X.LevelGaloisGroup, X.act de α = α) :
    ∃ Q P : Polynomial X.Wk, X.NzP Q ∧ X.EvalAtCoordinate Q * α = X.EvalAtCoordinate P := by
  have key : ∀ j, j ≤ X.κ → ∃ (Q P : Polynomial X.Wk) (w : X.A), X.NzP Q ∧
      X.EvalAtCoordinate Q * α = X.EvalAtCoordinate P + X.pk ^ j • w ∧ ∀ de : X.LevelGaloisGroup, X.act de (X.pk ^ j • w) = X.pk ^ j • w := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨1, 0, α, ⟨0, by simp⟩, by simp [Dy_map_one, EvalAtCoordinate], fun de => by simp [hα]⟩
    | succ j ih =>
      intro hj
      obtain ⟨Q, P, w, hQ, hQP, hw⟩ := ih (by omega)
      have hw2 : ∀ de : X.LevelGaloisGroup, X.red (X.act de w) = X.red w := by
        intro de
        have h1 : X.pk ^ j • (X.act de w - w) = 0 := by
          rw [smul_sub, ← map_smul, hw de, sub_self]
        obtain ⟨c, hc⟩ := exists_eq_smul_of_pow_smul_eq_zero X hX j _ h1
        have h2 : X.act de w - w ∈ X.pA := by
          rw [hc, Algebra.smul_def]
          obtain ⟨m, hm⟩ : ∃ m, X.κ - j = m + 1 := ⟨X.κ - j - 1, by omega⟩
          rw [hm, pow_succ, map_mul]
          exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl))
        rw [mem_pA_iff_red_eq_zero X hX, map_sub, sub_eq_zero] at h2
        exact h2
      have hK0 : X.red w ∈ X.K0 := by
        apply mem_baseField_of_levelGaloisGroup_fixed X hX
        intro de
        rw [← (act_fixes_coordinate_and_commutes X hX de).2.2, hw2]
      obtain ⟨P', Q', hQ', hr⟩ := exists_eq_reduction_eval_div_of_mem_base_field X hX _ hK0
      have hne := red_evalAtCoordinate_ne_zero_of_primitive X hX Q' hQ'
      have h3 : X.red (X.EvalAtCoordinate Q' * w - X.EvalAtCoordinate P') = 0 := by
        rw [map_sub, map_mul, hr]
        field_simp
        ring
      obtain ⟨w', hw'⟩ := (mem_pIdeal_iff_exists_mul X _).mp ((mem_pA_iff_red_eq_zero X hX _).mpr h3)
      have e1 : X.EvalAtCoordinate (Q * Q') * α = X.EvalAtCoordinate (Q' * P + Polynomial.C (X.pk ^ j) * P') +
          X.pk ^ (j + 1) • w' := by
        rw [Dy_map_mul, Dy_map_add, Dy_map_mul, Dy_map_mul,
          Dy_C_eq_algebraMap, mul_comm (X.EvalAtCoordinate Q), mul_assoc, hQP]
        simp only [Algebra.smul_def, pow_succ, map_mul, map_pow]
        have : X.EvalAtCoordinate Q' * w = X.EvalAtCoordinate P' + algebraMap X.Wk X.A X.pk * w' := by
          rw [← hw']; ring
        linear_combination (algebraMap X.Wk X.A X.pk) ^ j * this
      refine ⟨Q * Q', Q' * P + Polynomial.C (X.pk ^ j) * P', w',
        ExpandPowerDivisibility.exists_isUnit_coeff_mul Q Q' hQ hQ', e1, fun de => ?_⟩
      have e2 : X.pk ^ (j + 1) • w' = X.EvalAtCoordinate (Q * Q') * α -
          X.EvalAtCoordinate (Q' * P + Polynomial.C (X.pk ^ j) * P') := by
        rw [e1]; ring
      rw [e2, map_sub, map_mul, hα, act_Dy_eq_Dy X hX, act_Dy_eq_Dy X hX]
  obtain ⟨Q, P, w, hQ, hQP, _⟩ := key X.κ le_rfl
  refine ⟨Q, P, hQ, ?_⟩
  rw [hQP, pow_level_eq_zero_of_isFrobeniusLevelData X hX, zero_smul, add_zero]

theorem primitive_of_red_evalAtCoordinate_ne_zero (hX : X.IsFrobeniusLevelData) (P : Polynomial X.Wk) (h : X.red (X.EvalAtCoordinate P) ≠ 0) :
    X.NzP P := by
  by_contra hP
  apply h
  rw [red_Dy_eq_aeval_map_residue X hX]
  have : P.map (IsLocalRing.residue X.Wk) = 0 := by
    by_contra h2
    exact hP ((ExpandPowerDivisibility.exists_isUnit_coeff_iff_map_residue_ne_zero P).mpr h2)
  rw [this, map_zero]

theorem exists_primitive_mul_invariant_eq_evalAtCoordinate (hX : X.IsFrobeniusLevelData) (τ : X.A) (hτ : ∀ de : X.LevelGaloisGroup, X.act de τ = τ)
    (hτS : τ ∉ X.pA) : ∃ Q P : Polynomial X.Wk, X.NzP Q ∧ X.NzP P ∧ X.EvalAtCoordinate Q * τ = X.EvalAtCoordinate P := by
  obtain ⟨Q, P, hQ, hQP⟩ := exists_mul_eq_polynomial_of_invariant X hX τ hτ
  refine ⟨Q, P, hQ, primitive_of_red_evalAtCoordinate_ne_zero X hX P ?_, hQP⟩
  rw [← hQP, map_mul]
  exact mul_ne_zero (red_evalAtCoordinate_ne_zero_of_primitive X hX Q hQ)
    (fun h => hτS ((mem_pA_iff_red_eq_zero X hX τ).mpr h))

theorem invariant_mul_mem_polynomialSaturation (hX : X.IsFrobeniusLevelData) {n : ℕ} (M : Submodule X.Wk (Fin n → X.A))
    (hM : X.IsMulStable M) (α : X.A) (hα : ∀ de : X.LevelGaloisGroup, X.act de α = α) (x : Fin n → X.A)
    (hx : x ∈ X.PolynomialSaturation M hM) : (fun c => α * x c) ∈ X.PolynomialSaturation M hM := by
  obtain ⟨Q, P, hQ, hQP⟩ := exists_mul_eq_polynomial_of_invariant X hX α hα
  apply polynomialSaturation_sat X M hM _ Q hQ
  have := Dy_mul_mem_polynomialSaturation X M hM P x hx
  convert this using 2 with c
  rw [← mul_assoc, hQP]

theorem mem_polynomialSaturation_of_invariant_mul_mem (hX : X.IsFrobeniusLevelData) {n : ℕ} (M : Submodule X.Wk (Fin n → X.A))
    (hM : X.IsMulStable M) (τ : X.A) (hτ : ∀ de : X.LevelGaloisGroup, X.act de τ = τ) (hτS : τ ∉ X.pA)
    (x : Fin n → X.A) (hx : (fun c => τ * x c) ∈ X.PolynomialSaturation M hM) :
    x ∈ X.PolynomialSaturation M hM := by
  obtain ⟨Q, P, hQ, hP, hQP⟩ := exists_primitive_mul_invariant_eq_evalAtCoordinate X hX τ hτ hτS
  apply polynomialSaturation_sat X M hM _ P hP
  have := Dy_mul_mem_polynomialSaturation X M hM Q _ hx
  convert this using 2 with c
  rw [← mul_assoc, hQP]

end FrobeniusLevelData
end Hzk
end G
end PadicSections
