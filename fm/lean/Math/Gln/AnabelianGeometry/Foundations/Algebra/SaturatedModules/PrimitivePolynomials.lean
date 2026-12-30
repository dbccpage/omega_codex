import Gln.AnabelianGeometry.Foundations.Algebra.SaturatedModules.Basic
import Gln.AnabelianGeometry.Foundations.Algebra.ThetaFixedVectors.Basic

noncomputable section

namespace PadicSections
namespace G
namespace Hzk
namespace FrobeniusLevelData

open Polynomial

variable (X : FrobeniusLevelData)

theorem mem_pA_iff_red_eq_zero (hX : X.IsFrobeniusLevelData) (a : X.A) : a ∈ X.pA ↔ X.red a = 0 := by
  rw [← ker_reduction_of_isFrobeniusLevelData X hX, RingHom.mem_ker]

theorem isPrime_ideal_of_isFrobeniusLevelData (hX : X.IsFrobeniusLevelData) : X.pA.IsPrime := by
  rw [← ker_reduction_of_isFrobeniusLevelData X hX]
  exact RingHom.ker_isPrime X.red

theorem mem_pIdeal_iff_exists_mul (a : X.A) : a ∈ X.pA ↔ ∃ c, a = algebraMap X.Wk X.A X.pk * c := by
  unfold pA
  rw [Ideal.mem_span_singleton']
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨c, by rw [← hc, mul_comm]⟩
  · rintro ⟨c, hc⟩
    exact ⟨c, by rw [hc, mul_comm]⟩

theorem eq_zero_of_mul_eq_zero_of_not_mem_pA (hX : X.IsFrobeniusLevelData) (s : X.A) (hs : s ∉ X.pA) (a : X.A) (h : s * a = 0) :
    a = 0 := by
  have hP := isPrime_ideal_of_isFrobeniusLevelData X hX
  have key : ∀ j, j ≤ X.κ → ∃ c : X.A, a = X.pk ^ j • c := by
    intro j
    induction j with
    | zero => intro _; exact ⟨a, by simp⟩
    | succ j ih =>
      intro hj
      obtain ⟨c, rfl⟩ := ih (by omega)
      have h1 : X.pk ^ j • (s * c) = 0 := by rw [← mul_smul_comm]; exact h
      obtain ⟨d, hd⟩ := exists_eq_smul_of_pow_smul_eq_zero X hX j _ h1
      have hsc : s * c ∈ X.pA := by
        rw [hd, Algebra.smul_def]
        obtain ⟨m, hm⟩ : ∃ m, X.κ - j = m + 1 := ⟨X.κ - j - 1, by omega⟩
        rw [hm, pow_succ, map_mul]
        exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl))
      have hc : c ∈ X.pA := (hP.mem_or_mem hsc).resolve_left hs
      obtain ⟨c', hc'⟩ := (mem_pIdeal_iff_exists_mul X c).mp hc
      exact ⟨c', by rw [hc']; simp only [Algebra.smul_def, pow_succ, map_mul]; ring⟩
  obtain ⟨c, hc⟩ := key X.κ le_rfl
  rw [hc, pow_level_eq_zero_of_isFrobeniusLevelData X hX, zero_smul]

theorem Dy_map_mul (D E : Polynomial X.Wk) : X.EvalAtCoordinate (D * E) = X.EvalAtCoordinate D * X.EvalAtCoordinate E := by
  simp [EvalAtCoordinate, Polynomial.map_mul, eval_mul]

theorem Dy_map_one : X.EvalAtCoordinate 1 = 1 := by simp [EvalAtCoordinate]

theorem Dy_X_eq_y : X.EvalAtCoordinate Polynomial.X = X.Dt.y := by simp [EvalAtCoordinate]

theorem Dy_C_eq_algebraMap (c : X.Wk) : X.EvalAtCoordinate (Polynomial.C c) = algebraMap X.Wk X.A c := by
  simp [EvalAtCoordinate]

theorem Dy_map_add (D E : Polynomial X.Wk) : X.EvalAtCoordinate (D + E) = X.EvalAtCoordinate D + X.EvalAtCoordinate E := by
  simp [EvalAtCoordinate]

theorem Dy_map_pow (D : Polynomial X.Wk) (N : ℕ) : X.EvalAtCoordinate (D ^ N) = X.EvalAtCoordinate D ^ N := by
  simp [EvalAtCoordinate]

theorem red_Dy_eq_aeval_map_residue (hX : X.IsFrobeniusLevelData) (D : Polynomial X.Wk) :
    X.red (X.EvalAtCoordinate D) = aeval (X.red X.Dt.y) (D.map (IsLocalRing.residue X.Wk)) := by
  have hc : X.red.comp (algebraMap X.Wk X.A) =
      (algebraMap X.k X.K).comp (IsLocalRing.residue X.Wk) := RingHom.ext (reduction_algebraMap_eq_residue X hX)
  unfold EvalAtCoordinate
  rw [eval_map, Polynomial.hom_eval₂, hc, aeval_def, eval₂_map]

theorem transcendental_red_coordinate (hX : X.IsFrobeniusLevelData) : Transcendental X.k (X.red X.Dt.y) := by
  intro halg
  obtain ⟨_, ⟨x, hx, _⟩, _⟩ := isFunField_of_ax X hX
  have hfd := finiteDimensional_of_isFrobeniusLevelData X hX
  apply hx
  have : Algebra.IsAlgebraic X.k X.K0 := IntermediateField.isAlgebraic_adjoin_simple halg.isIntegral
  have : Algebra.IsAlgebraic X.K0 X.K := Algebra.IsAlgebraic.of_finite _ _
  have : Algebra.IsAlgebraic X.k X.K := Algebra.IsAlgebraic.trans X.k X.K0 X.K
  exact Algebra.IsAlgebraic.isAlgebraic x

theorem red_evalAtCoordinate_ne_zero_of_primitive (hX : X.IsFrobeniusLevelData) (D : Polynomial X.Wk) (hD : X.NzP D) :
    X.red (X.EvalAtCoordinate D) ≠ 0 := by
  rw [red_Dy_eq_aeval_map_residue X hX]
  intro h
  apply transcendental_red_coordinate X hX
  exact ⟨_, (ExpandPowerDivisibility.exists_isUnit_coeff_iff_map_residue_ne_zero D).mp hD, h⟩

theorem eval_not_mem_pA_of_ne_zero_mod_p (hX : X.IsFrobeniusLevelData) (D : Polynomial X.Wk) (hD : X.NzP D) :
    X.EvalAtCoordinate D ∉ X.pA := by
  rw [mem_pA_iff_red_eq_zero X hX]
  exact red_evalAtCoordinate_ne_zero_of_primitive X hX D hD

def NonzeroModPPolynomials : Submonoid X.A where
  carrier := {s | ∃ D : Polynomial X.Wk, X.NzP D ∧ s = X.EvalAtCoordinate D}
  one_mem' := ⟨1, ⟨0, by simp⟩, (Dy_map_one X).symm⟩
  mul_mem' := by
    rintro _ _ ⟨D, hD, rfl⟩ ⟨E, hE, rfl⟩
    exact ⟨D * E, ExpandPowerDivisibility.exists_isUnit_coeff_mul D E hD hE, (Dy_map_mul X D E).symm⟩

theorem Dy_expand_eq_si_iterate (hX : X.IsFrobeniusLevelData) (n : ℕ) (F : Polynomial X.Wk) :
    X.EvalAtCoordinate (expand X.Wk (X.q ^ n) F) = X.Dt.si^[n] (X.EvalAtCoordinate F) := by
  rw [← RingHom.coe_pow]
  have h1 : (X.Dt.si ^ n).comp (algebraMap X.Wk X.A) = algebraMap X.Wk X.A := by
    ext c
    simp only [RingHom.comp_apply, RingHom.coe_pow]
    exact si_iterate_algebraMap_Wk X (frobenius_algebraMap_of_isFrobeniusLevelData X hX) n c
  have h2 : (X.Dt.si ^ n) X.Dt.y = X.Dt.y ^ (X.q ^ n) := by
    rw [RingHom.coe_pow]
    exact si_iterate_y_eq_pow X (frobeniusLift_y X hX) n
  unfold EvalAtCoordinate
  rw [Polynomial.map_expand, expand_eval, eval_map, eval_map, Polynomial.hom_eval₂, h1, h2]

end FrobeniusLevelData
end Hzk
end G
end PadicSections
