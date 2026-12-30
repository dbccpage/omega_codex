import Mathlib
import Gln.AnabelianGeometry.Foundations.Algebra.FrobeniusModels.ConstructionRings

noncomputable section

namespace PadicSections
namespace G
namespace FiltrationCoeffLift

open Polynomial KummerReductionSourceData TruncatedWittModel StableImageTrace WittFunctionFieldModel

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] (om : TeichmullerMapData k p) (q κ : ℕ)
  (Fs : Finset k) (Fb : Polynomial (Polynomial k))

theorem tk_apply_zero : tk om q (0 : k) = 0 := by
  have h1 : om.om (algebraMap k (AlgebraicClosure k) 0) = 0 := by rw [map_zero]; exact om.zero
  have h : om.om (algebraMap k (AlgebraicClosure k) 0) ∈ TeichmullerWittSubring k om q := by
    rw [h1]; exact Subring.zero_mem _
  unfold tk
  rw [dif_pos h]
  exact Subtype.ext h1

theorem tk_apply_one : tk om q (1 : k) = 1 := by
  have h0 : om.om 1 ≠ 0 := by
    intro h
    obtain ⟨n, hn, hr⟩ := om.root 1 one_ne_zero
    have hp : 1 ≤ p ^ n - 1 := by
      have h2 := (Fact.out : p.Prime).two_le
      have : 2 ≤ p ^ n := le_trans h2 (Nat.le_self_pow (by omega) p)
      omega
    rw [h, zero_pow (by omega)] at hr
    exact zero_ne_one hr
  have hom : om.om 1 = 1 := by
    have h1 : om.om 1 = om.om 1 * om.om 1 := by rw [← om.mul, one_mul]
    exact mul_left_cancel₀ h0 (h1.symm.trans (mul_one _).symm)
  have h1 : om.om (algebraMap k (AlgebraicClosure k) 1) = 1 := by rw [map_one]; exact hom
  have h : om.om (algebraMap k (AlgebraicClosure k) 1) ∈ TeichmullerWittSubring k om q := by
    rw [h1]; exact Subring.one_mem _
  unfold tk
  rw [dif_pos h]
  exact Subtype.ext h1

theorem liftP_zero' : coefficientwiseWittLift om q κ (0 : k[X]) = 0 := by
  unfold coefficientwiseWittLift; exact Polynomial.sum_zero_index _

theorem liftP_one' : coefficientwiseWittLift om q κ (1 : k[X]) = 1 := by
  unfold coefficientwiseWittLift
  rw [← C_1, Polynomial.sum_C_index (by rw [tk_apply_zero, map_zero, monomial_zero_right]), tk_apply_one,
    map_one, monomial_zero_left, C_1]

theorem coeff_Fk_eq_algebraMap_liftP (n : ℕ) :
    (LevelPolynomialLift om q κ Fs Fb).coeff n = algebraMap _ (A0k om q κ Fs) (coefficientwiseWittLift om q κ (Fb.coeff n)) := by
  unfold LevelPolynomialLift
  rw [Polynomial.sum_def, finsetSum_coeff]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.1 h, liftP_zero', map_zero]

end FiltrationCoeffLift
end G
end PadicSections
