import Mathlib
import Gln.AnabelianGeometry.Foundations.Algebra.FrobeniusModels.ConstructionRings

noncomputable section

namespace PadicSections
namespace G
namespace LiftedPolynomialMonicDegree

open Polynomial KummerReductionSourceData TruncatedWittModel StableImageTrace WittFunctionFieldModel

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] (om : TeichmullerMapData k p) (q : ℕ)

theorem teichmullerMap_one₄ : om.om 1 = 1 := by
  have h := om.mul 1 1
  rw [one_mul] at h
  by_contra hne
  have h0 : om.om 1 = 0 := by
    have : om.om 1 * (om.om 1 - 1) = 0 := by linear_combination -h
    rcases mul_eq_zero.1 this with h' | h'
    · exact h'
    · exact absurd (sub_eq_zero.1 h') hne
  have hall : ∀ x, om.om x = 0 := fun x => by rw [← mul_one x, om.mul, h0, mul_zero]
  have := om.sep 0 1 (by rw [hall, hall, sub_zero, norm_zero]; exact zero_lt_one)
  exact zero_ne_one this

theorem teichmullerLift_one₂ : tk om q 1 = 1 := by
  unfold tk
  split_ifs with h
  · apply Subtype.ext
    simp [teichmullerMap_one₄]
  · exfalso
    apply h
    rw [map_one, teichmullerMap_one₄]
    exact one_mem _

theorem teichmullerLift_zero₂ : tk om q 0 = 0 := by
  unfold tk
  split_ifs with h
  · apply Subtype.ext
    simp [om.zero]
  · rfl

variable (κ : ℕ)

theorem polynomialLift_zero : coefficientwiseWittLift om q κ 0 = 0 := by
  simp [coefficientwiseWittLift]

theorem polynomialLift_one : coefficientwiseWittLift om q κ 1 = 1 := by
  rw [coefficientwiseWittLift, ← C_1, sum_C_index (by simp [teichmullerLift_zero₂]), teichmullerLift_one₂, map_one, monomial_zero_left, C_1]

variable (Fs : Finset k) (Fb : Polynomial (Polynomial k))

theorem coeff_liftedPolynomial (j : ℕ) : (LevelPolynomialLift om q κ Fs Fb).coeff j =
    algebraMap (WittLevelRing om q κ)[X] (A0k om q κ Fs) (coefficientwiseWittLift om q κ (Fb.coeff j)) := by
  rw [LevelPolynomialLift, coeff_sum, Polynomial.sum_def]
  simp only [coeff_monomial]
  simp only [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [show Fb.coeff j = 0 by simpa using h, polynomialLift_zero, map_zero]

theorem natDegree_Fk_le : (LevelPolynomialLift om q κ Fs Fb).natDegree ≤ Fb.natDegree :=
  natDegree_le_iff_coeff_eq_zero.2 fun j hj => by
    rw [coeff_liftedPolynomial, coeff_eq_zero_of_natDegree_lt (by exact_mod_cast hj), polynomialLift_zero, map_zero]

theorem monic_Fk (hFb : Fb.Monic) : (LevelPolynomialLift om q κ Fs Fb).Monic := by
  apply monic_of_natDegree_le_of_coeff_eq_one Fb.natDegree (natDegree_Fk_le om q κ Fs Fb)
  rw [coeff_liftedPolynomial, coeff_natDegree, hFb.leadingCoeff, polynomialLift_one, map_one]

theorem natDegree_Fk_of_monic [Nontrivial (A0k om q κ Fs)] (hFb : Fb.Monic) :
    (LevelPolynomialLift om q κ Fs Fb).natDegree = Fb.natDegree :=
  natDegree_eq_of_le_of_coeff_ne_zero (natDegree_Fk_le om q κ Fs Fb) (by
    rw [coeff_liftedPolynomial, coeff_natDegree, hFb.leadingCoeff, polynomialLift_one, map_one]
    exact one_ne_zero)

end LiftedPolynomialMonicDegree
end G
end PadicSections
