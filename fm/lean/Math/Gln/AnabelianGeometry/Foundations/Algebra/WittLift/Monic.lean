import Mathlib
import Gln.AnabelianGeometry.Foundations.Algebra.WittLift.Statements
import Gln.AnabelianGeometry.Foundations.Algebra.WittLift.TeichmuellerUnit

noncomputable section

namespace PadicSections
namespace G
namespace TeichmullerLiftMonic

open Polynomial KummerReductionSourceData TruncatedWittModel StableImageTrace WittFunctionFieldModel TeichmullerLiftProperties

theorem sum_mono_coeff {S T : Type} [Semiring S] [Semiring T] (P : S[X]) (φ : S → T)
    (h0 : φ 0 = 0) (m : ℕ) : (P.sum fun n c => monomial n (φ c)).coeff m = φ (P.coeff m) := by
  rw [Polynomial.sum_def, finsetSum_coeff]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq' P.support m (fun n => φ (P.coeff n))]
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, h0]

theorem teichmullerLift_monic : MonicLiftIsMonic := by
  intro p _ k _ om q Fs Fb κ hM
  have hl0 : coefficientwiseWittLift om q κ 0 = 0 := by simp [coefficientwiseWittLift]
  have htk1 : tk om q 1 = 1 := by
    apply Subtype.ext
    have hmem : om.om (algebraMap k (AlgebraicClosure k) 1) ∈ TeichmullerWittSubring k om q := by
      rw [map_one, TeichmullerLiftPowers.teichmullerMap_one₃]; exact Subring.one_mem _
    unfold tk
    rw [dif_pos hmem]
    show om.om (algebraMap k (AlgebraicClosure k) 1) = 1
    rw [map_one, TeichmullerLiftPowers.teichmullerMap_one₃]
  have htk0 : tk om q 0 = 0 := by
    unfold tk
    split_ifs
    · apply Subtype.ext
      show om.om (algebraMap k (AlgebraicClosure k) 0) = 0
      rw [map_zero, om.zero]
    · rfl
  have hl1 : coefficientwiseWittLift om q κ 1 = 1 := by
    unfold coefficientwiseWittLift
    rw [← C_1, sum_C_index (by simp [htk0]), htk1, map_one, monomial_zero_left, C_1]
  have hc : ∀ m, (LevelPolynomialLift om q κ Fs Fb).coeff m =
      algebraMap (WittLevelRing om q κ)[X] (A0k om q κ Fs) (coefficientwiseWittLift om q κ (Fb.coeff m)) := fun m =>
    sum_mono_coeff Fb (fun c => algebraMap (WittLevelRing om q κ)[X] (A0k om q κ Fs) (coefficientwiseWittLift om q κ c))
      (by simp [hl0]) m
  apply monic_of_natDegree_le_of_coeff_eq_one Fb.natDegree
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro N hN
    rw [hc, coeff_eq_zero_of_natDegree_lt hN, hl0, map_zero]
  · rw [hc, ← leadingCoeff, hM.leadingCoeff, hl1, map_one]

end TeichmullerLiftMonic
end G
end PadicSections
