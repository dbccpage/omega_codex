import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.MobiusCoordinate.PolynomialValuations

noncomputable section

namespace PadicSections
namespace G

open Polynomial

def IsConstantCoeffFraction (p : ℕ) [Fact p.Prime] (y : HE.Cl (RatFunc (ZMod p))) : Prop :=
  ∃ f g : (ClosureConstantField₂ p)[X], aeval (HE.ratFuncVariableInClosure (F := ZMod p)) g ≠ 0 ∧
    y * aeval (HE.ratFuncVariableInClosure (F := ZMod p)) g = aeval (HE.ratFuncVariableInClosure (F := ZMod p)) f

theorem aeval_X_zmod_polynomial_ratFunc (p : ℕ) [Fact p.Prime] (q : (ZMod p)[X]) :
    aeval (HE.ratFuncVariableInClosure (F := ZMod p)) (q.map (algebraMap (ZMod p) (ClosureConstantField₂ p))) =
      algebraMap (RatFunc (ZMod p)) (HE.Cl (RatFunc (ZMod p))) (algebraMap _ _ q) := by
  rw [aeval_map_algebraMap, HE.ratFuncVariableInClosure, aeval_algebraMap_apply, RatFunc.aeval_X_left_eq_algebraMap]

theorem exists_polynomial_quotient_of_mem_kz (p : ℕ) [Fact p.Prime] (y : HE.Cl (RatFunc (ZMod p)))
    (hy : y ∈ HE.kz (F := ZMod p) p) : IsConstantCoeffFraction p y := by
  induction hy using IntermediateField.adjoin_induction with
  | mem x hx =>
    refine ⟨C ⟨x, (mem_closureConstantField_iff_mem_kSet p x).2 hx⟩, 1, by simp, by simp⟩
  | algebraMap r =>
    refine ⟨r.num.map (algebraMap (ZMod p) (ClosureConstantField₂ p)),
      r.denom.map (algebraMap (ZMod p) (ClosureConstantField₂ p)), ?_, ?_⟩
    · rw [aeval_X_zmod_polynomial_ratFunc]
      intro h
      have h' := (_root_.map_eq_zero _).1 h
      rw [map_eq_zero_iff _ (RatFunc.algebraMap_injective (ZMod p))] at h'
      exact RatFunc.denom_ne_zero r h'
    · rw [aeval_X_zmod_polynomial_ratFunc, aeval_X_zmod_polynomial_ratFunc, ← map_mul]
      congr 1
      have hd : algebraMap (ZMod p)[X] (RatFunc (ZMod p)) r.denom ≠ 0 := by
        rw [ne_eq, map_eq_zero_iff _ (RatFunc.algebraMap_injective (ZMod p))]
        exact RatFunc.denom_ne_zero r
      exact ((div_eq_iff hd).1 (RatFunc.num_div_denom r)).symm
  | add x y _ _ hx hy =>
    obtain ⟨f1, g1, hg1, h1⟩ := hx
    obtain ⟨f2, g2, hg2, h2⟩ := hy
    refine ⟨f1 * g2 + f2 * g1, g1 * g2, by simp [hg1, hg2], ?_⟩
    simp only [map_mul, map_add]
    rw [← h1, ← h2]; ring
  | mul x y _ _ hx hy =>
    obtain ⟨f1, g1, hg1, h1⟩ := hx
    obtain ⟨f2, g2, hg2, h2⟩ := hy
    refine ⟨f1 * f2, g1 * g2, by simp [hg1, hg2], ?_⟩
    simp only [map_mul]
    rw [← h1, ← h2]; ring
  | inv x _ hx =>
    obtain ⟨f1, g1, hg1, h1⟩ := hx
    by_cases hx0 : x = 0
    · exact ⟨0, 1, by simp, by simp [hx0]⟩
    · refine ⟨g1, f1, ?_, ?_⟩
      · rw [← h1]; exact mul_ne_zero hx0 hg1
      · rw [← h1]; field_simp

end G
end PadicSections
