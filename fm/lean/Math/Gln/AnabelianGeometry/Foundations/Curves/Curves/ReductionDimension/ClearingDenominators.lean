import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.ReductionDimension.IntegralCombinations

noncomputable section

universe u

namespace PadicSections
namespace K

open B V Polynomial

variable {E : Type u} [Field E] {F : Type u} [Field F] [Algebra E F]

theorem exists_common_denominator_aeval₂ (x : F) {P : F → Prop} (hP : ∀ (q : E[X]) (f : F), P f → P (aeval x q * f))
    {ι : Type*} [DecidableEq ι] (s : Finset ι) (c : ι → F)
    (h : ∀ j ∈ s, ∃ q : E[X], aeval x q ≠ 0 ∧ P (aeval x q * c j)) :
    ∃ q : E[X], aeval x q ≠ 0 ∧ ∀ j ∈ s, P (aeval x q * c j) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by simp, by simp⟩
  | insert j s hj ih =>
    obtain ⟨q1, h1, hP1⟩ := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    obtain ⟨q2, h2, hP2⟩ := h j (Finset.mem_insert_self _ _)
    refine ⟨q1 * q2, by simp [h1, h2], ?_⟩
    intro i hi
    rcases Finset.mem_insert.1 hi with rfl | hi
    · have := hP q1 _ hP2
      rwa [← mul_assoc, ← map_mul] at this
    · have := hP q2 _ (hP1 i hi)
      rwa [← mul_assoc, ← map_mul, mul_comm q2] at this

theorem exists_aeval_mul_eq_aeval_of_mem_adjoin (x : F) {c : F} (hc : c ∈ IntermediateField.adjoin E ({x} : Set F)) :
    ∃ q : E[X], aeval x q ≠ 0 ∧ ∃ p : E[X], aeval x p = aeval x q * c := by
  obtain ⟨r, s, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff (F := E) c).1 hc
  by_cases hs : aeval x s = 0
  · exact ⟨1, by simp, 0, by simp [hs]⟩
  · exact ⟨s, hs, r, by rw [mul_div_cancel₀ _ hs]⟩

end K
end PadicSections
