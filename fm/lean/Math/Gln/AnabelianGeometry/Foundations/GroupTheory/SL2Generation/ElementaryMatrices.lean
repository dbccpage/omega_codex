import Gln.AnabelianGeometry.Foundations.Statements.DigitWordLemma.GenerationData

namespace PadicSections
namespace G
namespace Hzk

open Matrix

private def slTwoUpperElem {R : Type} [CommRing R] (b : R) : Matrix.SpecialLinearGroup (Fin 2) R :=
  ⟨!![1, b; 0, 1], by simp⟩

private def slTwoLowerElem {R : Type} [CommRing R] (b : R) : Matrix.SpecialLinearGroup (Fin 2) R :=
  ⟨!![1, 0; b, 1], by simp⟩

private lemma slTwoUpperElem_coe {R : Type} [CommRing R] (b : R) :
    ((slTwoUpperElem b : Matrix.SpecialLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) = !![1, b; 0, 1] := rfl

private lemma slTwoLowerElem_coe {R : Type} [CommRing R] (b : R) :
    ((slTwoLowerElem b : Matrix.SpecialLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) = !![1, 0; b, 1] := rfl

private lemma slTwo_entries_det_eq_one {R : Type} [CommRing R] (g : Matrix.SpecialLinearGroup (Fin 2) R) :
    (g : Matrix (Fin 2) (Fin 2) R) 0 0 * (g : Matrix (Fin 2) (Fin 2) R) 1 1 -
      (g : Matrix (Fin 2) (Fin 2) R) 0 1 * (g : Matrix (Fin 2) (Fin 2) R) 1 0 = 1 := by
  have h := g.2
  rw [Matrix.det_fin_two] at h
  exact h

private lemma slTwo_mem_of_entry_zero_zero_eq_one {R : Type} [CommRing R] (H : Subgroup (Matrix.SpecialLinearGroup (Fin 2) R))
    (hU : ∀ b : R, slTwoUpperElem b ∈ H) (hL : ∀ b : R, slTwoLowerElem b ∈ H)
    (g : Matrix.SpecialLinearGroup (Fin 2) R) (h1 : (g : Matrix (Fin 2) (Fin 2) R) 0 0 = 1) :
    g ∈ H := by
  have hd := slTwo_entries_det_eq_one g
  have he : g = slTwoLowerElem ((g : Matrix (Fin 2) (Fin 2) R) 1 0) * slTwoUpperElem ((g : Matrix (Fin 2) (Fin 2) R) 0 1) := by
    rw [h1] at hd
    ext i j
    rw [Matrix.SpecialLinearGroup.coe_mul, slTwoUpperElem_coe, slTwoLowerElem_coe]
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, h1] <;> linear_combination hd
  rw [he]
  exact H.mul_mem (hL _) (hU _)

private lemma slTwo_mem_of_isUnit_lower_left {R : Type} [CommRing R] (H : Subgroup (Matrix.SpecialLinearGroup (Fin 2) R))
    (hU : ∀ b : R, slTwoUpperElem b ∈ H) (hL : ∀ b : R, slTwoLowerElem b ∈ H)
    (g : Matrix.SpecialLinearGroup (Fin 2) R) (hc : IsUnit ((g : Matrix (Fin 2) (Fin 2) R) 1 0)) :
    g ∈ H := by
  obtain ⟨c, hc⟩ := hc
  set x : R := (1 - (g : Matrix (Fin 2) (Fin 2) R) 0 0) * (c⁻¹ : Rˣ)
  have h1 : ((slTwoUpperElem x * g : Matrix.SpecialLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 0 0 = 1 := by
    rw [Matrix.SpecialLinearGroup.coe_mul, slTwoUpperElem_coe, Matrix.mul_apply, Fin.sum_univ_two]
    simp only [x, ← hc]
    simp
  have hm := slTwo_mem_of_entry_zero_zero_eq_one H hU hL _ h1
  have : g = (slTwoUpperElem x)⁻¹ * (slTwoUpperElem x * g) := by group
  rw [this]
  exact H.mul_mem (H.inv_mem (hU _)) hm

theorem SL2Gen_holds : SL2Gen := by
  intro R _ _ H hU hL
  have hU' : ∀ b : R, slTwoUpperElem b ∈ H := hU
  have hL' : ∀ b : R, slTwoLowerElem b ∈ H := hL
  rw [eq_top_iff]
  intro g _
  by_cases hc : IsUnit ((g : Matrix (Fin 2) (Fin 2) R) 1 0)
  · exact slTwo_mem_of_isUnit_lower_left H hU' hL' g hc
  · have hd := slTwo_entries_det_eq_one g
    have ha : IsUnit ((g : Matrix (Fin 2) (Fin 2) R) 0 0) := by
      have hs : (g : Matrix (Fin 2) (Fin 2) R) 0 0 * (g : Matrix (Fin 2) (Fin 2) R) 1 1 +
          (-((g : Matrix (Fin 2) (Fin 2) R) 0 1 * (g : Matrix (Fin 2) (Fin 2) R) 1 0)) = 1 := by
        rw [← sub_eq_add_neg]; exact hd
      rcases IsLocalRing.isUnit_or_isUnit_of_add_one hs with h | h
      · exact isUnit_of_mul_isUnit_left h
      · have h' : IsUnit ((g : Matrix (Fin 2) (Fin 2) R) 0 1 * (g : Matrix (Fin 2) (Fin 2) R) 1 0) := by
          simpa using h.neg
        exact absurd (isUnit_of_mul_isUnit_right h') hc
    obtain ⟨a, ha⟩ := ha
    set y : R := (1 - (g : Matrix (Fin 2) (Fin 2) R) 1 0) * (a⁻¹ : Rˣ)
    have h1 : ((slTwoLowerElem y * g : Matrix.SpecialLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 1 0 = 1 := by
      rw [Matrix.SpecialLinearGroup.coe_mul, slTwoLowerElem_coe, Matrix.mul_apply, Fin.sum_univ_two]
      simp only [y, ← ha]
      simp
    have hm := slTwo_mem_of_isUnit_lower_left H hU' hL' _ (by rw [h1]; exact isUnit_one)
    have : g = (slTwoLowerElem y)⁻¹ * (slTwoLowerElem y * g) := by group
    rw [this]
    exact H.mul_mem (H.inv_mem (hL' _)) hm

end Hzk
end G
end PadicSections
