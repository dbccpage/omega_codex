import Mathlib
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.CoordinateFunctions.Differences

noncomputable section

namespace PadicSections
namespace G
namespace HasNonzeroRiemannRochSpace

open scoped BigOperators

section
variable (l : ℕ) [Fact l.Prime] {F : Type} [Group F] [TopologicalSpace F]
    [IsTopologicalGroup F] {d : ℕ} (x : Fin d → F) (fi : List (Fin d) → F → ℤ_[l])

theorem fi1_mul (hfi : IsWordCoordinateSystem l x fi) (a : Fin d) (g h : F) :
    fi [a] (g * h) = fi [a] g + fi [a] h := by
  rw [hfi.2.2.2.2]; simp [Finset.sum_range_succ, hfi.2.1]; ring

theorem fi2_mul (hfi : IsWordCoordinateSystem l x fi) (a b : Fin d) (g h : F) :
    fi [a, b] (g * h) = fi [a, b] g + fi [a] g * fi [b] h + fi [a, b] h := by
  rw [hfi.2.2.2.2]; simp [Finset.sum_range_succ, hfi.2.1]; ring

theorem fi_eq_zero_of_mem_Zc (hfi : IsWordCoordinateSystem l x fi) (i a b : Fin d) (ha : a ≠ i) (hb : b ≠ i) (z : F)
    (hz : z ∈ ClosedCyclicSubgroup₄ (x i)) : fi [a] z = 0 ∧ fi [b] z = 0 ∧ fi [a, b] z = 0 := by
  let H : Subgroup F :=
    { carrier := {g | fi [a] g = 0 ∧ fi [b] g = 0 ∧ fi [a, b] g = 0}
      one_mem' := by simp [hfi.2.2.1]
      mul_mem' := by
        rintro g h ⟨h1, h2, h3⟩ ⟨k1, k2, k3⟩
        refine ⟨?_, ?_, ?_⟩
        · rw [fi1_mul l x fi hfi, h1, k1, add_zero]
        · rw [fi1_mul l x fi hfi, h2, k2, add_zero]
        · rw [fi2_mul l x fi hfi, h1, h3, k3]; ring
      inv_mem' := by
        rintro g ⟨h1, h2, h3⟩
        have e1 := fi1_mul l x fi hfi a g g⁻¹
        have e2 := fi1_mul l x fi hfi b g g⁻¹
        have e3 := fi2_mul l x fi hfi a b g g⁻¹
        rw [mul_inv_cancel, hfi.2.2.1] at e1 e2 e3
        simp only [List.cons_ne_nil, if_false] at e1 e2 e3
        refine ⟨?_, ?_, ?_⟩
        · rw [h1] at e1; linear_combination -e1
        · rw [h2] at e2; linear_combination -e2
        · rw [h1, h3] at e3; linear_combination -e3 }
  have hcl : IsClosed (H : Set F) := by
    show IsClosed {g | fi [a] g = 0 ∧ fi [b] g = 0 ∧ fi [a, b] g = 0}
    exact (isClosed_eq (hfi.1 _) continuous_const).inter
      ((isClosed_eq (hfi.1 _) continuous_const).inter (isClosed_eq (hfi.1 _) continuous_const))
  have hx : x i ∈ H := by
    show fi [a] (x i) = 0 ∧ fi [b] (x i) = 0 ∧ fi [a, b] (x i) = 0
    simp [hfi.2.2.2.1, ha, hb]
  have hle : ClosedCyclicSubgroup₄ (x i) ≤ H :=
    Subgroup.topologicalClosure_minimal _ ((Subgroup.zpowers_le).2 hx) hcl
  exact hle hz

theorem wordCoordinate_singleton_conj (hfi : IsWordCoordinateSystem l x fi) (a : Fin d) (c z : F) :
    fi [a] (c * z * c⁻¹) = fi [a] z := by
  have e := fi1_mul l x fi hfi a c c⁻¹
  rw [mul_inv_cancel, hfi.2.2.1] at e
  simp only [List.cons_ne_nil, if_false] at e
  rw [fi1_mul l x fi hfi, fi1_mul l x fi hfi]
  linear_combination -e

theorem wordCoordinate_pair_conj (hfi : IsWordCoordinateSystem l x fi) (a b : Fin d) (c z : F) (ha : fi [a] z = 0)
    (hb : fi [b] z = 0) : fi [a, b] (c * z * c⁻¹) = fi [a, b] z := by
  have e1 := fi1_mul l x fi hfi b c c⁻¹
  have e3 := fi2_mul l x fi hfi a b c c⁻¹
  rw [mul_inv_cancel, hfi.2.2.1] at e1 e3
  simp only [List.cons_ne_nil, if_false] at e1 e3
  rw [fi2_mul l x fi hfi, fi2_mul l x fi hfi, fi1_mul l x fi hfi, ha, hb]
  linear_combination -e3

theorem wordCoordinate_image_weight_two_letter_eq_zero (hfi : IsWordCoordinateSystem l x fi) (de : F ≃ₜ* F) (hde : KeepsWeightTwoLetterClasses x de) (i a b : Fin d)
    (hi : 2 ≤ i.1) (ha : a ≠ i) (hb : b ≠ i) :
    fi [a] (de (x i)) = 0 ∧ fi [a, b] (de (x i)) = 0 := by
  obtain ⟨z, hz, hc⟩ := hde i hi
  obtain ⟨c, hcz⟩ := isConj_iff.1 hc
  have hy : de (x i) = c⁻¹ * z * c⁻¹⁻¹ := by rw [← hcz]; group
  obtain ⟨z1, z2, z3⟩ := fi_eq_zero_of_mem_Zc l x fi hfi i a b ha hb z hz
  rw [hy, wordCoordinate_singleton_conj l x fi hfi, wordCoordinate_pair_conj l x fi hfi a b _ _ z1 z2]
  exact ⟨z1, z3⟩

end

end HasNonzeroRiemannRochSpace
end G
end PadicSections
