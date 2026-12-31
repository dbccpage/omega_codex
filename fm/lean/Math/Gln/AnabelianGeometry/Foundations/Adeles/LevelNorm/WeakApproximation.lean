import Gln.AnabelianGeometry.Foundations.Adeles.LevelNorm.DiscreteValuationRing

namespace PadicSections
namespace G

variable {L : Type} [Field L]

theorem exists_one_lt_valuation_and_valuation_lt_one₃ {A B : ValuationSubring L} {τ : L}
    (hA : isDVRWithUniformizer A τ) (hB : isDVRWithUniformizer B τ) (hne : A ≠ B) :
    ∃ y : L, 1 < A.valuation y ∧ B.valuation y < 1 := by
  have h1 : ¬ B ≤ A := fun h => hne (eq_of_le_of_isDVRWithUniformizer hB hA h).symm
  have h2 : ¬ A ≤ B := fun h => hne (eq_of_le_of_isDVRWithUniformizer hA hB h)
  obtain ⟨a, haB, haA⟩ := Set.not_subset.1 h1
  obtain ⟨b, hbA, hbB⟩ := Set.not_subset.1 h2
  have hb0 : b ≠ 0 := by rintro rfl; exact hbB B.zero_mem
  refine ⟨a * b⁻¹, ?_, ?_⟩
  · have ha1 : 1 < A.valuation a := by rw [← not_le, A.valuation_le_one_iff]; exact haA
    have hb1 : 1 ≤ A.valuation b⁻¹ := by
      have hb := (A.valuation_le_one_iff b).2 hbA
      calc (1 : A.ValueGroup) = A.valuation (b * b⁻¹) := by rw [mul_inv_cancel₀ hb0, map_one]
        _ = A.valuation b * A.valuation b⁻¹ := map_mul _ _ _
        _ ≤ 1 * A.valuation b⁻¹ := mul_le_mul_left hb _
        _ = A.valuation b⁻¹ := one_mul _
    rw [map_mul]
    calc (1 : A.ValueGroup) < A.valuation a := ha1
      _ = A.valuation a * 1 := (mul_one _).symm
      _ ≤ A.valuation a * A.valuation b⁻¹ := mul_le_mul_right hb1 _
  · have hb1 : 1 < B.valuation b := by rw [← not_le, B.valuation_le_one_iff]; exact hbB
    have hb2 := (Valuation.one_lt_val_iff _ hb0).1 hb1
    have ha := (B.valuation_le_one_iff a).2 haB
    rw [map_mul]
    calc B.valuation a * B.valuation b⁻¹ ≤ 1 * B.valuation b⁻¹ := mul_le_mul_left ha _
      _ < 1 := by rw [one_mul]; exact hb2

theorem exists_uniform_bound_of_finset {α : Type} [DecidableEq α] (T : Finset α) (P : α → ℕ → Prop)
    (h : ∀ C ∈ T, ∃ R : ℕ, ∀ r ≥ R, P C r) : ∃ R : ℕ, ∀ C ∈ T, ∀ r ≥ R, P C r := by
  induction T using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert x T hx ih =>
    obtain ⟨R1, h1⟩ := h x (Finset.mem_insert_self _ _)
    obtain ⟨R2, h2⟩ := ih (fun C hC => h C (Finset.mem_insert_of_mem hC))
    refine ⟨max R1 R2, fun C hC r hr => ?_⟩
    rcases Finset.mem_insert.1 hC with rfl | hC
    · exact h1 r (le_trans (le_max_left _ _) hr)
    · exact h2 C hC r (le_trans (le_max_right _ _) hr)

end G
end PadicSections
