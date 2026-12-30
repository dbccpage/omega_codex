import Gln.AnabelianGeometry.HilbertianFields.AbsoluteValueStatements
set_option autoImplicit false
namespace HilbertianFields.HilbertianProofs
open Filter

theorem bounded_elements_valuation_subring : HilbertianFields.BoundedElementsValuationSubring := by
  intro I K _ U v
  let P : (I → K) → Prop := fun z => ∃ B : ℝ, ∀ᶠ j in U, v (z j) ≤ B
  refine ⟨{ carrier := {x | ∃ z, ultrapowerMk₂ U z = x ∧ P z}
            mul_mem' := ?_, one_mem' := ⟨1, rfl, 1, Eventually.of_forall fun j => by simp⟩
            add_mem' := ?_, zero_mem' := ⟨0, rfl, 0, Eventually.of_forall fun j => by simp⟩
            neg_mem' := ?_, mem_or_inv_mem' := ?_ }, fun z => ⟨?_, fun h => ⟨z, rfl, h⟩⟩⟩
  · rintro _ _ ⟨a, rfl, A, ha⟩ ⟨b, rfl, B, hb⟩
    refine ⟨a * b, rfl, A * B, ?_⟩
    filter_upwards [ha, hb] with j h1 h2
    rw [Pi.mul_apply, map_mul]
    exact mul_le_mul h1 h2 (v.nonneg _) ((v.nonneg _).trans h1)
  · rintro _ _ ⟨a, rfl, A, ha⟩ ⟨b, rfl, B, hb⟩
    refine ⟨a + b, rfl, A + B, ?_⟩
    filter_upwards [ha, hb] with j h1 h2
    exact (v.add_le _ _).trans (add_le_add h1 h2)
  · rintro _ ⟨a, rfl, A, ha⟩
    refine ⟨-a, rfl, A, ?_⟩
    filter_upwards [ha] with j h1
    rw [Pi.neg_apply, v.map_neg]
    exact h1
  · intro x
    obtain ⟨a, rfl⟩ : ∃ a, ultrapowerMk₂ U a = x := Quotient.exists_rep x
    rcases U.em fun j => v (a j) ≤ 1 with h | h
    · exact .inl ⟨a, rfl, 1, h⟩
    · have e : ultrapowerMk₂ U a * ultrapowerMk₂ U a⁻¹ = 1 := by
        rw [← map_mul, ← map_one (ultrapowerMk₂ U)]
        refine Ideal.Quotient.eq.2 (show ∀ᶠ j in U, (a * a⁻¹ - 1) j = 0 from ?_)
        filter_upwards [h] with j h1
        have : a j ≠ 0 := fun c => h1 (by simp [c])
        simp [this]
      refine .inr ⟨a⁻¹, eq_inv_of_mul_eq_one_right e, 1, ?_⟩
      filter_upwards [h] with j h1
      rw [Pi.inv_apply, map_inv₀]
      exact inv_le_one_of_one_le₀ (not_le.1 h1).le
  · rintro ⟨a, e, A, ha⟩
    have e' : ∀ᶠ j in U, (a - z) j = 0 := Ideal.Quotient.eq.1 e
    refine ⟨A, ?_⟩
    filter_upwards [ha, e'] with j h1 h2
    rw [← sub_eq_zero.1 h2]
    exact h1

end HilbertianFields.HilbertianProofs
