import Mathlib

noncomputable section

open Classical Polynomial

namespace PadicSections.G.Mv

theorem mem_sup_adjoin_iff_aeval {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (E : IntermediateField K Ω)
    (b : Ω) (p : ℕ) (hp : p.Prime) (hb : b ^ p ∈ E) :
    (∀ a ∈ E ⊔ IntermediateField.adjoin K {b}, ∃ f : E.toSubfield[X], aeval b f = a) ∧
      ∀ f : E.toSubfield[X], aeval b f ∈ E ⊔ IntermediateField.adjoin K {b} := by
  set M : Subfield Ω := E.toSubfield
  have hint : IsIntegral M b := by
    refine ⟨X ^ p - C (⟨b ^ p, hb⟩ : M), monic_X_pow_sub_C _ hp.ne_zero, ?_⟩
    rw [eval₂_sub, eval₂_X_pow, eval₂_C]
    exact sub_eq_zero.2 rfl
  set T : IntermediateField M Ω := IntermediateField.adjoin M {b}
  set T' : IntermediateField K Ω := T.toSubfield.toIntermediateField (fun x => by
    have hx : algebraMap K Ω x ∈ M := E.algebraMap_mem x
    exact T.algebraMap_mem ⟨_, hx⟩)
  constructor
  · intro a ha
    have hle : E ⊔ IntermediateField.adjoin K {b} ≤ T' := by
      refine sup_le ?_ ?_
      · intro x hx
        exact T.algebraMap_mem (⟨x, hx⟩ : M)
      · rw [IntermediateField.adjoin_simple_le_iff]
        exact IntermediateField.mem_adjoin_simple_self M b
    have haT : a ∈ T := hle ha
    have h1 : a ∈ T.toSubalgebra := haT
    rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic,
      Algebra.adjoin_singleton_eq_range_aeval] at h1
    obtain ⟨f, hf⟩ := h1
    exact ⟨f, hf⟩
  · intro f
    rw [aeval_eq_sum_range]
    refine sum_mem fun i _ => ?_
    rw [Algebra.smul_def]
    refine mul_mem ?_ (pow_mem ?_ _)
    · exact (le_sup_left : E ≤ _) (f.coeff i).2
    · exact (le_sup_right : IntermediateField.adjoin K {b} ≤ _)
        (IntermediateField.mem_adjoin_simple_self K b)

end PadicSections.G.Mv
