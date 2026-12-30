import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.MultiplicationByP.DegreeTwoSections
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaQuotients.SpecializationOfProducts

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties PadicSections.B

theorem isFunField_adjoin_transcendental {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed k] (τ : Ω)
    (hτ : Transcendental k τ) : IsFunField k (IntermediateField.adjoin k {τ}) := by
  set E := IntermediateField.adjoin k {τ}
  let x : E := ⟨τ, IntermediateField.mem_adjoin_simple_self k τ⟩
  have htop : IntermediateField.adjoin k {x} = ⊤ := by
    apply IntermediateField.map_injective E.val
    rw [IntermediateField.adjoin_map, Set.image_singleton]
    ext z
    simp only [IntermediateField.mem_map, IntermediateField.mem_top, true_and]
    constructor
    · intro hz; exact ⟨⟨z, hz⟩, rfl⟩
    · rintro ⟨w, rfl⟩; exact w.2
  refine ⟨⟨{x}, by simpa using htop⟩, ⟨x, ?_, ?_⟩, ?_⟩
  · have : Function.Injective (algebraMap E Ω) := (algebraMap E Ω).injective
    rw [← transcendental_algebraMap_iff this]
    exact hτ
  · refine ⟨fun z => ?_⟩
    have hz : z ∈ IntermediateField.adjoin k {x} := by rw [htop]; trivial
    have : z = algebraMap (IntermediateField.adjoin k {x}) E ⟨z, hz⟩ := rfl
    rw [this]
    exact isAlgebraic_algebraMap _
  · intro a ha
    have hi : IsIntegral k a := ha.isIntegral
    have : Algebra.IsAlgebraic k (IntermediateField.adjoin k {a}) :=
      IntermediateField.isAlgebraic_adjoin_simple hi
    have hb := IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (IntermediateField.adjoin k {a})
    have ha' : a ∈ (⊥ : IntermediateField k E) := hb ▸ IntermediateField.mem_adjoin_simple_self k a
    exact IntermediateField.mem_bot.1 ha'

end PadicSections.G.Mv
