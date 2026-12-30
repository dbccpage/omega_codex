import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.ArtinInduction.FixedField

noncomputable section

open Polynomial IntermediateField

namespace PadicSections
namespace G

theorem algebraMap_const_mem_constantField (ka K E : Type) [Field ka] [Finite ka] [Field K] [Algebra ka K] [Field E]
    [Algebra K E] (ka' : Subfield E)
    (hE : ∀ a : E, IsAlgebraic ka' a → a ∈ Set.range (algebraMap ka' E)) (x : ka) :
    algebraMap K E (algebraMap ka K x) ∈ ka' := by
  have : Fintype ka := Fintype.ofFinite ka
  have hy : (algebraMap K E (algebraMap ka K x)) ^ Fintype.card ka =
      algebraMap K E (algebraMap ka K x) := by
    rw [← map_pow, ← map_pow, FiniteField.pow_card]
  have hq : 1 < Fintype.card ka := Fintype.one_lt_card
  have halg : IsAlgebraic ka' (algebraMap K E (algebraMap ka K x)) := by
    refine ⟨X ^ Fintype.card ka - X, FiniteField.X_pow_card_sub_X_ne_zero ka' hq, ?_⟩
    simp [hy]
  obtain ⟨z, hz⟩ := hE _ halg
  rw [← hz]
  exact z.2

end G
end PadicSections
