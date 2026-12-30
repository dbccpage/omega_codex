import Gln.AnabelianGeometry.Foundations.Valuations.TameGenerator.KummerElementAndParameter

namespace PadicSections
namespace G

def TameGeneratorIngredients (p : ℕ) (ka E A : Type) [Field ka] [Field E] [Field A] [Algebra E A]
    [Algebra ka E] : Prop :=
  FixesPlaceAndConstantsInInertia p ka E A ∧ ParameterKummerAutExists p ka E A ∧ PlaceUniqueOverRadicalField p ka E A ∧
    PlacesConjugateOverIntermediate p ka E A ∧ ClosurePlaceHasUniformizer p ka E A ∧ UniformizerStaysParameter p ka E A ∧
    ParameterAfterFiniteAdjoin p ka E A

theorem tameGeneratorOverFunctionField_of_ingredients (h : ∀ (p : ℕ) (ka E A : Type) [Field ka] [Field E] [Field A]
    [Algebra E A] [Algebra ka E], TameGeneratorIngredients p ka E A) : TameGeneratorOverFunctionField := by
  intro p ka E A _ _ _ _ _ hS
  obtain ⟨hR, hG, hU, hC, hUn, hUr, hF⟩ := h p ka E A
  exact ⟨tameInertiaGenerator_of_place_unique_of_conjugate hS hR hG hU hC, t_of_parts hS hUn hUr hF⟩

end G
end PadicSections
