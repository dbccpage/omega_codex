import Gln.AnabelianGeometry.Foundations.Valuations.TameGenerator.FromAllStatements
import Gln.AnabelianGeometry.Foundations.Valuations.TameGenerator.ConstantResidues
import Gln.AnabelianGeometry.Foundations.Valuations.KummerAutomorphism.Main
import Gln.AnabelianGeometry.Foundations.Valuations.RadicalExtension.UniquePlace
import Gln.AnabelianGeometry.Foundations.Valuations.TameInertia.Uniformizer

namespace PadicSections
namespace G

theorem tameGeneratorOverFunctionField_of_conjugacy (hC : ∀ (p : ℕ) (ka E A : Type) [Field ka] [Field E] [Field A]
    [Algebra E A] [Algebra ka E], PlacesConjugateOverIntermediate p ka E A ∧ UniformizerStaysParameter p ka E A ∧
      ParameterAfterFiniteAdjoin p ka E A) : TameGeneratorOverFunctionField :=
  tameGeneratorOverFunctionField_of_ingredients fun p ka E A _ _ _ _ _ => ⟨fixesPlaceAndConstantsInInertia_holds p ka E A, exists_kummer_automorphism p ka E A, placeUniqueOverRadicalField_holds p ka E A,
    (hC p ka E A).1, closurePlaceHasUniformizer_holds p ka E A, (hC p ka E A).2.1, (hC p ka E A).2.2⟩

theorem kummer_inertiaMovesUniformizerRoots_of_conjugate_of_parameter {p : ℕ} {ka E A : Type} [Field ka] [Field E] [Field A] [Algebra E A]
    [Algebra ka E] (r : ℕ) (hC : PlacesConjugateOverIntermediate p ka E A) (hUr : UniformizerStaysParameter p ka E A) :
    InertiaKummerActionOnRootsOfPrime p ka E A r :=
  kummer_inertiaMovesUniformizerRoots_of_hypotheses r (fixesPlaceAndConstantsInInertia_holds p ka E A) (exists_kummer_automorphism p ka E A) (placeUniqueOverRadicalField_holds p ka E A) hC hUr

end G
end PadicSections
