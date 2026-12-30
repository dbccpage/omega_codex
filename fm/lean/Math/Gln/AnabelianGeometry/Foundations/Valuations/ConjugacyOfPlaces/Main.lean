import Gln.AnabelianGeometry.Foundations.Valuations.ConjugacyOfPlaces.MaximalEmbedding
import Gln.AnabelianGeometry.Foundations.Valuations.ConjugacyOfPlaces.SimpleExtension
import Gln.AnabelianGeometry.Foundations.Valuations.ConjugacyOfPlaces.Approximation

namespace PadicSections
namespace G

theorem placesConjugateOverIntermediate_holds (p : ℕ) (ka E A : Type) [Field ka] [Field E] [Field A] [Algebra E A]
    [Algebra ka E] : PlacesConjugateOverIntermediate p ka E A :=
  placesConjugateOverIntermediate_of_simpleExt (placesConjugateSimpleExt_of_approximation (finitePlaceApproximation_holds p ka E A))

end G
end PadicSections
