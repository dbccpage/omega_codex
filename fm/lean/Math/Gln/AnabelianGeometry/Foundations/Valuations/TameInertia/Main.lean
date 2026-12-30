import Gln.AnabelianGeometry.Foundations.Valuations.TameInertia.GeneratorStatementsPrime
import Gln.AnabelianGeometry.Foundations.Valuations.TameInertia.Uniformizer
import Gln.AnabelianGeometry.Foundations.Valuations.TameInertia.ProRPartOfInertia
import Gln.AnabelianGeometry.Foundations.Valuations.InertiaConjugacy.Main
import Gln.AnabelianGeometry.Foundations.Valuations.TameGenerator.FromConjugacy
import Gln.AnabelianGeometry.Foundations.Valuations.ConjugacyOfPlaces.Main
import Gln.AnabelianGeometry.Foundations.Valuations.UnramifiedConstants.Main

namespace PadicSections
namespace G

theorem tame_generator_and_frattini_decomposition (p : ℕ) (ka E A : Type) [Field ka] [Field E] [Field A] [Algebra E A]
    [Algebra ka E] (hS : IsFiniteFunctionFieldSetting p ka E A) (r : ℕ) [Fact r.Prime] (hrp : r ≠ p) :
    TameGeneratorAndFrattiniForm p E A r :=
  of_parts3 p ka E A hS r hrp
    (tau_of_parts2 p ka E A r (closurePlaceHasUniformizer_holds p ka E A)
      (kummer_inertiaMovesUniformizerRoots_of_conjugate_of_parameter r (placesConjugateOverIntermediate_holds p ka E A) (uniformizerStaysParameter_holds p ka E A))
      (proPartKeepsRootActionOfPrime_holds p ka E A r))
    (proInertiaConjugacyOfFunctionField_holds p ka E A r)

end G
end PadicSections
