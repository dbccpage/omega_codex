import Gln.AnabelianGeometry.Foundations.Valuations.TameGenerator.FromConjugacy
import Gln.AnabelianGeometry.Foundations.Valuations.ConjugacyOfPlaces.Main
import Gln.AnabelianGeometry.Foundations.Valuations.UnramifiedConstants.Main
import Gln.AnabelianGeometry.Foundations.Valuations.DiscreteExtension.Main

namespace PadicSections
namespace G

theorem tameGeneratorOverFunctionField_holds : TameGeneratorOverFunctionField :=
  tameGeneratorOverFunctionField_of_conjugacy fun p ka E A _ _ _ _ _ =>
    ⟨placesConjugateOverIntermediate_holds p ka E A, uniformizerStaysParameter_holds p ka E A, parameterAfterFiniteAdjoin_holds p ka E A⟩

end G
end PadicSections
