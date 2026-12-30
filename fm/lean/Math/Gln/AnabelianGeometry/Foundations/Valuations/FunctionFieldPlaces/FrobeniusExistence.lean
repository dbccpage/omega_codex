import Mathlib
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.WhittakerSums.Main
import Gln.AnabelianGeometry.Foundations.Valuations.FrobeniusExistence.AlgebraicClosure
import Gln.AnabelianGeometry.Foundations.Valuations.FrobeniusExistence.Main

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

theorem frobEx_holds : FrobEx := by
  intro ka K _ _ _ _ hK w hw
  haveI := finite_residueField_below hK w hw
  obtain ⟨g, h1, h2⟩ := exists_frobenius_algClosure_pow_card w 1
  exact ⟨g, h1, fun a ha => by simpa using h2 a ha⟩

end FunctionFieldLFunctionRoots
end G
end PadicSections
