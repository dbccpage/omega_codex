import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreierFamily.OfTraceFormula
import Gln.AnabelianGeometry.Foundations.TraceFormula.PicardTorsion.Main

namespace PadicSections
namespace G

theorem hhodd_holds : ArtinSchreierFamilyOddPrime :=
  artinSchreierFamilyOddPrime_of_traceFormula FrobeniusTraceFormula.traceFormulaModPrimePower_holds

end G
end PadicSections
