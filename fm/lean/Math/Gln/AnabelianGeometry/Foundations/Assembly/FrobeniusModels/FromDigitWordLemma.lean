import Mathlib
import Gln.AnabelianGeometry.Foundations.Assembly.FrobeniusModels.FromFibrePoints
import Gln.AnabelianGeometry.Foundations.Algebra.FibreFrobeniusTrace.Main

noncomputable section

namespace PadicSections
namespace G
namespace ModelFactsAllLevels

theorem modelsAfterBaseChange'_of_lemK (hK : Hzk.DigitWordLemmaGaloisCover) : KummerReductionSourceData.ModelsWithoutBaseChange :=
  modelsAfterBaseChange'_of_fib PadicSections.G.FibrePointSum.fibre_points_holds hK

end ModelFactsAllLevels
end G
end PadicSections
