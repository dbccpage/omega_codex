import Gln.AnabelianGeometry.Foundations.Statements.DigitWordLemma.Decomposition
import Gln.AnabelianGeometry.Foundations.Algebra.FiniteGeneration.FiniteGeneratingSet

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open HE KummerReductionSourceData TruncatedWittModel

theorem wittQuotientArtinian_holds : WittQuotientArtinian := by
  intro p _ K _ X hX om _ κ
  have : Finite X.k := hX.1
  have : CharP X.k p := hX.2.1
  exact (PadicSections.G.TeichmullerFiniteGenerators.wkart_holds p X.k om (qq X) rfl).2 κ

end Hzk
end G
end PadicSections
