import Gln.Functoriality.SmallRank.LFunctions.TripleProduct.FunctionalEquation
import Gln.Functoriality.SmallRank.AutomorphicForms.Ramanujan.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.Statement
import Gln.Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.InfinitesimalCharacters
namespace CyclicBaseChange.E.S
open CyclicBaseChange.Top
theorem tmp : ExponentsAndTemperedness := TripleLFunctionLocal.tmp (CMBaseChange.temperedOfUnitarySupport_holds o2.core) (CMBaseChange.t4F o2.core o2.tt2) o2.t4i
theorem tri : TripleProductLFunction₂ := TripleLFunctionLocal.tri inn o2.sch o2.t3F o2.toOp1.T1c (CMBaseChange.uni inn) o2.mb RankinSelbergTheory.Main.ms CyclicBaseChange.C.pQ
  (SolubleTowers.infTc inn (CMBaseChange.ArchimedeanSeparation.aux_statement_of_cm_statement o2.mb) ArchimedeanWhittakerTheory.HeckeCharacterDensity.heckeInfinityTypeDensity_holds)
end CyclicBaseChange.E.S
