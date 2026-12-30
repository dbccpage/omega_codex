import Gln.Functoriality.SmallRank.LFunctions.ConverseTheorem.RamifiedWhittakerFunctions
import Gln.Functoriality.SmallRank.LFunctions.ConverseTheorem.Convergence
import Gln.Functoriality.SmallRank.LFunctions.ConverseTheorem.Unfolding
import Gln.Functoriality.SmallRank.LFunctions.ConverseTheorem.MellinInversion
import Gln.Functoriality.SmallRank.LFunctions.ConverseTheorem.SpectralExpansion
import Gln.Functoriality.SmallRank.LFunctions.EntireConverseTheorem.LocalFamily
import Gln.Functoriality.SmallRank.LFunctions.EntireConverseTheorem.Gauge
import Gln.Functoriality.SmallRank.LFunctions.EntireConverseTheorem.Assembly
import Gln.Functoriality.SmallRank.LFunctions.EntireConverseTheorem.EulerFactors
import Gln.Functoriality.SmallRank.LFunctions.EntireConverseTheorem.PureTensorIdentity
import Gln.Functoriality.SmallRank.LFunctions.EntireConverseTheorem.Automorphy
namespace CyclicBaseChange.C
open CogdellPiatetskiShapiroConverse
theorem converseTheoremEntire_of_simpleSupercuspidal (hS : SimpleTraceFormula.SimpleSupercuspidalProperties) (I : AutomorphicTensorProduct.In) : ConverseTheoremEntire :=
  have g := gaugeImplication_holds localFamilyOfDatum_holds
  converseTheoremEntire_of_automorphy hS I UnitaryConverseTheorem.Cp.locS localFamilyOfDatum_holds classE (tAut localFamilyOfDatum_holds g UnitaryConverseTheorem.Cp.conv (tUV localFamilyOfDatum_holds g UnitaryConverseTheorem.Cp.conv (UnitaryConverseTheorem.Cp.unfoldingOfConvergence UnitaryConverseTheorem.Cp.conv) UnitaryConverseTheorem.Cp.mellinInversion_holds UnitaryConverseTheorem.Cp.spec
    (tEul hS localFamilyOfDatum_holds g (UnitaryConverseTheorem.Cp.unfoldingOfConvergence UnitaryConverseTheorem.Cp.conv))))
end CyclicBaseChange.C
