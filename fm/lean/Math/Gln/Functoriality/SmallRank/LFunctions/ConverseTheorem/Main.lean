import Gln.Functoriality.SmallRank.LFunctions.ConverseTheorem.RamifiedWhittakerFunctions
import Gln.Functoriality.SmallRank.LFunctions.ConverseTheorem.LocalRepresentations
import Gln.Functoriality.SmallRank.LFunctions.ConverseTheorem.LocalGauges
import Gln.Functoriality.SmallRank.LFunctions.ConverseTheorem.Convergence
import Gln.Functoriality.SmallRank.LFunctions.ConverseTheorem.Unfolding
import Gln.Functoriality.SmallRank.LFunctions.ConverseTheorem.MellinInversion
import Gln.Functoriality.SmallRank.LFunctions.ConverseTheorem.SpectralExpansion
import Gln.Functoriality.SmallRank.LFunctions.ConverseTheorem.EulerProduct
import Gln.Functoriality.SmallRank.LFunctions.ConverseTheorem.WhittakerSeries
import Gln.Functoriality.SmallRank.LFunctions.ConverseTheorem.Automorphy
namespace UnitaryConverseTheorem
open Cp
theorem converse_theorem_cogdell_piatetskiShapiro (hS : SimpleTraceFormula.SimpleSupercuspidalProperties) (I : AutomorphicTensorProduct.In) : TotallyRealFunctoriality.ConverseTheoremSupercuspidalTwists :=
  have g := gaugeBoundsOfLocalFamilies locF
  converseTheorem_of_local_data hS I locS locF classE (tAut locF g conv (tUV locF g conv (unfoldingOfConvergence conv) mellinInversion_holds spec (tEul hS locF g (unfoldingOfConvergence conv))))
end UnitaryConverseTheorem
