import Gln.AnabelianGeometry.Foundations.LFunctions.Dwork.SlopeDecomposition
import Gln.AnabelianGeometry.Foundations.LFunctions.Dwork.CoefficientRing
import Gln.AnabelianGeometry.Foundations.LFunctions.Dwork.Approximation
import Gln.AnabelianGeometry.Foundations.Algebra.SymmetricFunctions.Slope
import Gln.AnabelianGeometry.Foundations.LFunctions.Dwork.BlockDecomposition

namespace PadicSections.G.FunctionFieldLanglands.DworkTheory

theorem d3_full : D3 :=
  d3_holds d1_holds perfectRingExhaustion_holds PadicSections.G.FunctionFieldLanglands.SymmetricFunctionAlgebra.slope_holds blk_holds

end PadicSections.G.FunctionFieldLanglands.DworkTheory
