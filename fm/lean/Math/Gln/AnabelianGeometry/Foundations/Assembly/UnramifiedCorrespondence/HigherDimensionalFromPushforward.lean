import Gln.AnabelianGeometry.Foundations.Assembly.UnramifiedCorrespondence.HigherDimensional
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FiniteGeneration.Main
import Gln.AnabelianGeometry.Foundations.EtaleCohomology.FibreTraces.Main
namespace PadicSections.G.FunctionFieldLanglands
open LocalSystemEquidistribution in
theorem higherDimensionalFacts_of_pushforward (h : Pts → ZFg → LocalSystemEquidistribution.TM → HeightOnePrimesLocallyPrincipal → PushforwardRelDimOne ∧ Res) (lp : HeightOnePrimesLocallyPrincipal) (tm : ProductFormulaTraceTheory.TM) (t2 : ProductFormulaTraceTheory.T2) : HigherDimensionalFacts :=
  higherDimensionalFacts_of (h pts_holds zFg_holds (TM_of_TM_of_T2 tm t2) lp).1 (h pts_holds zFg_holds (TM_of_TM_of_T2 tm t2) lp).2
end PadicSections.G.FunctionFieldLanglands
