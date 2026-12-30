import Gln.AnabelianGeometry.Foundations.Assembly.UnramifiedCorrespondence.HigherDimensionalDefs
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.ProductDecomposition.Main
namespace PadicSections.G.FunctionFieldLanglands
theorem product_of_higherDimensionalFacts (h : HigherDimensionalFacts) (ks : CurveSystemFacts) (d : LocalSystemEquidistribution.EquidistributionPlaceCorrespondence) (e : LocalSystemEquidistribution.CutE) : VirtualProductForAll := by
  obtain ⟨p, -, ar, -, -, -, -, -, ch, -, rp, ke, cf, rg⟩ := h
  obtain ⟨-, av, mr, xi, -⟩ := ks
  exact hProd_of ar rp p ch cf ke rg d e xi av mr
end PadicSections.G.FunctionFieldLanglands
