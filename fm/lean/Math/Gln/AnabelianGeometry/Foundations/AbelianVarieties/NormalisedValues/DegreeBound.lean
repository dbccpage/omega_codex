import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.NormalisedValues.ConjugateDegreeBound
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.NormalisedValues.DegreeBoundValues

noncomputable section

open Classical

namespace PadicSections.G.ValueRatioDegreeBoundAssembly

open PadicSections.B PadicSections.G.ThetaVarieties PadicSections.G.ZarhinThetaJacobians PadicSections.G.SingleLevelData PadicSections.G.DegreeBoundStatements

theorem valueRatioDegreeBound_of (hXs : PlaceDivisorTenthStatement) (hSv : Sv) (hDG : RatioMovedByRootOfUnity) : ValueRatioDegreeBound :=
  valueRatioDegreeBound_of_conjugates_bound (PadicSections.G.RootOfUnityConjugatesDegree.rootOfUnityConjugatesDegreeBound_of hXs) (PadicSections.G.ValueRatiosSeparable.valueRatiosSeparable_of hSv) hDG

end PadicSections.G.ValueRatioDegreeBoundAssembly
