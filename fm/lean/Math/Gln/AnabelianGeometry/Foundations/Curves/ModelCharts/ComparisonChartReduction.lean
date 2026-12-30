import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ModelCharts.Part01
import Gln.AnabelianGeometry.Foundations.Curves.PullbackOfPlaces.PullbackPushforward
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
theorem comparisonLevelExists_of_pullbackImages (hD1 : D1) (hC1 : C1) (hG3 : G3) (hP4 : P4) (hc : PullbackImagesOverPoles) : ComparisonLevelExists :=
  comparisonLevelExists_of_namedChart hD1 hC1 hG3 hP4 (comparisonLevelNamedChart_of hc (pxswd_of divisorPullbackExists_holds divisorPushforwardExists_holds))
end PadicSections.G.LocalCurveModels
