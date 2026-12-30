import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ResidueDiscCount.FromSeparatingChart
import Gln.AnabelianGeometry.Foundations.Curves.ResidueDiscCount.NormOneFunctions
import Gln.AnabelianGeometry.Foundations.Curves.ResidueDiscCount.WholeDisc
import Gln.AnabelianGeometry.Foundations.Curves.SeparatingChart.Main
import Gln.AnabelianGeometry.Foundations.Curves.ApproximationNorm.Main
noncomputable section
namespace PadicSections.G.LocalCurveModels

theorem residueDiscCount_of_parts (h0 : M0) (h1 : M1) (h2 : M2) (h3 : M3) (hND : NoDefect₂) : ModelConstantsStatement :=
  modelConstants_of_separatingChart_of_wholeDisc h2 (existsSeparatingChart_holds h0 h1 h3) (wholeDiscIdentity_of_normOne (wholeDiscIdentityNormOne_of_noDefect hND h1) (existsApproximateInverseConstants_holds h0))

end PadicSections.G.LocalCurveModels
