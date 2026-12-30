import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.MultiplicationDegree.Reduction
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.MultiplicationDegree.GenericPoint
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.MultiplicationDegree.DegreeInvariance
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.MultiplicationDegree.Finiteness
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.MultiplicationDegree.UpperBound
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.MultiplicationDegree.LowerBound
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.MultiplicationDegree.DimensionComparison

noncomputable section

open Classical

namespace PadicSections.G.DegreeOfGradedCount

open PadicSections.G.ThetaVarieties PadicSections.G.Mv PadicSections.G.SectionGeneratorsGradedCount

theorem dg_of_pp_sn_grCnt (hPp : MultiplicationByIntegerProperty) (hSn : JacobianBaseChangeAuxiliary) (hGr : GrCnt) : MultiplicationDegreeProperty :=
  PadicSections.G.DegreeFromParts.degree_or_digit_sums_of_parts (PadicSections.G.DegreeQuotientField.dgQ_of hPp) (PadicSections.G.DegreeGenericProof.degreeGenericPoint_of hPp)
    PadicSections.G.QuotientFieldDegreeEquality.degreeEquality_of (PadicSections.G.DegreeFinitenessProof.degreeFiniteness_of hPp)
    (PadicSections.G.DegreeCountFromComparison.degreeCount_of_parts2 PadicSections.G.DegreeLowerBoundProof.multiplicationDegreeLowerBound_of (PadicSections.G.DegreeUpperBoundProof.degreeUpperBound_of hSn)
      (PadicSections.G.GradedComparisonProof.degreeGradedComparison_of hPp hGr))

end PadicSections.G.DegreeOfGradedCount
