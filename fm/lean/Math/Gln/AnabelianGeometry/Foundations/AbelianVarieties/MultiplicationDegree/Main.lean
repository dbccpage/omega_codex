import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.MultiplicationDegree.FromGradedCount
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.MultiplicationDegree.GradedCount

noncomputable section

open Classical

namespace PadicSections.G.MultiplicationDegree

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

theorem multiplication_degree_of_premises (hPp : MultiplicationByIntegerProperty) (hSn : JacobianBaseChangeAuxiliary) (hFN : FiniteTypeDomainPerfectFieldStatement) : MultiplicationDegreeProperty :=
  PadicSections.G.DegreeOfGradedCount.dg_of_pp_sn_grCnt hPp hSn (PadicSections.G.GradedCountCoefficients.grCnt_of hFN)

end PadicSections.G.MultiplicationDegree
