import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.MultiplicationByP.CoprimeCase
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.MultiplicationByP.FieldOfDefinition

noncomputable section

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem multiplicationByIntegerProperty_of_premises (hBc : JacobianBaseChange₂) (hHt : PadicSections.G.ZarhinThetaJacobians.HeightStatement) (hS0a : S0a) (hS0b : S0b) (hC0 : C0) (hQz : QuadraticProductRelation) : MultiplicationByIntegerProperty :=
  pp_of_multiplication_clauses (multiplicationByPFirstClause_of_premises hBc hHt hS0a hS0b hC0)
    (multiplicationClauseCoprime_of_thetaQuotients (thetaQuotientsWithBasePoint_of hQz hC0) hS0a hC0) (multiplicationClause_prime (thetaQuotientsWithBasePoint_of hQz hC0) hS0a hC0)

end PadicSections.G.Mv
