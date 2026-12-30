import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CartierOperator.ResidueInvariance

noncomputable section

namespace PadicSections.G.Mv

theorem cartierOperatorStatement_of_derivation (hDe2 : DerivationStatementTwo) : CartierOperatorStatement :=
  cartierOperatorStatement_of_clauses cartierAlgebraicClauses_holds cartierPoleClauses_holds cartierResidueClause_holds hDe2

end PadicSections.G.Mv
