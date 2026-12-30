import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.LogarithmicDerivative.Part03
import Gln.AnabelianGeometry.Foundations.Curves.LogarithmicDerivative.LocalEquations
import Gln.AnabelianGeometry.Foundations.Curves.LogarithmicDerivative.ResidueRationality

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem localEquationTermAdditivity_of : LocalEquationTermAdditivity := localEquationTermAdditivity_of_localTerm localTermDependsOnOrder_holds localTermAdditive_holds

theorem localEquationThirdProperty_of (hRs : ResidueStatement) : LocalEquationThirdProperty := localEquationThirdProperty_of_hypothesis hRs

theorem localEquationProperties_of (hDe2 : DerivationStatementTwo) (hCa0 : CartierOperatorStatement) (hRs : ResidueStatement) : LocalEquationProperties :=
  ⟨localEquationExistence₂_of, localEquationTermAdditivity_of, localEquationThirdProperty_of hRs, localEquationFourthProperty_of hDe2 hCa0 hRs⟩

end PadicSections.G.Mv
