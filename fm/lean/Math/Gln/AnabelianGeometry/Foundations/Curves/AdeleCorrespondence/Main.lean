import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.AdeleCorrespondence.Existence
import Gln.AnabelianGeometry.Foundations.Curves.DerivationProperties.Main
import Gln.AnabelianGeometry.Foundations.Curves.CartierOperator.Main

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem adeleCorrespondence_of_localEquations (hLeR : LocalEquationAuxiliaryC) (hRs : ResidueStatement) (hVx : LocalEquationAuxiliaryA) : SrB :=
  adeleCorrespondence_of_residue_of_cartier hLeR hRs hVx derivationStatementTwo_holds (cartierOperatorStatement_of_derivation derivationStatementTwo_holds)

end PadicSections.G.Mv
