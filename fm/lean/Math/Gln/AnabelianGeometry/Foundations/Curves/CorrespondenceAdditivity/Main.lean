import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CorrespondenceAdditivity.ConstantDivisorPairing
import Gln.AnabelianGeometry.Foundations.Curves.CorrespondenceAdditivity.FromHalves
import Gln.AnabelianGeometry.Foundations.Curves.CorrespondenceAdditivity.FormsHalf
import Gln.AnabelianGeometry.Foundations.Curves.DerivationProperties.Main
import Gln.AnabelianGeometry.Foundations.Curves.CartierOperator.Main

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem pairingAdjointAdditive_of_premises (hLeR : LocalEquationAuxiliaryC) (hRs : ResidueStatement) : PairingAdjointAdditive :=
  pairingAdjointAdditive_of_pairsToZero derivationStatementTwo_holds (cartierOperatorStatement_of_derivation derivationStatementTwo_holds) hLeR (residuePairingSpecialization_of_localEquation hLeR derivationStatementTwo_holds (cartierOperatorStatement_of_derivation derivationStatementTwo_holds))
    (rationalDivisorPairsToZero_of_premises derivationStatementTwo_holds (cartierOperatorStatement_of_derivation derivationStatementTwo_holds) hLeR hRs)

theorem correspondenceAdditivity_of_localEquations (hKa0 : KodairaSpencerStatement) (hAv0 : LocalEquationProperties) (hLeR : LocalEquationAuxiliaryC) (hRs : ResidueStatement) : SrD :=
  correspondenceAdditivity_of_formMap_of_pairingAdjoint (formMapAdditive_of hKa0 hAv0 derivationStatementTwo_holds) (pairingAdjointAdditive_of_premises hLeR hRs)

end PadicSections.G.Mv
