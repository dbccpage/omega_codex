import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DerivationLifts.Part04
import Gln.AnabelianGeometry.Foundations.Curves.DerivationLifts.Part02
import Gln.AnabelianGeometry.Foundations.Curves.DerivationLifts.Part05

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem kodairaSpencerStatement_of_liftWithPoleAtInfinityExists (hDe2 : DerivationStatementTwo) (hRs : ResidueStatement) (hCa0 : CartierOperatorStatement) (h1 : LiftWithPoleAtInfinityExists) : KodairaSpencerStatement :=
  kodairaSpencerStatement_of_clauses h1 (polarPairingIndependentOfLift_of_residue_of_cartier hRs hCa0) (liftsDifferByParameterDerivation_of_killsParameter derivation_eq_zero_of_kills_parameter) regularOfRegularOnParameter_holds
    (derivationCoefficientsAtPoint_of_regularOnParameter regularOfRegularOnParameter_holds) hDe2

end PadicSections.G.Mv
