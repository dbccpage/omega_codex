import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DerivationLifts.ReductionToExistence
import Gln.AnabelianGeometry.Foundations.Curves.DerivationLifts.LiftExistence

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem liftWithPoleAtInfinityExists_of_residueStatement (hRs : ResidueStatement) (hDe2 : DerivationStatementTwo) : LiftWithPoleAtInfinityExists := liftWithPoleAtInfinityExists_of_derivationLiftExists hRs hDe2 derivationLiftExists_holds

theorem kodairaSpencerStatement_of_residue_of_cartier (hDe2 : DerivationStatementTwo) (hRs : ResidueStatement) (hCa0 : CartierOperatorStatement) : KodairaSpencerStatement :=
  kodairaSpencerStatement_of_liftWithPoleAtInfinityExists hDe2 hRs hCa0 (liftWithPoleAtInfinityExists_of_residueStatement hRs hDe2)

end PadicSections.G.Mv
