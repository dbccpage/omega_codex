import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusTwist.Transfer
import Gln.AnabelianGeometry.Foundations.Curves.InseparableDescent.Main

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem frobeniusUntwist_of (hDn0 : CurveFormAuxiliaryA) (hKsE : KsE) (hRs : ResidueStatement) (hUe : CurveFormAuxiliaryB) (hTwP : TwP) (hDe : DerivationStatement) (hDe2 : DerivationStatementTwo)
    (hKa0 : KodairaSpencerStatement) (hGn : PlaceDivisorTowerClause) (hLD : PlaceDivisorFirstStatement) : Unt :=
  frobeniusUntwisting_of_parts (u1_of hDn0 hKsE hRs hDe hDe2 hKa0 hGn hLD) hUe PadicSections.G.FrobeniusPowerEquiv.frobeniusPowersSepClosed_holds
    (PadicSections.G.KodairaSpencerTransfer.kodairaSpencerVanishingTransfer_of hDn0 hDe hDe2 hKa0 hRs hKsE hLD hTwP)

end PadicSections.G.Mv
