import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Rows

namespace MumfordTateTateForms.LG.LevelRing
structure Stk : Prop where
  facts : ∀ g, AH.Facts2 g
  imm : ∀ g, AH.ProjectiveImmersionSiegel g
  red : ∀ g, ∃ C, AH.HasRed g C

end MumfordTateTateForms.LG.LevelRing
