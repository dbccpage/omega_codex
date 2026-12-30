import Gln.Functoriality.SmallRank.Adeles.UnitaryGroups.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.SiegelEisenstein.BruhatDecomposition
namespace UnitaryWhittaker
theorem stEis (E : Type) [Field E] [NumberField E] [NumberField.IsCMField E] (n : ℕ) (hu : UnitaryLift.Unr E) (hn : 1 ≤ n) : StEis E n :=
  tEis tH tAdmL tBasic tHecke tBruhat tLevi' base E n hu hn
end UnitaryWhittaker
