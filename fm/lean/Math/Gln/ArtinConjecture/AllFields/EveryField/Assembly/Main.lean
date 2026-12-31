import Gln.ArtinConjecture.AllFields.EveryField.Assembly.ArtinTheorems
import Gln.ArtinConjecture.AllFields.EveryField.Assembly.InductionToRationals
import Gln.ArtinConjecture.AllFields.EveryField.Assembly.VaryingPrime
namespace ArtinAllFields.EF.Top

theorem main (P : Proportion) : EF.Head :=
  let ⟨_, _, _, L⟩ := closed.main.llc.2.2.1
  head closed (Vary.main closed.base closed.main closed.ops L unramifiedParameterMatch_holds a01 P)

end ArtinAllFields.EF.Top
