import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerTransfer.DefsKey

noncomputable section

namespace PadicSections
namespace G

open B

namespace KummerCharacterModPrime

def up (l : ℕ) : Multiplicative (ZMod l) →* Multiplicative (ZMod (l ^ 1)) :=
  AddMonoidHom.toMultiplicative (ZMod.ringEquivCongr (pow_one l).symm).toAddMonoidHom

def down (l : ℕ) : Multiplicative (ZMod (l ^ 1)) →* Multiplicative (ZMod l) :=
  AddMonoidHom.toMultiplicative (ZMod.ringEquivCongr (pow_one l)).toAddMonoidHom

theorem up_val (l : ℕ) (x : Multiplicative (ZMod l)) :
    (Multiplicative.toAdd (up l x)).val = (Multiplicative.toAdd x).val :=
  ZMod.ringEquivCongr_val _ _

theorem up_down (l : ℕ) (x : Multiplicative (ZMod (l ^ 1))) : up l (down l x) = x := by
  show Multiplicative.ofAdd ((ZMod.ringEquivCongr (pow_one l).symm)
    ((ZMod.ringEquivCongr (pow_one l)) (Multiplicative.toAdd x))) = x
  rw [← ZMod.ringEquivCongr_symm (pow_one l), RingEquiv.symm_apply_apply]
  rfl

theorem down_up (l : ℕ) (x : Multiplicative (ZMod l)) : down l (up l x) = x := by
  show Multiplicative.ofAdd ((ZMod.ringEquivCongr (pow_one l))
    ((ZMod.ringEquivCongr (pow_one l).symm) (Multiplicative.toAdd x))) = x
  rw [show ZMod.ringEquivCongr (pow_one l) = (ZMod.ringEquivCongr (pow_one l).symm).symm from by
    rw [ZMod.ringEquivCongr_symm], RingEquiv.symm_apply_apply]
  rfl

end KummerCharacterModPrime

end G
end PadicSections

end
