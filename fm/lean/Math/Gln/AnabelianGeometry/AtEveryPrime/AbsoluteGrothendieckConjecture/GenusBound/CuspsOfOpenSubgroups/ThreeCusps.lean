import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusBound.CuspsOfOpenSubgroups.ThreeCusps
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GenusBound.CuspsOfOpenSubgroups.ThreeCuspsExistence

namespace AbsoluteGrothendieck.W83.CuspsOfOpenSubgroups₂
open AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.L1 AbsoluteGrothendieck.TowerFormsPoints

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem t3_main_atEveryPrime (h : InAtEveryPrime p) : T3_Cut_atEveryPrime p := fun X => ⟨t3_exists_atEveryPrime X, fun V hV h3 =>
  ⟨three_le_card_cusps_atEveryPrime h.w X V hV h3, fun V' hV' => t3_mono_atEveryPrime X V V' hV' h3, fun N c t hD => t3_card_atEveryPrime X V h3 N c t hD⟩⟩

end

end AbsoluteGrothendieck.W83.CuspsOfOpenSubgroups₂
