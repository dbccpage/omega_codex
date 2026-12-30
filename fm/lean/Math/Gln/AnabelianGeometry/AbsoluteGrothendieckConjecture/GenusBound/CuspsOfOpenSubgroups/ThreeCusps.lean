import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusBound.CuspsOfOpenSubgroups.ThreeCuspsExistence

namespace AbsoluteGrothendieck.W83.CuspsOfOpenSubgroups₂
open AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.L1 AbsoluteGrothendieck.TowerFormsPoints
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem t3_main (h : In p) : T3_Cut p := fun X => ⟨t3_exists X, fun V hV h3 =>
  ⟨three_le_card_cusps h.w X V hV h3, fun V' hV' => t3_mono X V V' hV' h3, fun N c t hD => t3_card X V h3 N c t hD⟩⟩

end
end AbsoluteGrothendieck.W83.CuspsOfOpenSubgroups₂
