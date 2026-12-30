import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.TorsionPointOrthogonality.OperatorOnRows

namespace AbsoluteGrothendieck.WeightTowerSplitting.Pt
variable (p : ℕ) [Fact p.Prime]

theorem pt_Pt : Pt_Cut p := fun A act U N T hA hA0 =>
  ⟨pt_c1 A hA hA0, pt_c2 A hA0, pt_c3 A act U N T hA0, fun _ => pt_c4 A act U N T hA0⟩

end AbsoluteGrothendieck.WeightTowerSplitting.Pt
