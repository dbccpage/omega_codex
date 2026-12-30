import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.HiggsField.Bound

namespace AbsoluteGrothendieck.PointsSpecialisationsForms.X2
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.GaussFields.HyodoTheorem Polynomial
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem x2_L0 (hG : GaussFieldCocycleHypotheses p) {g : ℕ} (G : GaussField₂ p g) (L : Subfield G.CC) (x : G.CC) (F : Polynomial G.CC)
    (hL : GaussFieldAbelConverse.GenOver G.FF L x F) (D : Fin g → G.CC → G.CC) (hD : isLogDerivations (G.ext hL) D) :
    ∀ l, ∀ a ∈ L, ‖D l a‖ ≤ (p : ℝ) ^ (9 * ((F.natDegree : ℝ) - 1)) * ‖a‖ := fun l a ha =>
  AbsoluteGrothendieck.GaussFieldAbelConverse.HiggsFieldBound.et_D_bound hG.d (G.ext hL) hD l ha

end
end AbsoluteGrothendieck.PointsSpecialisationsForms.X2
