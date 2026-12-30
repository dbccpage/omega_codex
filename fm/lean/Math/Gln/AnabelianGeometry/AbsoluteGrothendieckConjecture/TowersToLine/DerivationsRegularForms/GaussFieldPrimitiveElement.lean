import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersToLine.DerivationsRegularForms.IntegralPrimitiveElement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZero.GaussPointClasses

namespace AbsoluteGrothendieck.TowerFormsPoints.DerivationsRegularForms
open AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.L0
noncomputable section

theorem exists_primitive_element_gaussField {p : ℕ} [Fact p.Prime] {n : ℕ} (G : AbsoluteGrothendieck.L0.GaussField₂ p n) (H0 : Subfield G.CC) (hH0 : H0 ≤ G.FF)
    (S : Finset G.CC) (hS : ∀ s ∈ S, isAlgebraicOverSubfield H0 s) :
    ∃ (x0 : G.CC) (F : Polynomial G.CC), GaussFieldAbelConverse.GenOver G.FF (Subfield.closure ((G.FF : Set G.CC) ∪ {x0})) x0 F ∧
      isAlgebraicOverSubfield H0 x0 ∧ (∀ s ∈ S, s ∈ Subfield.closure ((H0 : Set G.CC) ∪ {x0})) ∧
      x0 ∈ Subfield.closure ((H0 : Set G.CC) ∪ (S : Set G.CC)) :=
  exists_integral_primitive_element₂ G.FF p G.norm_p H0 hH0 S hS

end
end AbsoluteGrothendieck.TowerFormsPoints.DerivationsRegularForms
