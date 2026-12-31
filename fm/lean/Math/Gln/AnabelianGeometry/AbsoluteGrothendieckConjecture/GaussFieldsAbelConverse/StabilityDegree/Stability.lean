import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.StabilityStatements

noncomputable section

namespace AbsoluteGrothendieck.GaussFieldAbelConverse.StabilityDegree

open AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.CyclicTowerValuations AbsoluteGrothendieck.GaussFieldAbelConverse

theorem gaussFieldStable_of_degreeBound (hK : KrasnerGenerator) (hD : DegreeLowerBound) (hO : OrthonormalBasisOfIndependentResidues) : GaussFieldStable := by
  intro p _ CC _ _ _ _ _ S
  intro E E' T hFE hEE' hT hcl
  obtain ⟨x, F, hP, hE'⟩ := hK p CC S E' T (hFE.trans hEE') hT hcl
  obtain ⟨b, hbm, hbR⟩ := hD p CC S x F hP
  obtain ⟨hb1, hspan⟩ := hO p CC S x F hP b hbm hbR
  have h0 : S.FF0 ≤ S.FF := by
    rw [S.FF_eq]; exact fun t ht => Subfield.subset_closure (Or.inl ht)
  refine ⟨F.natDegree, b, fun i => ⟨?_, hb1 i⟩, fun z hz => ?_⟩
  · rw [hE']; exact hbm i
  · rw [hE'] at hz
    obtain ⟨a, ha, rfl⟩ := hspan z hz
    exact ⟨a, fun i => ⟨hFE (h0 (ha i).1), (ha i).2⟩, rfl⟩

end AbsoluteGrothendieck.GaussFieldAbelConverse.StabilityDegree

end
