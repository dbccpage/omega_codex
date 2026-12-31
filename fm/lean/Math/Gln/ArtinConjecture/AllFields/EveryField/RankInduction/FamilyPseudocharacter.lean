import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.RibbonFirstRelation.Main
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.RibbonRelations.Main
namespace ArtinAllFields.EF.RankInduction₂
open ArtinSoluble ArtinSoluble.CA Gal Filter IsLocalRing Ideal.Quotient
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {n : ℕ} {S T : D.K.Lev} {a b m : ℕ} {𝔜 : Chain O A}
  {I : ℕ → ∀ n, ℕ → D.K.Lev → ℕ → Ideal (𝕋 O D.K n)} (H : LadderSegmentFamilies 𝔜 I)
include H

theorem LadderSegmentFamilies.rel₁_le (m) : Always A fun a n b S => rel₁ O D n S ≤ I a n b S m := ArtinAllFieldsProofs.RibbonJetWeight.rel₁_le H m

theorem LadderSegmentFamilies.rels_le (m) : Always A fun a n b S => rels O D n S ≤ I a n b S m :=
  ArtinAllFieldsProofs.RibbonRelationsTwist.rels_le H (fun m => H.rel₁_le m) m

end ArtinAllFields.EF.RankInduction₂
