import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.FamilyPseudocharacter
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.LocalRibbon.Main
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.VerticalVectors.Main
namespace ArtinAllFields.EF.RankInduction₂
open ArtinSoluble ArtinSoluble.CA Gal Filter IsLocalRing Ideal.Quotient
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {n : ℕ} {S T : D.K.Lev} {a b m : ℕ} {𝔜 : Chain O A}
  {I : ℕ → ∀ n, ℕ → D.K.Lev → ℕ → Ideal (𝕋 O D.K n)} (H : LadderSegmentFamilies 𝔜 I)
  {V : ℕ → Ideal (𝔹 O D)} (hV : IsLocal V (ordinaryBlockComponent O D)) (m0 : 0 < m) (hm : Always A fun a n b S => Into (I a n b S) V (𝔜.pt a n) b S m)
include H hV m0 hm

theorem LadderSegmentFamilies.vertical : Always A fun a n b S => ∀ Y, Y = (blk D b).locus (𝔜.pt a n) S →
    ∀ d ∈ Tan (mkₐ O Y) Y, (∀ v ∈ DistinguishedWildPrimes D, ∀ g i l, d (((uS O _ _).c v g).y i l) = 0) →
    ∀ v g α β, ErrorRationalFunction (I a n b S) V (𝔜.pt a n) b S m v g α β → mkₐ O Y β * d α = mkₐ O Y α * d β :=
  ArtinAllFieldsProofs.VerticalErrorTwist.vertical H hV m0 hm

theorem LadderSegmentFamilies.exists_local : ∃ α β : ∀ v : DistinguishedWildPrimes D, Dec v.1.1 → 𝔹 O D, (∀ v g, β v g ∉ ordinaryBlockComponent O D) ∧ Always A fun a n b S =>
    ∀ v g, ErrorRationalFunction (I a n b S) V (𝔜.pt a n) b S m v g (blockMap O D n b (α v g)) (blockMap O D n b (β v g)) :=
  ArtinAllFieldsProofs.RibbonLocalGluing.exists_local H hV m0 hm (H.vertical hV m0 hm)

end ArtinAllFields.EF.RankInduction₂
