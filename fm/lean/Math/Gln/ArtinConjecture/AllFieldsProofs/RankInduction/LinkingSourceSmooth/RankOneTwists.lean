import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.Linking.Defs
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.TwistSmoothness.Main
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.SourceSmoothness
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinAllFields.Gal ArtinSoluble ArtinSoluble.CA Filter IsLocalRing
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p}

theorem twists_smooth (A : D.Cls) (X : Finset D.K.Prime) : ∀ᶠ S in far A,
    SmoothAt (Algebra.ofId O (𝒰 O D.K 0)) ⊥ (ArtinAllFieldsProofs.TwoBlockLinking.twists O D S X) (maximalIdeal _) :=
  ArtinAllFieldsProofs.TwistSpaceSmoothness.smooth O A X

end ArtinAllFieldsProofs.SourceSmoothness
