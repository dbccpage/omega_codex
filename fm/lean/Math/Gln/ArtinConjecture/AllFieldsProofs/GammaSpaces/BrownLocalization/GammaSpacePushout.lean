import Gln.ArtinConjecture.AllFields.GammaSpaces.StableHomology.Properties
import Gln.ArtinConjecture.AllFieldsProofs.GammaSpaces.BrownLocalization.EqualityInLocalization
set_option autoImplicit false
set_option maxSynthPendingDepth 3

open CategoryTheory Limits

namespace ArtinAllFieldsProofs.BrownLocalizationEquality

lemma weakEquiv_of_isPushout (p : ℕ) (I : Type) [SmallCategory I] {A B X E : I ⥤ ArtinAllFields.GammaSpaceModel.GSp}
    {f : A ⟶ B} {g : A ⟶ X} {u : B ⟶ E} {v : X ⟶ E}
    (sq : IsPushout f g u v) (hf : Mono f) (hw : ArtinAllFields.GammaSpaceModel.stableHomologyEquivalences p I f) : ArtinAllFields.GammaSpaceModel.stableHomologyEquivalences p I v := by
  intro a
  have sqa := sq.map ((evaluation I ArtinAllFields.GammaSpaceModel.GSp).obj a)
  have : Mono (((evaluation I ArtinAllFields.GammaSpaceModel.GSp).obj a).map f) := Functor.map_mono _ f
  exact ((ArtinAllFields.GammaSpaceModel.isEqv_pushout (ZMod p) sqa).1).1 (hw a)

end ArtinAllFieldsProofs.BrownLocalizationEquality
