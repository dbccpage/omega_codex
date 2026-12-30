import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.VersalDeformation.Defs
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Descent.Character
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Duality.LimitFields
import Gln.ArtinConjecture.AllFieldsProofs.Selmer.ModPCharacterExtension.Main
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.DeterminantWildPart
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinAllFields.Gal IsLocalRing ArtinAllFieldsProofs.EventuallyVersal
open ArtinAllFields.EF.RankInduction₂ (WildPrime TamePrime far)

theorem ext_modp {p : ℕ} [Fact p.Prime] {D : Setting p} {S : D.K.Lev} (hS : S.L1) (hd : S.IsDeep) :
    ∀ η : (v : WildPrime D.K) → v.1.H →* Multiplicative (ZMod p), (∀ v h, IsOfFinOrder h → η v h = 1) →
      ∃ ξ : S.LevelClassGroup →* Multiplicative (ZMod p), ∀ (v : WildPrime D.K) (h : v.1.H), ξ (S.art (S.incl v.1 h)) = η v h :=
  fun η ht => ArtinAllFieldsProofs.WildClassExtensionModP.ext_modp' hS hd η ht

end ArtinAllFieldsProofs.DeterminantWildPart
