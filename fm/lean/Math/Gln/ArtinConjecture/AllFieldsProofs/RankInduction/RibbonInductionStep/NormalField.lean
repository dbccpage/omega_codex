import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.LocalError
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.NormalField.Main
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.NormalField.InertiaElement
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinAllFieldsProofs.RibbonErrorCalculus
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinSoluble ArtinSoluble.CA Gal Filter IsLocalRing

variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {𝔜 : Chain O A}
  {I : ℕ → ∀ n, ℕ → D.K.Lev → ℕ → Ideal (𝕋 O D.K n)} {V : ℕ → Ideal (𝔹 O D)} {𝔩 : Ideal (𝔹 O D)} {m : ℕ}

theorem exists_field (H : LadderSegmentFamilies 𝔜 I) (U : Uniserial 𝔩) (hV : IsLocal V 𝔩) (m0 : 0 < m)
    (hm : Always A fun a n b S => Into (I a n b S) V (𝔜.pt a n) b S m)
    {α β : ∀ v : DistinguishedWildPrimes D, Dec v.1.1 → 𝔹 O D} (hβ : ∀ v g, β v g ∉ ordinaryBlockComponent O D)
    (hE : Always A fun a n b S => ∀ v g, ErrorRationalFunction (I a n b S) V (𝔜.pt a n) b S m v g
      (blockMap O D n b (α v g)) (blockMap O D n b (β v g)))
    (reg : ∀ v g, DefAt (fun x y => y * α v g - x * β v g ∈ ordinaryBlockComponent O D) 𝔩) :
    ∃ (ν : ordinaryBlockComponent O D →ₗ[𝔹 O D] 𝔹 O D ⧸ ordinaryBlockComponent O D) (c : 𝔹 O D), c ∉ 𝔩 ∧
      (∀ x : ordinaryBlockComponent O D, x.1 ∈ blks O D ∨ x.1 = (uB O D).w → ν x = 0) ∧
      ∀ v g (x : ordinaryBlockComponent O D), x.1 = (uB O D).f v g → ∀ a, ν x = Ideal.Quotient.mk _ a → a * β v g + c * α v g ∈ ordinaryBlockComponent O D := by
  exact ArtinAllFieldsProofs.DualNumberNormalField.field_of_gamma H U hV m0 hm hβ hE reg (ArtinAllFieldsProofs.DualNumberNormalField.exists_gamma _)

end ArtinAllFieldsProofs.RibbonErrorCalculus
