import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.HomologyModel.RepresentationExistence
import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.Letters
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.StageRingChange
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.BlockStep₂ ArtinAllFields.EF.Sh ArtinAllFields.Cx CategoryTheory IsLocalRing
open ArtinSoluble (Iwasawa IsFiniteZpModule)

variable {p n M : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} {W : Type} [CommRing W] [Algebra ℤ_[p] W] [IsCoef p W]
  (C : Ctx F W) {𝔯' : Rings p W} {k : Type} [Field k] (f' : 𝔯'.Λ →+* k) {B : Blk n M C.D.K} (𝔫 : NeatLevel p B)

theorem exists_rep (pos : n ≠ 0) (ch : (p : k) = 0) {y : Datum n (StageRingProduct 𝔯'.R) C.S} (ok : y.Ok) (nb : y.Numbered) (disc : f' (𝔯'.x y.disc) ≠ 0) :
    ∃ (h : ℕ) (Z : ZetaOperators h F 𝔯'.Λ) (c : StageRingProduct 𝔯'.R), f' (𝔯'.x c) ≠ 0 ∧ IsRepSt C f' 𝔫 y Z c :=
  exists_rep_join C f' 𝔫 pos ch ok nb disc

end ArtinAllFieldsProofs.StageRingChange
