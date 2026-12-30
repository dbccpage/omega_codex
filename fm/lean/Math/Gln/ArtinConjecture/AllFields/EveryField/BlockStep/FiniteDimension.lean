import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.PatchedFunctorDefs
import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.BasicTestFiniteness.StagesToProduct
import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.BasicTestFiniteness.StageFiniteness
noncomputable section
namespace ArtinAllFields.EF.BlockStep₂
open CategoryTheory _root_.ArtinAllFields.Cx Sh IsLocalRing
open ArtinSoluble (Iwasawa IsFiniteZpModule)
variable {p n M N : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} {W A : Type} [CommRing W] [Algebra ℤ_[p] W] [IsCoef p W] [CommRing A]
  (C : Ctx F W) {𝔯 : Rings p W} {k : Type} [Field k] (f : 𝔯.Λ →+* k) {B : Blk n M C.D.K} (𝔫 : NeatLevel p B)

theorem Ctx.finite_basic (pos : n ≠ 0) (ch : (p : k) = 0) {y : Datum n (StageRingProduct 𝔯.R) C.S} (ok : y.Ok) (nb : y.Numbered) (disc : f (𝔯.x y.disc) ≠ 0) : ∃ r : ℤ →₀ ℕ, ∀ j,
    ArtinAllFields.OperatorCalculus.RankAt (f.comp 𝔯.x) (𝟙 (ArtinAllFields.OperatorCalculus.pi fun i : StageIndex₂ => (lowChainFunctor C.D.X (C.D.lev C.S i.2) B (C.D.stageCharacter₂ y i)).obj (𝔫.basic (𝔯.R i.1) (C.D.lev C.S i.2) (𝔯.R i.1)))) j (r j) := by
  obtain ⟨𝔞, d, fg, le, hd, r, hr⟩ := ArtinAllFieldsProofs.BasicTestFiniteness.finite_stage C f 𝔫 pos ch ok nb disc
  exact ⟨r, ArtinAllFieldsProofs.BasicTestFiniteness.rankAt_one_pi_ae 𝔯.lim f _ d (isUnit_iff_ne_zero.2 hd) fg le (r := ⇑r) hr⟩

end ArtinAllFields.EF.BlockStep₂
