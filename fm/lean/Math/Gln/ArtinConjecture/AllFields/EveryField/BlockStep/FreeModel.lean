import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.PatchedLaws.Multiplicities
import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.HomologyModel.Existence
import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.HomologyModel.Patching
import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.HomologyModel.EulerRelations
import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.HomologyModel.Mirror
noncomputable section
namespace ArtinAllFields.EF.BlockStep₂
open CategoryTheory _root_.ArtinAllFields.Cx Sh IsLocalRing
open ArtinSoluble (Iwasawa IsFiniteZpModule)
variable {p n M N : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} {W A : Type} [CommRing W] [Algebra ℤ_[p] W] [IsCoef p W] [CommRing A]
  (C : Ctx F W) {𝔯' : Rings p W} {k : Type} [Field k] (f' : 𝔯'.Λ →+* k) {B : Blk n M C.D.K} (𝔫 : NeatLevel p B)

theorem Ctx.exists_model (pos : n ≠ 0) (ch : (p : k) = 0) {y : Datum n (StageRingProduct 𝔯'.R) C.S} (ok : y.Ok) (nb : y.Numbered) (disc : f' (𝔯'.x y.disc) ≠ 0) :
    ∃ (h : ℕ) (Z : ZetaOperators h F 𝔯'.Λ) (c : k), c ≠ 0 ∧ IsFibre C.S Z f' ∧
      ∀ (𝔯 : Rings p W) (φ : 𝔯'.Hom 𝔯) (A O : Type) [CommRing A] [CommRing O] (f : 𝔯.Λ →+* A) (π : A →+* O) [IsLocalHom π] (j : k →+* O), (∀ a, π (f (φ.f a)) = j (f' a)) →
        C.Faithful f (y.map φ.sq).δ 𝔫 π fun ν => j c • (Z ν.T).map fun μ => π (f (CyclicPatchedModules.integ (Iwasawa.mapCoeff _ φ.f μ) ν.l)) := by
  obtain ⟨h, Z, c, hc, st⟩ := ArtinAllFieldsProofs.StageRingChange.exists_rep C f' 𝔫 pos ch ok nb disc
  have rep := st.isRep C f' 𝔫
  exact ⟨h, Z, (f' (𝔯'.x c))⁻¹, inv_ne_zero hc, ⟨ArtinAllFieldsProofs.StageRingChange.euler C f' 𝔫 pos ch ok nb disc hc rep, ArtinAllFieldsProofs.StageRingChange.mirror C f' 𝔫 pos ch ok nb disc hc rep⟩,
    fun _ φ _ _ _ _ f π _ => PatchedLaws.faithful C f' 𝔫 ok hc st φ f π⟩

end ArtinAllFields.EF.BlockStep₂
