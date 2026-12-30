import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.HomologyModel.Defs
import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.PatchedLaws.EulerRelations
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.StageRingChange
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.BlockStep₂ ArtinAllFields.EF.Sh ArtinAllFields.Cx CategoryTheory IsLocalRing
open ArtinSoluble (Iwasawa IsFiniteZpModule)

variable {p n M : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} {W : Type} [CommRing W] [Algebra ℤ_[p] W] [IsCoef p W]

abbrev lc {Λ : Type} [CommRing Λ] {T : F.Lev} (l : LocallyConstant (ClassGroupModTorsion T) ℤ) : ClassGroupModTorsion T → Λ := fun g => (l g : Λ)

theorem low_euler (C : Ctx F W) {𝔯 : Rings p W} {A : Type} [CommRing A] (f : 𝔯.Λ →+* A) (B : Blk n M C.D.K)
    (δ : Fin n → C.S.H →* (StageRingProduct 𝔯.R)ˣ) (V : C.StageRepresentationFamily n M 𝔯) (pos : n ≠ 0) :
    ∃ 𝓗 : Set ((C.low f B δ).obj V ⟶ (C.low f B δ).obj V),
      (∀ a ∈ 𝓗, ∀ b ∈ 𝓗, a ≫ b = b ≫ a) ∧
      (∀ a ∈ 𝓗, ∀ T, IsDeepModulus C.S T → ∀ l : LocallyConstant (ClassGroupModTorsion T) ℤ,
        Nonempty (Homotopy (a ≫ C.katzLetterEndomorphism f B δ V (lc l)) (C.katzLetterEndomorphism f B δ V (lc l) ≫ a))) ∧
      ∀ T, IsDeepModulus C.S T → ∀ w ∉ T, IsDeepModulus C.S (T.add w) → ∀ φ : F.G, w.IsFrob F.G φ →
        ∃ (m : ℕ) (a : Fin (m + 1) → 𝓗), Nonempty (Homotopy (a 0).1 (𝟙 _)) ∧
          ∀ (l : LocallyConstant (ClassGroupModTorsion (T.add w)) ℤ) (l' : Fin (m + 1) → LocallyConstant (ClassGroupModTorsion T) ℤ),
            (∀ i g, l' i (toG _ g) = l (toG _ (g * φ ^ i.1))) →
              Nonempty (Homotopy (C.katzLetterEndomorphism f B δ V (lc l)) (∑ i, C.katzLetterEndomorphism f B δ V (lc (l' i)) ≫ (a i).1)) := PatchedLaws.low_euler C f B δ V pos

end ArtinAllFieldsProofs.StageRingChange
