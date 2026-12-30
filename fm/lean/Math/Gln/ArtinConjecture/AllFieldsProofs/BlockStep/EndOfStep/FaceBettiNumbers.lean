import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Kunneth
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.DiscComplexOpenFace
open CategoryTheory Limits ArtinAllFields.Cx ArtinAllFields.EF.Sh
variable {p M n n' : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : ArtinAllFields.Fld E} (D : Num F) {S : F.Lev} {A : Type} [CommRing A]
  {R : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Algebra ℤ_[p] (R j)] [IsLocalRing A] [IsNoetherianRing A] {x : StageRingProduct R →+* A}

theorem face_betti (l : ArtinAllFields.Pat.IsLim StageUltrafilter₃ x) [NeZero n] [NeZero n'] {y : Datum (n + n') (StageRingProduct R) S} {y₁ : Datum n (StageRingProduct R) S} {y₂ : Datum n' (StageRingProduct R) S}
    (ok : y.Ok) (ok₁ : y₁.Ok) (ok₂ : y₂.Ok) (δ : y.δ = Fin.append y₁.δ y₂.δ) (nb₁ : y₁.Numbered) (nb₂ : y₂.Numbered) (b : Bool)
    {B : Blk (n + n') M D.K} (le : B.V ⊆ wild p _) {π : Tower M D.K R} (h : IsTower B.V π) {c : ℕ} (sl : IsSlope p B.V (p ^ c) π)
    {B' : Blk n M D.K} (hV : B.V = B'.V) (ho : ∀ v ∈ B.V, B.o v = B'.o v) :
    ∃ r, Betti ((p : A) * x y.disc) (kernel ((patchRes _ _ x _ (D.faces_mono (Set.empty_subset {b}))).app π :
      (D.bcx x (D.faces n n' S {b}) y B).obj π ⟶ (D.bcx x (D.faces n n' S ∅) y B).obj π)) r := by
  obtain ⟨e, k⟩ := D.face_left' l ok ok₁ ok₂ δ nb₁ nb₂ b le h sl hV ho
  exact k.betti

end ArtinAllFieldsProofs.DiscComplexOpenFace
