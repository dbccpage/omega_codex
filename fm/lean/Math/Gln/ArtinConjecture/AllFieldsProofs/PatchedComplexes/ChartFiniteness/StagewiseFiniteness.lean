import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ChartFiniteness
import Gln.ArtinConjecture.AllFieldsProofs.Finiteness.FiniteLevelForms.Basic
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical

namespace ArtinAllFieldsProofs.BlockStagewiseFiniteness
open CategoryTheory MonoidalCategory _root_.ArtinAllFields.Cx _root_.ArtinAllFields.EF.Sh
variable {p N : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : ArtinAllFields.Fld E} (D : Num F) {S : F.Lev}
  {R : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Algebra ℤ_[p] (R j)]
  {y : Datum N (StageRingProduct R) S} {u : ℕ} {V : Tower N D.K R} {𝒜 : ℕ → Set (Pos D.K)}

theorem betti_stage_charted (h : D.IsFin y u V) (ok : y.Ok) (h𝒜 : 𝒜 = ⊥ ∨ 𝒜 = ⊤) :
    ∃ (k : ℕ) (r : ℤ → ℕ), ∀ᶠ i in StageUltrafilter₃, ∀ n, ArtinAllFields.OperatorCalculus.RankAt (.id (R i.1))
      (((u : R i.1) ^ k) • 𝟙 ((tot (chains D.X (D.lev S i.2) (idRel N (R i.1) (D.lev S i.2)) (𝒜 i.2))).obj
        ((D.charted y).obj V i))) n (r n) := by
  cases h with
  | ord =>
    obtain ⟨r, hr⟩ := stage_ord D ok h𝒜
    exact ⟨0, r, hr.mono fun i hi n => by simpa using hi n⟩
  | blk B π c le tw sl => exact stage_blk D ok h𝒜 B π c le tw sl

theorem betti_stage (h : D.IsFin y u V) (ok : y.Ok) (h𝒜 : 𝒜 = ⊥ ∨ 𝒜 = ⊤) :
    ∃ (k : ℕ) (r : ℤ → ℕ), ∀ᶠ i in StageUltrafilter₃, ∀ n, ArtinAllFields.OperatorCalculus.RankAt (.id (R i.1))
      (((u : R i.1) ^ k) • 𝟙 ((tot (chains D.X (D.lev S i.2) (idRel N (R i.1) (D.lev S i.2)) (𝒜 i.2))).obj
        ((D.sharp y).obj V i))) n (r n) := by
  obtain ⟨k, r, hr⟩ := betti_stage_charted D h ok h𝒜
  obtain ⟨k', c, m, h'⟩ := stage_sharp_of_charted D (y := y) (𝒜 := 𝒜) (V := V) (fun i => (u : R i.1)) k r hr
  exact ⟨k', _, h'⟩

end ArtinAllFieldsProofs.BlockStagewiseFiniteness
