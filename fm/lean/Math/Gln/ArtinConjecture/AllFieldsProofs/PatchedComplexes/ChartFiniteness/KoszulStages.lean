import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.FixedFieldDefs
import Gln.ArtinConjecture.AllFieldsProofs.Finiteness.IteratedConeRank.Cones
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical

namespace ArtinAllFieldsProofs.BlockStagewiseFiniteness
open CategoryTheory MonoidalCategory IsLocalRing _root_.ArtinAllFields.Cx _root_.ArtinAllFields.EF.Sh
variable {p N : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : ArtinAllFields.Fld E} (D : Num F) {S : F.Lev}
  {R : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Algebra ℤ_[p] (R j)]
  {y : Datum N (StageRingProduct R) S} {𝒜 : ℕ → Set (Pos D.K)}

theorem stage_sharp_of_charted {V : Tower N D.K R} (u : StageRingProduct R) (k : ℕ) (r : ℤ → ℕ)
    (h : ∀ᶠ i in StageUltrafilter₃, ∀ n, ArtinAllFields.OperatorCalculus.RankAt (.id (R i.1)) ((u i ^ k) • 𝟙 ((tot (chains D.X (D.lev S i.2) (idRel N (R i.1) (D.lev S i.2)) (𝒜 i.2))).obj ((D.charted y).obj V i))) n (r n)) :
    ∃ k' c m : ℕ, ∀ᶠ i in StageUltrafilter₃, ∀ n, ArtinAllFields.OperatorCalculus.RankAt (.id (R i.1)) ((u i ^ k') • 𝟙 ((tot (chains D.X (D.lev S i.2) (idRel N (R i.1) (D.lev S i.2)) (𝒜 i.2))).obj ((D.sharp y).obj V i))) n
      (c * ∑ j ∈ Finset.Icc (n - m) (n + m), r j) := by
  obtain ⟨k', c, m, hk⟩ := ArtinAllFieldsProofs.IteratedConeRank.rankAt_cones (P := StageUltrafilter₃)
    (fun i => chains D.X (D.lev S i.2) (idRel N (R i.1) (D.lev S i.2)) (𝒜 i.2))
    (fun i => (Kos.ofNat (D.symAt y i) (D.symAt_comm y i) (fun a => y.s a.1 a.2 i)).obj (V i))
    u k r h Finset.univ.toList
  exact ⟨k', c, m, hk⟩

end ArtinAllFieldsProofs.BlockStagewiseFiniteness
