import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.FixedFieldDefs
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ResidualFiniteness
import Gln.ArtinConjecture.AllFieldsProofs.Finiteness.NullDegreeRange.Basic
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical

namespace ArtinAllFieldsProofs.BlockStagewiseFiniteness
open CategoryTheory MonoidalCategory IsLocalRing _root_.ArtinAllFields.Cx _root_.ArtinAllFields.EF.Sh
variable {p N : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : ArtinAllFields.Fld E} (D : Num F) {S : F.Lev}
  {R : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Algebra ℤ_[p] (R j)]
  {y : Datum N (StageRingProduct R) S} {𝒜 : ℕ → Set (Pos D.K)}

theorem stage_bound {V : Tower N D.K R} (tw : IsTower (wild p D.K) V) (ok : y.Ok) (h𝒜 : 𝒜 = ⊥ ∨ 𝒜 = ⊤) :
    ∃ b k : ℕ, ∀ᶠ i in StageUltrafilter₃, ∀ n : ℤ, (b : ℤ) < |n| → ArtinAllFields.OperatorCalculus.RankAt (.id (R i.1))
      (((p : R i.1) ^ k) • 𝟙 ((tot (chains D.X (D.lev S i.2) (idRel N (R i.1) (D.lev S i.2)) (𝒜 i.2))).obj ((D.charted y).obj V i))) n 0 :=
  ArtinAllFieldsProofs.NullOutsideDegreeWindow.stage_bound D tw ok h𝒜

end ArtinAllFieldsProofs.BlockStagewiseFiniteness
