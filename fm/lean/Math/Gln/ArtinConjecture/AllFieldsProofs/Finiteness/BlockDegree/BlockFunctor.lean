import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ChartFiniteness.BlockDefs
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.TotalComplexRank
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.TotalComplexLimit
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical

namespace ArtinAllFieldsProofs.BlockFunctorDegree
open CategoryTheory MonoidalCategory IsLocalRing _root_.ArtinAllFields.Cx _root_.ArtinAllFields.EF.Sh _root_.ArtinAllFieldsProofs.BlockStagewiseFiniteness

variable {p N : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : ArtinAllFields.Fld E} (D : Num F) {S : F.Lev}
  {R : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Algebra ℤ_[p] (R j)]
  (y : Datum N (StageRingProduct R) S) (𝒜 : ℕ → Set (Pos D.K)) {M : ℕ} (B : Blk N M D.K)

instance blkFun_additive (i : StageIndex₂) : (blkFun D y 𝒜 B i).Additive := by unfold blkFun; infer_instance

instance blkFun_linear (i : StageIndex₂) : (blkFun D y 𝒜 B i).Linear (R i.1) := by unfold blkFun; infer_instance

theorem stage_rank (π : Tower M D.K R) (i : StageIndex₂) {b₀ : ℕ} (hz : Within b₀ (π i)) (u b r : ℕ) (n : ℤ)
    (h : ∀ a : ℤ, a.natAbs ≤ b₀ → ∃ (κ : (π i).X a ⟶ (π i).X a) (α : (π i).X a ⟶ (π i).X (a - 1))
      (β : (π i).X (a + 1) ⟶ (π i).X a), u • 𝟙 ((π i).X a) = κ + α ≫ (π i).d (a - 1) a + (π i).d a (a + 1) ≫ β ∧
        ArtinAllFields.OperatorCalculus.RankAt (quotientSpanPowMk (R i.1) (p : R i.1) b) ((blkFun D y 𝒜 B i).map κ) (n - a) r) :
    ArtinAllFields.OperatorCalculus.RankAt (quotientSpanPowMk (R i.1) (p : R i.1) b)
      (((u : R i.1) ^ (2 * (2 * b₀ + 1))) • 𝟙 ((tot (chains D.X (D.lev S i.2) (idRel N (R i.1) (D.lev S i.2)) (𝒜 i.2))).obj
        ((D.charted y).obj ((D.blkWild y B).obj π) i))) n ((2 * b₀ + 1) * (r + r)) := by
  have key := rankAt_tot_smul (blkFun D y 𝒜 B i) (x := quotientSpanPowMk (R i.1) (p : R i.1) b) hz (u : R i.1) (r := r) (n := n)
    fun a ha => by
      obtain ⟨κ, α, β, e, hr⟩ := h a ha
      exact ⟨κ, α, β, by rw [Nat.cast_smul_eq_nsmul]; exact e, hr⟩
  rw [← pow_two, ← pow_mul] at key
  exact key

end ArtinAllFieldsProofs.BlockFunctorDegree
