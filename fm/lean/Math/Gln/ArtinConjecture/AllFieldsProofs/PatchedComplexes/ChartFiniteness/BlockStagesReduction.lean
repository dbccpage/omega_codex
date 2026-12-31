import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ChartFiniteness.BlockModPrimePower
import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ChartFiniteness.RankLifting
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical

namespace ArtinAllFieldsProofs.BlockStagewiseFiniteness
open CategoryTheory MonoidalCategory IsLocalRing _root_.ArtinAllFields.Cx _root_.ArtinAllFields.EF.Sh

variable {p N : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : ArtinAllFields.Fld E} (D : Num F) {S : F.Lev}
  {R : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Algebra ℤ_[p] (R j)]
  {y : Datum N (StageRingProduct R) S} {𝒜 : ℕ → Set (Pos D.K)}

theorem stage_blk_join (ok : y.Ok) (h𝒜 : 𝒜 = ⊥ ∨ 𝒜 = ⊤) {M : ℕ} (B : Blk N M D.K) (π : Tower M D.K R) (c : ℕ)
    (le : B.V ⊆ wild p _) (tw : IsTower B.V π) (sl : IsSlope p B.V (p ^ c) π) :
    ∃ (k : ℕ) (r : ℤ → ℕ), ∀ᶠ i in StageUltrafilter₃, ∀ n, ArtinAllFields.OperatorCalculus.RankAt (.id (R i.1))
      ((((p ^ c : ℕ) : R i.1) ^ k) • 𝟙 ((tot (chains D.X (D.lev S i.2) (idRel N (R i.1) (D.lev S i.2)) (𝒜 i.2))).obj ((D.charted y).obj ((D.blkWild y B).obj π) i))) n (r n) := by
  obtain ⟨e, he⟩ := blk_deg D ok h𝒜 B π c le tw sl
  obtain ⟨r, hr⟩ := he (2 * (c * e) + 1)
  refine ⟨4 * e, fun n => r (n - 1) + 2 * r n, hr.mono fun i hi n => ?_⟩
  have nil : IsNilpotent ((p : ℕ) : R i.1) := (ok.ring i.1).nil
  have key := rankAt_lift ((p : ℕ) : R i.1) nil _ (c * e) (2 * (c * e) + 1) (by omega) n (r (n - 1)) (r n)
    (by simpa [← pow_mul, Nat.cast_pow] using hi (n - 1)) (by simpa [← pow_mul, Nat.cast_pow] using hi n)
  simpa [← pow_mul, Nat.cast_pow, mul_comm, mul_left_comm, mul_assoc] using key

end ArtinAllFieldsProofs.BlockStagewiseFiniteness
