import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ChartFiniteness.BlockDefs
import Gln.ArtinConjecture.AllFieldsProofs.Finiteness.BlockPresentation.BlockFunctor
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical

namespace ArtinAllFieldsProofs.BlockStagewiseFiniteness
open CategoryTheory MonoidalCategory IsLocalRing _root_.ArtinAllFields.Cx _root_.ArtinAllFields.EF.Sh
open scoped TensorProduct

variable {p N : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : ArtinAllFields.Fld E} (D : Num F) {S : F.Lev}
  {R : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Algebra ℤ_[p] (R j)]
  {y : Datum N (StageRingProduct R) S} {𝒜 : ℕ → Set (Pos D.K)}

theorem blk_pres (ok : y.Ok) (h𝒜 : 𝒜 = ⊥ ∨ 𝒜 = ⊤) {M : ℕ} (B : Blk N M D.K) (le : B.V ⊆ wild p _)
    {J : Subgroup (GA D.K M)} (hJ : IsCompactOpenSubgroupAt B.V J) : ∀ᶠ i in StageUltrafilter₃, ∀ (H : Subgroup J) [H.Normal], IsOpen (H : Set J) →
    ∀ (W : Rep.{0} (R i.1) J), (∀ x ∈ H, W.ρ x = 1) →
    ∀ φ : W → (Rep.ofMulAction (R i.1) J (J ⧸ H) ⟶ W),
      (∀ w q c, (φ w).hom (MonoidAlgebra.single q c) = c • W.ρ (Quotient.out q) w) →
    ∀ (m : ℤ) (Ψ : ((blkFun D y 𝒜 B i).obj ((compactInductionFunctor (R i.1) B.V J).obj (Rep.ofMulAction (R i.1) J (J ⧸ H)))).X m ⊗[R i.1] W
        →ₗ[R i.1] ((blkFun D y 𝒜 B i).obj ((compactInductionFunctor (R i.1) B.V J).obj W)).X m),
      (∀ (x : ((blkFun D y 𝒜 B i).obj ((compactInductionFunctor (R i.1) B.V J).obj (Rep.ofMulAction (R i.1) J (J ⧸ H)))).X m) (w : W),
        Ψ (x ⊗ₜ w) = (((blkFun D y 𝒜 B i).map ((compactInductionFunctor (R i.1) B.V J).map (φ w))).f m).hom x) →
      Function.Surjective Ψ ∧ LinearMap.ker Ψ ≤ Submodule.span (R i.1) {z | ∃ (q : J ⧸ H)
        (x : ((blkFun D y 𝒜 B i).obj ((compactInductionFunctor (R i.1) B.V J).obj (Rep.ofMulAction (R i.1) J (J ⧸ H)))).X m) (w : W),
        z = (((blkFun D y 𝒜 B i).map ((compactInductionFunctor (R i.1) B.V J).map (rmul (R i.1) H q))).f m).hom x ⊗ₜ w
          - x ⊗ₜ W.ρ (Quotient.out q) w} := by
  filter_upwards [ChartFlagComparison.isMod_chart D ok] with i hch
  intro H _ hH W hW φ hφ m Ψ hΨ
  exact ArtinAllFieldsProofs.ExactFunctorPresentation.pres_at D ok B le hJ i (by rcases h𝒜 with h | h <;> simp [h]) hch H hH W hW φ hφ m Ψ hΨ

end ArtinAllFieldsProofs.BlockStagewiseFiniteness
