import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ChartFiniteness.BlockModel
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.TotalComplexRank
import Gln.ArtinConjecture.AllFieldsProofs.Finiteness.BlockDegree.BlockFunctor
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical

namespace ArtinAllFieldsProofs.BlockStagewiseFiniteness
open CategoryTheory MonoidalCategory IsLocalRing _root_.ArtinAllFields.Cx _root_.ArtinAllFields.EF.Sh

variable {p N : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : ArtinAllFields.Fld E} (D : Num F) {S : F.Lev}
  {R : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Algebra ℤ_[p] (R j)]
  {y : Datum N (StageRingProduct R) S} {𝒜 : ℕ → Set (Pos D.K)}

theorem blk_deg (ok : y.Ok) (h𝒜 : 𝒜 = ⊥ ∨ 𝒜 = ⊤) {M : ℕ} (B : Blk N M D.K) (π : Tower M D.K R) (c : ℕ)
    (le : B.V ⊆ wild p _) (tw : IsTower B.V π) (sl : IsSlope p B.V (p ^ c) π) :
    ∃ e : ℕ, ∀ b : ℕ, ∃ r : ℤ → ℕ, ∀ᶠ i in StageUltrafilter₃, ∀ n, ArtinAllFields.OperatorCalculus.RankAt (quotientSpanPowMk (R i.1) (p : R i.1) b)
      ((((p ^ c : ℕ) : R i.1) ^ e) • 𝟙 ((tot (chains D.X (D.lev S i.2) (idRel N (R i.1) (D.lev S i.2)) (𝒜 i.2))).obj
        ((D.charted y).obj ((D.blkWild y B).obj π) i))) n (r n) := by
  obtain ⟨b₀, hb₀⟩ := tw.within
  choose J hJ hs using sl
  choose r hr using hs
  choose g hg using fun a : ℤ => blk_model D (y := y) ok h𝒜 B le (J a) (hJ a)
  refine ⟨2 * (2 * b₀ + 1), fun b => ⟨fun n => (2 * b₀ + 1) *
    (∑ a ∈ Finset.Icc (-(b₀ : ℤ)) b₀, r a b * g a (n - a) + ∑ a ∈ Finset.Icc (-(b₀ : ℤ)) b₀, r a b * g a (n - a)), ?_⟩⟩
  filter_upwards [(Finset.Icc (-(b₀ : ℤ)) b₀).eventually_all.2 fun a _ => hg a] with i hi n
  refine ArtinAllFieldsProofs.BlockFunctorDegree.stage_rank D y 𝒜 B π i (hb₀ i) (p ^ c) b _ n fun a ha => ?_
  have mem : a ∈ Finset.Icc (-(b₀ : ℤ)) b₀ := Finset.mem_Icc.2 (by omega)
  obtain ⟨W, W', κ, hW, ⟨s, t, ε, hκ⟩, f, h, α, β, e⟩ := hr a b i
  refine ⟨_, α, β, e, ?_⟩
  have h1 := hi a mem W W' κ hW (r a b) b s t ε hκ (n - a)
  have h2 := ((h1.postcomp ((blkFun D y 𝒜 B i).map h)).precomp ((blkFun D y 𝒜 B i).map f)).mono
    (Finset.single_le_sum (f := fun a => r a b * g a (n - a)) (fun _ _ => Nat.zero_le _) mem)
  rw [← (blkFun D y 𝒜 B i).map_comp, ← (blkFun D y 𝒜 B i).map_comp] at h2
  exact h2

end ArtinAllFieldsProofs.BlockStagewiseFiniteness
