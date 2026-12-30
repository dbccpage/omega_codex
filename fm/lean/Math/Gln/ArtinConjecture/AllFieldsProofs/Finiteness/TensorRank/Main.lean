import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ChartFiniteness.EilenbergWattsPresentation
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ChainsExact
import Gln.ArtinConjecture.AllFieldsProofs.Finiteness.TensorRank.GroupRingRank
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical

namespace ArtinAllFieldsProofs.GroupRingTensorRank
open CategoryTheory MonoidalCategory IsLocalRing TensorProduct _root_.ArtinAllFields.Cx _root_.ArtinAllFields.EF.Sh ArtinAllFieldsProofs.BlockStagewiseFiniteness

variable {p N : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : ArtinAllFields.Fld E} (D : Num F) {S : F.Lev}
  {R : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Algebra ℤ_[p] (R j)]
  {y : Datum N (StageRingProduct R) S} {𝒜 : ℕ → Set (Pos D.K)}

theorem tensor_rank (ok : y.Ok) (h𝒜 : 𝒜 = ⊥ ∨ 𝒜 = ⊤) {M : ℕ} (B : Blk N M D.K) (le : B.V ⊆ wild p _)
    {J : Subgroup (GA D.K M)} (hJ : IsCompactOpenSubgroupAt B.V J) : ∀ᶠ i in StageUltrafilter₃, ∀ (H : Subgroup J) [H.Normal], IsOpen (H : Set J) →
    ∀ g : ℤ → ℕ, GrpRank (permutationChainComplex D y 𝒜 B J H i) (permAct D y 𝒜 B J H i) g →
    ∀ (W W' : Rep.{0} (R i.1) J) (κ : W ⟶ W'), (∀ x ∈ H, W.ρ x = 1 ∧ W'.ρ x = 1) →
    ∀ (r b : ℕ) (s : W →ₗ[R i.1] Fin r → R i.1) (t : (Fin r → R i.1) →ₗ[R i.1] W') (e : W →ₗ[R i.1] W'),
      κ.hom.toLinearMap = t ∘ₗ s + p ^ b • e →
      ∀ m, ArtinAllFields.OperatorCalculus.RankAt (quotientSpanPowMk (R i.1) (p : R i.1) b) ((blkFun D y 𝒜 B i).map ((compactInductionFunctor (R i.1) B.V J).map κ)) m (r * g m) := by
  filter_upwards [blk_pres D ok h𝒜 B le hJ] with i hi H _ hH g hg W W' κ hW r b s t e hκ m
  have : (compactInductionFunctor (R i.1) B.V J ⋙ blkFun D y 𝒜 B i).Additive := by unfold blkFun; infer_instance
  have : (compactInductionFunctor (R i.1) B.V J ⋙ blkFun D y 𝒜 B i).Linear (R i.1) := by unfold blkFun; infer_instance
  have hY : permutationChainComplex D y 𝒜 B J H i = (blkFun D y 𝒜 B i).obj ((compactInductionFunctor (R i.1) B.V J).obj (Rep.ofMulAction (R i.1) J (J ⧸ H))) := by
    unfold permutationChainComplex; congr 1
  have hA : ∀ q, HEq (permAct D y 𝒜 B J H i q) ((blkFun D y 𝒜 B i).map ((compactInductionFunctor (R i.1) B.V J).map (rmul (R i.1) H q))) := by
    intro q; unfold permAct permutationChainComplex; congr 1
  exact rankAt_of_pres₃ (compactInductionFunctor (R i.1) B.V J) (blkFun D y 𝒜 B i) _ _ hY hA g hg W W' κ hW p r b s t e hκ m
    (fun k φ hφ Ψ hΨ => hi H hH W (fun x hx => (hW x hx).1) φ hφ k Ψ hΨ)

end ArtinAllFieldsProofs.GroupRingTensorRank
