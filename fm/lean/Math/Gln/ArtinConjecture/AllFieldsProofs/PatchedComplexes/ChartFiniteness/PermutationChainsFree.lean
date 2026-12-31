import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ChartFiniteness.BlockDefs
import Gln.ArtinConjecture.AllFieldsProofs.Finiteness.PermutationModuleFree.ChainSlice
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical

namespace ArtinAllFieldsProofs.BlockStagewiseFiniteness
open CategoryTheory MonoidalCategory IsLocalRing _root_.ArtinAllFields.Cx _root_.ArtinAllFields.EF.Sh

variable {p N : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : ArtinAllFields.Fld E} (D : Num F) {S : F.Lev}
  {R : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Algebra ℤ_[p] (R j)]
  {y : Datum N (StageRingProduct R) S} {𝒜 : ℕ → Set (Pos D.K)}

theorem perm_free (ok : y.Ok) (h𝒜 : 𝒜 = ⊥ ∨ 𝒜 = ⊤) {M : ℕ} (B : Blk N M D.K) (le : B.V ⊆ wild p _)
    {J : Subgroup (GA D.K M)} (hJ : IsCompactOpenSubgroupAt B.V J) (pp : IsProP p J) : ∀ᶠ i in StageUltrafilter₃, ∀ (H : Subgroup J) [H.Normal],
    IsOpen (H : Set J) → ∀ m, ∃ (ι : Type) (bas : Module.Basis (ι × (J ⧸ H)) (R i.1) ((permutationChainComplex D y 𝒜 B J H i).X m)),
      ∀ j q, bas (j, q) = ((permAct D y 𝒜 B J H i q).f m).hom (bas (j, 1)) := by
  filter_upwards [D.isChart ok] with i hch
  intro H _ op m
  have : IsSt p (R i.1) := ok.ring i.1
  have lev := D.isLev S i.2
  have fin : (wild p D.K).Finite := lev.finite.subset lev.wild
  have sm : ∀ k, IsLocallyConstant (D.stageCharacter₂ y i k ∘ part (wild p D.K)) := fun k =>
    (FixedFieldPlaces.exists_chrs_pow_prime_pow_eq_one D ok i k).elim fun _ => FixedFieldPlaces.smooth_part fin
  have sub : wild p D.K ∪ Set.range (fun v : Tame S => (D.gen v i.2).w) ⊆ D.lev S i.2 := by
    refine Set.union_subset lev.wild ?_
    rintro _ ⟨v, rfl⟩
    have hv : D.pl v i.2 ∈ D.lev S i.2 \ wild p _ := (D.lev_diff S i.2).symm ▸ ⟨v, rfl⟩
    exact hv.1
  have hL : IsMod (Set.range fun v : Tame S => (D.gen v i.2).w) (D.chartMod y i) := IsChart.isMod hch F.odd
  have hA : 𝒜 i.2 = ∅ ∨ 𝒜 i.2 = Set.univ := h𝒜.imp (fun e => congrFun e i.2) (fun e => congrFun e i.2)
  have eqn : blkFun D y 𝒜 B i = par D.X (wild p D.K) (D.stageCharacter₂ y i) B ⋙ tensorRight (D.chartMod y i) ⋙
      chains D.X (D.lev S i.2) (idRel N (R i.1) (D.lev S i.2)) (𝒜 i.2) := by
    unfold blkFun
    with_reducible_and_instances rfl
  have key := ArtinAllFieldsProofs.FreeActionSlice.exists_functor_basis (T := wild p D.K) (δ := D.stageCharacter₂ y i) D.X fin sm B le hL sub (𝒜 i.2) hA
    (blkFun D y 𝒜 B i) eqn hJ H op m
  unfold permAct permutationChainComplex
  with_reducible_and_instances exact key

end ArtinAllFieldsProofs.BlockStagewiseFiniteness
