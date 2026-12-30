import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ChartFiniteness.BlockDefs
import Gln.ArtinConjecture.AllFieldsProofs.Finiteness.BlockIsomorphism.Stage
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical

namespace ArtinAllFieldsProofs.BlockStagewiseFiniteness
open CategoryTheory MonoidalCategory IsLocalRing _root_.ArtinAllFields.Cx _root_.ArtinAllFields.EF.Sh

variable {p N : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : ArtinAllFields.Fld E} (D : Num F) {S : F.Lev}
  {R : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Algebra ℤ_[p] (R j)]
  {y : Datum N (StageRingProduct R) S} {𝒜 : ℕ → Set (Pos D.K)}

theorem fibre_blk_iso (ok : y.Ok) (h𝒜 : 𝒜 = ⊥ ∨ 𝒜 = ⊤) {M : ℕ} (B : Blk N M D.K) (le : B.V ⊆ wild p _)
    {J : Subgroup (GA D.K M)} (hJ : IsCompactOpenSubgroupAt B.V J) : ∀ᶠ i : StageIndex₂ in StageUltrafilter₃,
    haveI := (ok.ring i.1).isLocal
    letI : Algebra ℤ_[p] (ResidueField (R i.1)) := ((residue (R i.1)).comp (algebraMap ℤ_[p] (R i.1))).toAlgebra
    Nonempty ((ArtinAllFields.OperatorCalculus.tens (residue (R i.1))).cx.obj
        ((blkFun D y 𝒜 B i).obj ((compactInductionFunctor (R i.1) B.V J).obj (Rep.trivial (R i.1) J (R i.1)))) ≅
      (chains D.X (wild p D.K) (parRel D.X (wild p D.K) 1 B) (𝒜 i.2)).obj
        ((compactInductionFunctor (ResidueField (R i.1)) B.V J).obj (Rep.trivial (ResidueField (R i.1)) J (ResidueField (R i.1))))) := by
  filter_upwards [D.isChart ok] with i h
  have := ok.ring i.1
  have := (ok.ring i.1).isLocal
  let : Algebra ℤ_[p] (ResidueField (R i.1)) := ((residue (R i.1)).comp (algebraMap ℤ_[p] (R i.1))).toAlgebra
  have hA : 𝒜 i.2 = ∅ ∨ 𝒜 i.2 = .univ := h𝒜.imp (fun e => by rw [e]; rfl) fun e => by rw [e]; rfl
  have lev := D.isLev S i.2
  have key := ArtinAllFieldsProofs.BlockFibreIsomorphism.stage D.X lev hA h (D.lev_diff S i.2) (δ := D.stageCharacter₂ y i)
    (fun k => (FixedFieldPlaces.exists_chrs_pow_prime_pow_eq_one D ok i k).elim fun _ => FixedFieldPlaces.smooth_part (lev.finite.subset lev.wild))
    (fun k a => sub_eq_zero.1 (by simpa using ((D.isNilpotent_chrs_sub_one ok i k a).map (residue (R i.1))).eq_zero)) B le hJ
  unfold blkFun Num.chartMod
  convert key using 4

end ArtinAllFieldsProofs.BlockStagewiseFiniteness
