import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.FixedFieldDefs
import Gln.ArtinConjecture.AllFieldsProofs.Finiteness.ClosedFibre.SemilinearTensor
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical

namespace ArtinAllFieldsProofs.BlockStagewiseFiniteness
open CategoryTheory MonoidalCategory IsLocalRing _root_.ArtinAllFields.Cx _root_.ArtinAllFields.EF.Sh
variable {p N : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : ArtinAllFields.Fld E} (D : Num F) {S : F.Lev}
  {R : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Algebra ℤ_[p] (R j)]
  {y : Datum N (StageRingProduct R) S} {𝒜 : ℕ → Set (Pos D.K)}

theorem fibre_ord_iso (ok : y.Ok) (h𝒜 : 𝒜 = ⊥ ∨ 𝒜 = ⊤) : ∀ᶠ i : StageIndex₂ in StageUltrafilter₃,
    haveI := (ok.ring i.1).isLocal
    letI : Algebra ℤ_[p] (ResidueField (R i.1)) := ((residue (R i.1)).comp (algebraMap ℤ_[p] (R i.1))).toAlgebra
    Nonempty ((ArtinAllFields.OperatorCalculus.tens (residue (R i.1))).cx.obj ((tot (chains D.X (D.lev S i.2) (idRel N (R i.1) (D.lev S i.2)) (𝒜 i.2))).obj ((D.charted y).obj (D.ordWild y) i)) ≅
      (chains D.X (wild p D.K) (idRel N (ResidueField (R i.1)) (wild p D.K)) (𝒜 i.2)).obj
        (ps D.X (wild p D.K) (1 : Fin N → (Af D.K)ˣ →* (ResidueField (R i.1))ˣ))) := by
  filter_upwards [D.isChart ok] with i hc
  have := ok.ring i.1
  have := (ok.ring i.1).isLocal
  let _ : Algebra ℤ_[p] (ResidueField (R i.1)) :=
    ((residue (R i.1)).comp (algebraMap ℤ_[p] (R i.1))).toAlgebra
  have lev := D.isLev S i.2
  have sm : ∀ k, IsLocallyConstant (D.stageCharacter₂ y i k ∘ part (wild p D.K)) := fun k =>
    ArtinAllFieldsProofs.StageClosedFibre.smooth_sub lev.wild ((D.isChar ok i).smooth k)
  refine ArtinAllFieldsProofs.StageClosedFibre.fibre_stage D.X lev ⟨(D.isLev S i.2).finite.subset lev.wild, subset_rfl⟩ lev.wild
    (D.lev_diff S i.2) ?_ hc sm (fun k a => ?_) (fun v => ?_)
  · rcases h𝒜 with rfl | rfl
    · exact .inl rfl
    · exact .inr rfl
  · have e := ((D.isNilpotent_chrs_sub_one ok i k a).map (residue (R i.1))).eq_zero
    rw [map_sub, map_one] at e
    exact sub_eq_zero.1 e
  · have e : ∀ j, residue (R i.1) ((y.at_ i).η v j) = 0 := fun j =>
      (residue_eq_zero_iff _).2 ((mem_maximalIdeal _).2 ((ok.small i).η v j))
    simp [Datum.poly, Polynomial.map_sum, e]

end ArtinAllFieldsProofs.BlockStagewiseFiniteness
