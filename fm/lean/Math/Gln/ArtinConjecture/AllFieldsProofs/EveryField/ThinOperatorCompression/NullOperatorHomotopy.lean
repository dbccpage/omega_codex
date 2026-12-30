import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.ComplexDefs
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.TotalComplexLimit
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Complexes.FiniteTriangle
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.ThinOperatorCompression.TotalComplexHomotopy
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.ThinOperatorCompressionProduct.ThinHeckeCommutation
open CategoryTheory ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂
open ArtinAllFields.Pat (OO)

variable {p : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : ArtinAllFields.Fld E} {W R : Type} [CommRing W] [IsScal p W] [CommRing R] {n : ℕ}
  {S : F.Lev} (𝔣 : Frame W n S) {𝔫 : Sh.Num F} (τ : 𝔣.Tower 𝔫) (g : 𝕋 (OO W) F n →+* R)

theorem num_op_mul {A : Type} [CommRing A] (x : Sh.StageRingProduct (Sh.TruncatedStageRing 𝔣.Λ) →+* A) (𝒜 : ℕ → Set (ArtinAllFields.Cx.Pos 𝔫.K)) (T T' : 𝔣.Ops 𝔫) :
    𝔫.op x 𝒜 (T * T') = 𝔫.op x 𝒜 T' ≫ 𝔫.op x 𝒜 T := by
  unfold Sh.Num.op Sh.patchOp Sh.Num.cx Sh.patch
  rw [← Functor.whiskerRight_comp]
  congr 1
  ext i
  simp only [Pi.mul_apply, Sh.Tot.nat_mul, Sh.totMap_comp]
  rfl

theorem num_op_add {A : Type} [CommRing A] (x : Sh.StageRingProduct (Sh.TruncatedStageRing 𝔣.Λ) →+* A) (𝒜 : ℕ → Set (ArtinAllFields.Cx.Pos 𝔫.K)) (T T' : 𝔣.Ops 𝔫) :
    𝔫.op x 𝒜 (T + T') = 𝔫.op x 𝒜 T + 𝔫.op x 𝒜 T' := by
  unfold Sh.Num.op Sh.patchOp Sh.Num.cx Sh.patch
  have := Sh.Tot.op_add x (fun i => Sh.chains 𝔫.X (𝔫.lev S i.2) (Sh.idRel (n + 1) (Sh.TruncatedStageRing 𝔣.Λ i.1) (𝔫.lev S i.2)) (𝒜 i.2))
    (fun i => (T i).nat _ _) (fun i => (T' i).nat _ _)
  simp only [← Sh.Tot.nat_add] at this
  exact this

theorem op_mul (T T' : 𝔣.Ops 𝔫) : 𝔣.op τ g (T * T') = 𝔣.op τ g T' ≫ 𝔣.op τ g T := by
  simp only [Frame.op, num_op_mul, NatTrans.comp_app]; rfl

theorem op_add (T T' : 𝔣.Ops 𝔫) : 𝔣.op τ g (T + T') = 𝔣.op τ g T + 𝔣.op τ g T' := by
  simp only [Frame.op, num_op_add]; rfl

theorem ae_frame : Sh.FactorsThroughGerm (g.comp 𝔣.x) :=
  (Sh.factorsThroughGerm_of_isLim (A := ArtinSoluble.UltraRing (ArtinSoluble.UltraRing 𝔣.Λ)) (Sh.isLim_lim 𝔣.Λ)).comp (g.comp 𝔣.ι)

theorem operator_eq_patF (U : 𝔣.Ops 𝔫) : 𝔣.op τ g U = (Sh.patchingFunctor (g.comp 𝔣.x)).map (fun i =>
    (Sh.totMap ((U i).nat (Sh.idRel (n + 1) (Sh.TruncatedStageRing 𝔣.Λ i.1) (𝔫.lev S i.2)) ((⊥ : ℕ → Set (ArtinAllFields.Cx.Pos 𝔫.K)) i.2))).app
      (((𝔫.sharp 𝔣.y.st).obj τ) i)) := rfl

theorem nat_zero' {p N : ℕ} [Fact p.Prime] {K R H : Type} [Group H] [Field K] [NumberField K] [CommRing R] {X : ArtinAllFields.Cx.Side p K}
    {S : Set (ArtinSoluble.Z.K.Pl K)} (𝔅 : Set (ArtinAllFields.Cx.GA K N × H × R)) (A : Set (ArtinAllFields.Cx.Pos K)) :
    Sh.Oper.nat 𝔅 (0 : Sh.Oper N R X S) A = 0 := by
  have := Sh.Tot.nat_smul 𝔅 A (0 : Sh.Oper N R X S) (0 : R)
  simpa using this

theorem op_htpy (U : 𝔣.Ops 𝔫) (hU : ∀ᶠ i : ArtinAllFields.Pat.StageIndex₂ in ArtinAllFields.Pat.StageUltrafilter₃, (U i).Null) : ArtinAllFields.OperatorCalculus.Htpy (𝔣.op τ g U) 0 := by
  have z := Sh.patF_map_smul (g.comp 𝔣.x) (0 : Sh.StageRingProduct (Sh.TruncatedStageRing 𝔣.Λ)) (fun i =>
    (Sh.totMap ((U i).nat (Sh.idRel (n + 1) (Sh.TruncatedStageRing 𝔣.Λ i.1) (𝔫.lev S i.2)) ((⊥ : ℕ → Set (ArtinAllFields.Cx.Pos 𝔫.K)) i.2))).app
      (((𝔫.sharp 𝔣.y.st).obj τ) i))
  rw [map_zero, zero_smul] at z
  have key := (ae_frame 𝔣 g).map_htpy (Y := fun i => (Sh.tot (Sh.chains 𝔫.X (𝔫.lev S i.2) (Sh.idRel (n + 1) (Sh.TruncatedStageRing 𝔣.Λ i.1) (𝔫.lev S i.2))
      ((⊥ : ℕ → Set (ArtinAllFields.Cx.Pos 𝔫.K)) i.2))).obj (((𝔫.sharp 𝔣.y.st).obj τ) i))
    (f := fun i => (Sh.totMap ((U i).nat (Sh.idRel (n + 1) (Sh.TruncatedStageRing 𝔣.Λ i.1) (𝔫.lev S i.2)) ((⊥ : ℕ → Set (ArtinAllFields.Cx.Pos 𝔫.K)) i.2))).app
      (((𝔫.sharp 𝔣.y.st).obj τ) i)) (g := fun i => (0 : Sh.StageRingProduct (Sh.TruncatedStageRing 𝔣.Λ)) i • (Sh.totMap ((U i).nat (Sh.idRel (n + 1) (Sh.TruncatedStageRing 𝔣.Λ i.1) (𝔫.lev S i.2)) ((⊥ : ℕ → Set (ArtinAllFields.Cx.Pos 𝔫.K)) i.2))).app
      (((𝔫.sharp 𝔣.y.st).obj τ) i)) ?_
  · rw [z] at key
    exact key
  filter_upwards [hU] with i h
  rw [Pi.zero_apply, zero_smul]
  have := totMap_htpy (Sh.Tot.naturallyHomotopic_of_null_sub (Sh.idRel (n + 1) (Sh.TruncatedStageRing 𝔣.Λ i.1) (𝔫.lev S i.2)) ((⊥ : ℕ → Set (ArtinAllFields.Cx.Pos 𝔫.K)) i.2) (U i) 0 (by rwa [sub_zero])) (((𝔫.sharp 𝔣.y.st).obj τ) i)
  rwa [nat_zero', Sh.totMap_zero, NatTrans.app_zero] at this
