import Gln.ArtinConjecture.AllFieldsProofs.EveryField.StageKoszulMaps.Reduction.SplitKernel
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.StageKoszulMaps.Koszul.Relation
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.FrameConstruction.Main
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical TensorProduct
namespace ArtinAllFieldsProofs.StageKoszulMapReduction
open ArtinAllFields.Ch CategoryTheory _root_.ArtinAllFields.Cx ArtinAllFields.EF.Sh ArtinAllFields.EF.BlockStep₂ ArtinAllFields.Zeta

section
variable {A R MB MW : Type} [CommRing A] [CommRing R] [AddCommGroup MB] [Module R MB] [AddCommGroup MW] [Module R MW] [DifferentialGrading MB] [DifferentialGrading MW]
  {𝔟 : Ideal A} {φ : A →+* R} {XB XW : ArtinAllFields.CyclicPatchedModules.Cx A}

theorem rep_of_incl (aB : FrameConstruction.Red MB 𝔟 φ XB) (aW : FrameConstruction.Red MW 𝔟 φ XW) {j : MB →ₗ[R] MW} (inj : Function.Injective j) {incl : XB ⟶ XW}
    (hi : FrameConstruction.Rep aB aW 0 (ArtinAllFields.CyclicPatchedModules.mat incl) j) {z : XB ⟶ XB} {Z : XW ⟶ XW} {zW : MW → MW} {zB : MB → MB}
    (hZ : FrameConstruction.Rep aW aW 0 (ArtinAllFields.CyclicPatchedModules.mat Z) zW) (hz : z ≫ incl = incl ≫ Z) (hc : ∀ x, j (zB x) = zW (j x)) :
    FrameConstruction.Rep aB aB 0 (ArtinAllFields.CyclicPatchedModules.mat z) zB := by
  refine FrameConstruction.Rep.mat_iff.2 fun i x => inj ?_
  have e1 := FrameConstruction.Rep.mat_iff.1 hi i ((z.f i).hom x)
  have e2 := FrameConstruction.Rep.mat_iff.1 hZ i ((incl.f i).hom x)
  have e3 := FrameConstruction.Rep.mat_iff.1 hi i x
  have e4 : (incl.f i).hom ((z.f i).hom x) = (Z.f i).hom ((incl.f i).hom x) := by
    have := congrArg (fun f : XB ⟶ XW => (f.f i).hom x) hz
    simpa using this
  rw [hc, ← e1, e4, e2, e3]
end

variable {p n M q r : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K] {X : Side p K} {R : Type} [CommRing R] [Algebra ℤ_[p] R]
  {B : Blk n M K}

theorem end_map_comm_zeta_incl {S : Set (Pl K)} {δ : Fin (n + 1) → (Af K)ˣ →* Rˣ} {χ : (Af K)ˣ →* Rˣ} {𝔟 : Ideal R} {V : Rep.{0} R (GroupTimesTorus n M K)}
    (κ : X.KroneckerData R) {κ' : X.KroneckerData (R ⧸ 𝔟)} (H : Hyp n (R ⧸ 𝔟) X S) (ok : H.Ok 1) (nil : IsNilpotent (p : R ⧸ 𝔟)) (cl : IsClassFn S χ)
    (Bf : FrameConstruction.Red (H.edge 1 false).Ch 𝔟 (Ideal.Quotient.mk 𝔟) (chainBoundarySequence X S B δ V).B)
    (W : FrameConstruction.Red (H.high 1 .univ).Ch 𝔟 (Ideal.Quotient.mk 𝔟) (chainBoundarySequence X S B δ V).W)
    (incl : FrameConstruction.Rep Bf W 0 (ArtinAllFields.CyclicPatchedModules.mat (chainBoundarySequence X S B δ V).incl) (FrameConstruction.endIn H 1 false))
    (zW : ∀ (T : Set (Pl K)) (la : (Af K)ˣ → R), IsLev p T → S ⊆ T → IsClassFn T la →
      FrameConstruction.Rep W W 0 (ArtinAllFields.CyclicPatchedModules.mat (((Oper.zeta X S T (kernel κ (n + 1) (n + 1)) la).nat _ _).app V))
        (X.zeta T (kernel κ' (n + 1) (n + 1)) (fun x => Ideal.Quotient.mk 𝔟 (la x * χ x)) (H.high 1 .univ))) :
    ∀ (T : Set (Pl K)) (la : (Af K)ˣ → R), IsLev p T → S ⊆ T → IsClassFn T la → ∀ z : End (chainBoundarySequence X S B δ V).B,
      z ≫ (chainBoundarySequence X S B δ V).incl = (chainBoundarySequence X S B δ V).incl ≫ ((Oper.zeta X S T (kernel κ (n + 1) (n + 1)) la).nat _ _).app V →
      FrameConstruction.Rep Bf Bf 0 (ArtinAllFields.CyclicPatchedModules.mat z) (X.zeta T (kernel κ' (n + 1) (n + 1)) (fun x => Ideal.Quotient.mk 𝔟 (la x * χ x)) (H.edge 1 false)) := by
  intro T la lev le c z hz
  exact rep_of_incl Bf W (endIn_ker H ok).2.1 incl (zW T la lev le c) hz fun x =>
    (FrameConstruction.comm_endIn ok false).zeta (Side.isStdZ lev nil (isKernel κ' _ _) (FrameConstruction.cls_map (FrameConstruction.cls_mul cl le c) (Ideal.Quotient.mk 𝔟))) le x

theorem hBf_of [NeZero n] {S : Set (Pl K)} {δ : Fin (n + 1) → (Af K)ˣ →* Rˣ} {𝔟 : Ideal R} {V : Rep.{0} R (GroupTimesTorus n M K)}
    (hδ : IsChar p S δ) (le : B.V ⊆ S) (H : Hyp n (R ⧸ 𝔟) X S) (ok : H.Ok 1)
    (Bf : FrameConstruction.Red (H.edge 1 false).Ch 𝔟 (Ideal.Quotient.mk 𝔟) (chainBoundarySequence X S B δ V).B)
    (W : FrameConstruction.Red (H.high 1 .univ).Ch 𝔟 (Ideal.Quotient.mk 𝔟) (chainBoundarySequence X S B δ V).W)
    (incl : FrameConstruction.Rep Bf W 0 (ArtinAllFields.CyclicPatchedModules.mat (chainBoundarySequence X S B δ V).incl) (FrameConstruction.endIn H 1 false)) (sW : ℤ → ℤˣ)
    (ρW : (Face.high X S (πH X S B δ V) .univ).Ch →ₛₗ[Ideal.Quotient.mk 𝔟] (H.high 1 .univ).Ch)
    (hW : ∀ i x, W.ρ i x = sW i • ρW ((X.valid_sys (S := S) (U := cong p K (n + 1)) (π := πH X S B δ V)
      (A := X.allow S (Face.types n 1 .univ))).isDifferentialGraded₂.val i x))
    (ρB : (Face.ends X S (πH X S B δ V) {false}).Ch →ₛₗ[Ideal.Quotient.mk 𝔟] (H.edge 1 false).Ch)
    (hcomp : ∀ y, ρW (Face.endIn X S false (πH X S B δ V) (Face.high X S (πH X S B δ V) .univ) y) = FrameConstruction.endIn H 1 false (ρB y)) :
    ∀ i x, Bf.ρ i x = sW i • ρB (pre (isStepH X S B δ hδ le V) i x).1 := by
  intro i x
  apply (endIn_ker H ok).2.1
  rw [← FrameConstruction.Rep.mat_iff.1 incl i x, hW, Units.smul_def, Units.smul_def, map_zsmul]
  exact congrArg _ ((congrArg ρW (endIn_pre (isStepH X S B δ hδ le V) i x).symm).trans (hcomp _))
end ArtinAllFieldsProofs.StageKoszulMapReduction
