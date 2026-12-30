import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ProjectiveSpace.Basic
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ProjectiveSpace.StandardCover
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ProjectiveSpace.TwistingSheaf
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.CechCohomology.CoverComap
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjectiveSpace.TwistTrivialOnChart
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.CechFiniteness.Proper
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjectiveSpace.TwistQuasicoherent
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjectiveSpace.TwistCoherentFlat
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.HomologicalAlgebra.ModuleComplexes.ExactOfFibrewiseExact
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.HomologicalAlgebra.ModuleComplexes.FlatKernelBaseChange
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.CechCohomology.TwoChartCech
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ProjectiveSpace.HilbertFunctor
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjectiveSpace.TwistCochainBaseChange
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjectiveSpace.FormsToTwistSections
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjectiveSpace.BaseChangePreimageBasicOpen
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ModulePresheaf.Hom
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.ModuliSpaces.HilbertFunctor.TwistCohomologyVanishing
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjectiveSpace.SpreadingOutFlatSubscheme
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.CechCohomology.DifferentialSquareZero
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjectiveSpace.ClosedSubschemeBaseChange
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.HomologicalAlgebra.ModuleComplexes.ExactnessFieldExtension
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjectiveSpace.BaseChangeComposition
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.HomologicalAlgebra.ModuleComplexes.KernelBaseChangeProjective
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjectiveSpace.TwistSectionsFiniteProjective
section
namespace FermatProofs.S_AlgebraicGeometry_ProjSpace_flat_cochain_twist_and_subsingleton_cochain_of_flat
attribute [-instance] AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I
attribute [-simp] AlgebraicGeometry.OModulePresheaf.prod_obj AlgebraicGeometry.OModulePresheaf.restrOpen_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq AlgebraicGeometry.OModulePresheaf.pushforward_obj AlgebraicGeometry.OModulePresheaf.im_obj AlgebraicGeometry.OModulePresheaf.pow_obj AlgebraicGeometry.OModulePresheaf.fstHom_app AlgebraicGeometry.OModulePresheaf.ker_obj AlgebraicGeometry.OModulePresheaf.coker_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U AlgebraicGeometry.OModulePresheaf.sndHom_app AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial TensorProduct

attribute [local instance] MvPolynomial.gradedAlgebra

namespace FlatTwistCochains

section Inter
variable {n : ℕ}

theorem inter_le_pullbackChart {W : Scheme.{u}} {R : Type u} [CommRing R]
    (φ : W ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)) [IsAffineHom φ]
    {i : ℕ} (s : (ProjSpace.stdCoverPullback φ).Idx i) (t : Fin (i + 1)) :
    (ProjSpace.stdCoverPullback φ).inter s ≤ ProjSpace.pullbackChart φ ((s.1 t).down) := by
  refine (Scheme.OrderedAffineCover.inter_le _ s t).trans ?_
  rw [ProjSpace.stdCoverPullback_U, ProjSpace.stdCover_U, ProjSpace.pullbackChart_eq]

theorem isAffineOpen_inter {W : Scheme.{u}} {R : Type u} [CommRing R]
    (φ : W ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)) [IsAffineHom φ]
    {i : ℕ} (s : (ProjSpace.stdCoverPullback φ).Idx i) :
    IsAffineOpen ((ProjSpace.stdCoverPullback φ).inter s) := by

  have : (ProjSpace.stdCoverPullback φ).inter s = φ ⁻¹ᵁ (⨅ j, (ProjSpace.stdCover R n).U (s.1 j)) := by
    show (⨅ j, (ProjSpace.stdCoverPullback φ).U (s.1 j)) = _
    rw [Scheme.OrderedAffineCover.preimage_iInf_fin]
    rfl
  rw [this]
  refine IsAffineOpen.preimage ?_ φ

  have key : ∀ (m : ℕ) (g : Fin (m + 1) → MvPolynomial (Fin (n + 1)) R),
      (⨅ j, Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) (g j))
        = Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) (∏ j, g j) := by
    intro m
    induction m with
    | zero =>
      intro g
      rw [Fin.prod_univ_one]
      exact le_antisymm (iInf_le _ 0) (le_iInf fun j => by fin_cases j; exact le_rfl)
    | succ m ih =>
      intro g
      rw [Fin.prod_univ_succ, Proj.basicOpen_mul, ← ih (fun j => g j.succ)]
      exact le_antisymm (le_inf (iInf_le _ 0) (le_iInf fun j => iInf_le _ j.succ))
        (le_iInf fun j => Fin.cases inf_le_left (fun k => inf_le_right.trans (iInf_le _ k)) j)
  have hdeg : ∀ (m : ℕ) (t : Fin (m + 1) → Fin (n + 1)),
      (∏ j, MvPolynomial.X (t j) : MvPolynomial (Fin (n + 1)) R) ∈ MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R (m + 1) := by
    intro m t
    have := SetLike.prod_mem_graded (A := MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)
      (F := (Finset.univ : Finset (Fin (m + 1)))) (i := fun _ => (1 : ℕ)) (g := fun j => MvPolynomial.X (t j))
      (fun j _ => ProjSpace.X_mem_one R n (t j))
    simpa using this
  simp only [ProjSpace.stdCover_U]
  rw [key]
  exact Proj.isAffineOpen_basicOpen _ _ (hdeg i (fun j => (s.1 j).down)) (Nat.succ_pos _)

end Inter

theorem flat_sections {A : Type u} [CommRing A] {Z : Scheme.{u}} (πZ : Z ⟶ Spec (CommRingCat.of A)) [Flat πZ]
    (U : Z.Opens) (hU : IsAffineOpen U) :
    letI := Scheme.TwoAffineOpenCover.algebraOfHom πZ U
    Module.Flat A Γ(Z, U) := by
  haveI : IsAffine U.toScheme := hU

  have hflat : ((U.ι ≫ πZ).appTop).hom.Flat := Scheme.Hom.flat_appTop (U.ι ≫ πZ)

  have hcomp : (Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ πZ.appLE ⊤ U le_top
      = (Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ (U.ι ≫ πZ).appTop ≫ U.topIso.hom := by
    rw [Scheme.Hom.comp_appTop, Category.assoc, Scheme.Opens.ι_appTop, Scheme.Opens.topIso_hom, Scheme.Hom.appLE]
    erw [← Functor.map_comp]
    rfl
  have key : ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ πZ.appLE ⊤ U le_top).hom.Flat := by
    rw [hcomp, CommRingCat.hom_comp, CommRingCat.hom_comp]

    have h1 : (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom.Flat :=
      RingHom.Flat.of_bijective (Scheme.ΓSpecIso (CommRingCat.of A)).symm.commRingCatIsoToRingEquiv.bijective
    have h3 : U.topIso.hom.hom.Flat := RingHom.Flat.of_bijective U.topIso.commRingCatIsoToRingEquiv.bijective
    exact RingHom.Flat.comp h1 (RingHom.Flat.comp hflat h3)
  exact key

theorem flat_cochain {A : Type u} [CommRing A] {n : ℕ} {Z : Scheme.{u}}
    (ι : Z ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A)) [IsAffineHom ι]
    [Flat (ι ≫ ProjSpace.π A n)] (d i : ℕ) :
    Module.Flat A ((ProjSpace.twist (ι ≫ ProjSpace.π A n) ι d).cochain (ProjSpace.stdCoverPullback ι) i) := by
  haveI : ∀ s : (ProjSpace.stdCoverPullback ι).Idx i,
      Module.Flat A (ProjSpace.twistObj (ι ≫ ProjSpace.π A n) ι d ((ProjSpace.stdCoverPullback ι).inter s)) := by
    intro s
    obtain ⟨f, -, -⟩ := AlgebraicGeometry.ProjSpace.exists_linearEquiv_twistObj_of_le_pullbackChart (ι ≫ ProjSpace.π A n) ι d
      (inter_le_pullbackChart ι s 0)
    letI := Scheme.TwoAffineOpenCover.algebraOfHom (ι ≫ ProjSpace.π A n) ((ProjSpace.stdCoverPullback ι).inter s)
    haveI : IsScalarTower A Γ(Z, (ProjSpace.stdCoverPullback ι).inter s)
        (ProjSpace.twistObj (ι ≫ ProjSpace.π A n) ι d ((ProjSpace.stdCoverPullback ι).inter s)) :=
      (ProjSpace.twist (ι ≫ ProjSpace.π A n) ι d).isScalarTower _
    haveI := flat_sections (ι ≫ ProjSpace.π A n) ((ProjSpace.stdCoverPullback ι).inter s) (isAffineOpen_inter ι s)
    exact Module.Flat.of_linearEquiv (f.restrictScalars A)
  show Module.Flat A (∀ s : (ProjSpace.stdCoverPullback ι).Idx i,
    ProjSpace.twistObj (ι ≫ ProjSpace.π A n) ι d ((ProjSpace.stdCoverPullback ι).inter s))
  classical
  exact Module.Flat.of_linearEquiv
    (DirectSum.linearEquivFunOnFintype A ((ProjSpace.stdCoverPullback ι).Idx i)
      (fun s => ProjSpace.twistObj (ι ≫ ProjSpace.π A n) ι d ((ProjSpace.stdCoverPullback ι).inter s))).symm

theorem subsingleton_cochain {R : Type u} [CommRing R] {n : ℕ} {V : Scheme.{u}} {π : V ⟶ Spec (.of R)}
    (F : OModulePresheaf π) (φ : V ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)) [IsAffineHom φ]
    (i : ℕ) (hi : n + 1 ≤ i) : Subsingleton (F.cochain (ProjSpace.stdCoverPullback φ) i) := by
  haveI : IsEmpty ((ProjSpace.stdCoverPullback φ).Idx i) := ⟨fun s => by
    have := Fintype.card_le_of_injective _ s.2.injective
    have hc : Fintype.card (ProjSpace.stdCoverPullback φ).ι = n + 1 := by
      show Fintype.card (ULift (Fin (n + 1))) = n + 1
      rw [Fintype.card_ulift, Fintype.card_fin]
    rw [Fintype.card_fin, hc] at this
    omega⟩
  infer_instance

end FlatTwistCochains

open FlatTwistCochains in
theorem solution
    {A : Type u} [CommRing A] {n : ℕ} {Z : Scheme.{u}}
    (ι : Z ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A)) [IsClosedImmersion ι]
    (hfl : Flat (ι ≫ ProjSpace.π A n)) (d : ℕ) :
    (∀ i : ℕ, Module.Flat A ((ProjSpace.twist (ι ≫ ProjSpace.π A n) ι d).cochain (ProjSpace.stdCoverPullback ι) i)) ∧
    (∀ i : ℕ, n + 1 ≤ i →
      Subsingleton ((ProjSpace.twist (ι ≫ ProjSpace.π A n) ι d).cochain (ProjSpace.stdCoverPullback ι) i)) := by
  haveI := hfl
  exact ⟨fun i => flat_cochain ι d i, fun i hi => subsingleton_cochain _ ι i hi⟩
end S_AlgebraicGeometry_ProjSpace_flat_cochain_twist_and_subsingleton_cochain_of_flat
end FermatProofs
end
section
attribute [-instance] AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I
attribute [-simp] AlgebraicGeometry.OModulePresheaf.prod_obj AlgebraicGeometry.OModulePresheaf.restrOpen_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq AlgebraicGeometry.OModulePresheaf.pushforward_obj AlgebraicGeometry.OModulePresheaf.im_obj AlgebraicGeometry.OModulePresheaf.pow_obj AlgebraicGeometry.OModulePresheaf.fstHom_app AlgebraicGeometry.OModulePresheaf.ker_obj AlgebraicGeometry.OModulePresheaf.coker_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U AlgebraicGeometry.OModulePresheaf.sndHom_app AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial TensorProduct

attribute [local instance] MvPolynomial.gradedAlgebra

theorem AlgebraicGeometry.ProjSpace.flat_cochain_twist_and_subsingleton_cochain_of_flat
    {A : Type u} [CommRing A] {n : ℕ} {Z : Scheme.{u}}
    (ι : Z ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A)) [IsClosedImmersion ι]
    (hfl : Flat (ι ≫ ProjSpace.π A n)) (d : ℕ) :
    (∀ i : ℕ, Module.Flat A ((ProjSpace.twist (ι ≫ ProjSpace.π A n) ι d).cochain (ProjSpace.stdCoverPullback ι) i)) ∧
    (∀ i : ℕ, n + 1 ≤ i →
      Subsingleton ((ProjSpace.twist (ι ≫ ProjSpace.π A n) ι d).cochain (ProjSpace.stdCoverPullback ι) i)) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_ProjSpace_flat_cochain_twist_and_subsingleton_cochain_of_flat.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_ProjSpace_finite_H0_twist_and_finite_HSucc_twist_of_isClosedImmersion
attribute [-instance] AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I
attribute [-simp] AlgebraicGeometry.OModulePresheaf.prod_obj AlgebraicGeometry.OModulePresheaf.restrOpen_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq AlgebraicGeometry.OModulePresheaf.pushforward_obj AlgebraicGeometry.OModulePresheaf.im_obj AlgebraicGeometry.OModulePresheaf.pow_obj AlgebraicGeometry.OModulePresheaf.fstHom_app AlgebraicGeometry.OModulePresheaf.ker_obj AlgebraicGeometry.OModulePresheaf.coker_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U AlgebraicGeometry.OModulePresheaf.sndHom_app AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial TensorProduct

attribute [local instance] MvPolynomial.gradedAlgebra

theorem solution
    {A : Type u} [CommRing A] [IsNoetherianRing A] {n : ℕ} {Z : Scheme.{u}}
    (ι : Z ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A)) [IsClosedImmersion ι] (d : ℕ) :
    Module.Finite A ((ProjSpace.twist (ι ≫ ProjSpace.π A n) ι d).H0 (ProjSpace.stdCoverPullback ι)) ∧
    (∀ i : ℕ, Module.Finite A ((ProjSpace.twist (ι ≫ ProjSpace.π A n) ι d).HSucc (ProjSpace.stdCoverPullback ι) i)) := by
  haveI : IsProper (ι ≫ ProjSpace.π A n) := inferInstance
  haveI : IsSeparated (ι ≫ ProjSpace.π A n) := inferInstance
  exact AlgebraicGeometry.OModulePresheaf.cechFinite_of_isProper (ProjSpace.twist (ι ≫ ProjSpace.π A n) ι d)
    (AlgebraicGeometry.ProjSpace.isCoherent_twist_and_flat (ι ≫ ProjSpace.π A n) ι d).1
    (AlgebraicGeometry.ProjSpace.isQuasicoherent_twist (ι ≫ ProjSpace.π A n) ι d) (ProjSpace.stdCoverPullback ι)
end S_AlgebraicGeometry_ProjSpace_finite_H0_twist_and_finite_HSucc_twist_of_isClosedImmersion
end FermatProofs
end
section
attribute [-instance] AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I
attribute [-simp] AlgebraicGeometry.OModulePresheaf.prod_obj AlgebraicGeometry.OModulePresheaf.restrOpen_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq AlgebraicGeometry.OModulePresheaf.pushforward_obj AlgebraicGeometry.OModulePresheaf.im_obj AlgebraicGeometry.OModulePresheaf.pow_obj AlgebraicGeometry.OModulePresheaf.fstHom_app AlgebraicGeometry.OModulePresheaf.ker_obj AlgebraicGeometry.OModulePresheaf.coker_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U AlgebraicGeometry.OModulePresheaf.sndHom_app AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial TensorProduct

attribute [local instance] MvPolynomial.gradedAlgebra

theorem AlgebraicGeometry.ProjSpace.finite_H0_twist_and_finite_HSucc_twist_of_isClosedImmersion
    {A : Type u} [CommRing A] [IsNoetherianRing A] {n : ℕ} {Z : Scheme.{u}}
    (ι : Z ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A)) [IsClosedImmersion ι] (d : ℕ) :
    Module.Finite A ((ProjSpace.twist (ι ≫ ProjSpace.π A n) ι d).H0 (ProjSpace.stdCoverPullback ι)) ∧
    (∀ i : ℕ, Module.Finite A ((ProjSpace.twist (ι ≫ ProjSpace.π A n) ι d).HSucc (ProjSpace.stdCoverPullback ι) i)) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_ProjSpace_finite_H0_twist_and_finite_HSucc_twist_of_isClosedImmersion.solution
end
section
namespace FermatProofs.S_Module_Flat_ker_baseChange_le_range_of_forall_ker_baseChange_residueField_le_range

set_option autoImplicit false

universe u

open TensorProduct

theorem solution
    {R : Type u} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    (C : ℕ → Type u) [∀ i, AddCommGroup (C i)] [∀ i, Module R (C i)] [∀ i, Module.Flat R (C i)]
    (d : ∀ i, C i →ₗ[R] C (i + 1)) (hdd : ∀ i, d (i + 1) ∘ₗ d i = 0)
    (n : ℕ) (hbd : ∀ i, n ≤ i → Subsingleton (C i))
    (hfin : ∀ i, Module.Finite R
      (LinearMap.ker (d (i + 1)) ⧸ (LinearMap.range (d i)).comap (LinearMap.ker (d (i + 1))).subtype))
    (exists_place_above₆ : ∀ i : ℕ,
      LinearMap.ker ((d (i + 1)).baseChange (IsLocalRing.ResidueField R)) ≤
        LinearMap.range ((d i).baseChange (IsLocalRing.ResidueField R))) :
    (∀ i : ℕ, LinearMap.ker (d (i + 1)) ≤ LinearMap.range (d i)) ∧
      ∀ (K : Type u) [Field K] [Algebra R K] (i : ℕ),
        LinearMap.ker ((d (i + 1)).baseChange K) ≤ LinearMap.range ((d i).baseChange K) := by
  have hex : ∀ i : ℕ, LinearMap.ker (d (i + 1)) ≤ LinearMap.range (d i) := by
    refine Module.Flat.ker_le_range_of_forall_isMaximal_ker_baseChange_quotient_le_range C d hdd n hbd hfin ?_
    intro 𝔪 h𝔪 i
    obtain rfl : 𝔪 = IsLocalRing.maximalIdeal R := IsLocalRing.eq_maximalIdeal h𝔪
    exact exists_place_above₆ i
  exact ⟨hex, fun K _ _ i => (Module.Flat.flat_ker_and_bijective_kerBaseChangeHom_of_forall_ker_le_range C d hdd n hbd hex).2.2 K i⟩
end S_Module_Flat_ker_baseChange_le_range_of_forall_ker_baseChange_residueField_le_range
end FermatProofs
end
section
attribute [-instance] TwoChartCech.Sections.M0_moduleA TwoChartCech.Sections.M1_module TwoChartCech.Cover.A01_algebra TwoChartCech.Cover.A0_algebra TwoChartCech.Cover.A1_commRing TwoChartCech.Cover.A1_algebra TwoChartCech.Sections.M01_module TwoChartCech.Sections.M0_addCommGroup TwoChartCech.Sections.M0_tower TwoChartCech.Sections.M01_addCommGroup TwoChartCech.Cover.A0_commRing TwoChartCech.Sections.M1_tower TwoChartCech.Sections.M01_moduleA TwoChartCech.Sections.M0_module TwoChartCech.Sections.M1_moduleA TwoChartCech.Sections.M1_addCommGroup TwoChartCech.Cover.A01_commRing TwoChartCech.Sections.M01_tower CoherentBaseChange.TwoTermComplex.C0_module CoherentBaseChange.TwoTermComplex.C0_addCommGroup CoherentBaseChange.TwoTermComplex.C1_module CoherentBaseChange.TwoTermComplex.C1_addCommGroup CoherentBaseChange.TwoTermComplex.C0_free CoherentBaseChange.TwoTermComplex.C1_finite CoherentBaseChange.TwoTermComplex.C0_finite CoherentBaseChange.TwoTermComplex.C1_free
attribute [-simp] TwoChartCech.Sections.mk.injEq TwoChartCech.Cover.mk.injEq TwoChartCech.GrothendieckComplex.mk.injEq TwoChartCech.Sections.mk.sizeOf_spec TwoChartCech.Cover.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r0_apply TwoChartCech.GrothendieckComplex.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r1_apply CoherentBaseChange.TwoTermComplex.mk.sizeOf_spec CoherentBaseChange.TwoTermComplex.mk.injEq

set_option autoImplicit false

universe u

open TensorProduct

theorem Module.Flat.ker_baseChange_le_range_of_forall_ker_baseChange_residueField_le_range
    {R : Type u} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    (C : ℕ → Type u) [∀ i, AddCommGroup (C i)] [∀ i, Module R (C i)] [∀ i, Module.Flat R (C i)]
    (d : ∀ i, C i →ₗ[R] C (i + 1)) (hdd : ∀ i, d (i + 1) ∘ₗ d i = 0)
    (n : ℕ) (hbd : ∀ i, n ≤ i → Subsingleton (C i))
    (hfin : ∀ i, Module.Finite R
      (LinearMap.ker (d (i + 1)) ⧸ (LinearMap.range (d i)).comap (LinearMap.ker (d (i + 1))).subtype))
    (exists_place_above₆ : ∀ i : ℕ,
      LinearMap.ker ((d (i + 1)).baseChange (IsLocalRing.ResidueField R)) ≤
        LinearMap.range ((d i).baseChange (IsLocalRing.ResidueField R))) :
    (∀ i : ℕ, LinearMap.ker (d (i + 1)) ≤ LinearMap.range (d i)) ∧
      ∀ (K : Type u) [Field K] [Algebra R K] (i : ℕ),
        LinearMap.ker ((d (i + 1)).baseChange K) ≤ LinearMap.range ((d i).baseChange K) := by p2m_exact_reverting @_root_.FermatProofs.S_Module_Flat_ker_baseChange_le_range_of_forall_ker_baseChange_residueField_le_range.solution
end
section
namespace FermatProofs.S_Module_Flat_bijective_kerBaseChangeHom_and_nonempty_homology_baseChange_linearEquiv

set_option autoImplicit false

universe u uR uT uM

open TensorProduct

namespace HomologyFlatBaseChange

section FlatKer

variable {R : Type uR} [CommRing R] (T : Type uT) [CommRing T] [Algebra R T] [Module.Flat R T]
  {M N : Type uM} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

theorem baseChange_subtype_injective (K : Submodule R M) :
    Function.Injective (K.subtype.baseChange T) := by
  intro x y h
  have hinj := Module.Flat.lTensor_preserves_injective_linearMap (M := T) K.subtype K.injective_subtype
  exact hinj h

theorem exists_baseChange_subtype_eq (f : M →ₗ[R] N) (y : T ⊗[R] M)
    (hy : f.baseChange T y = 0) :
    ∃ x : T ⊗[R] LinearMap.ker f, (LinearMap.ker f).subtype.baseChange T x = y := by
  have h := Module.Flat.lTensor_exact T (LinearMap.exact_subtype_ker_map f)
  exact (h y).mp hy

theorem kerBaseChangeHom_bijective (f : M →ₗ[R] N) :
    Function.Bijective (TwoChartCech.kerBaseChangeHom f T) := by
  constructor
  · intro x y h
    apply baseChange_subtype_injective T (LinearMap.ker f)
    rw [← TwoChartCech.kerBaseChangeHom_apply_coe, ← TwoChartCech.kerBaseChangeHom_apply_coe, h]
  · rintro ⟨y, hy⟩
    obtain ⟨x, hx⟩ := exists_baseChange_subtype_eq T f y hy
    exact ⟨x, Subtype.ext (by rw [TwoChartCech.kerBaseChangeHom_apply_coe, hx])⟩

noncomputable def kerEquiv (f : M →ₗ[R] N) :
    T ⊗[R] LinearMap.ker f ≃ₗ[T] LinearMap.ker (f.baseChange T) :=
  LinearEquiv.ofBijective _ (kerBaseChangeHom_bijective T f)

@[scoped simp] theorem kerEquiv_apply_coe (f : M →ₗ[R] N) (x : T ⊗[R] LinearMap.ker f) :
    (kerEquiv T f x : T ⊗[R] M) = (LinearMap.ker f).subtype.baseChange T x := by
  simp [kerEquiv, TwoChartCech.kerBaseChangeHom_apply_coe]

theorem baseChange_mkQ_eq_zero_iff {K : Type uM} [AddCommGroup K] [Module R K] (B : Submodule R K)
    (t : T ⊗[R] K) : (B.mkQ).baseChange T t = 0 ↔ ∃ b : T ⊗[R] B, B.subtype.baseChange T b = t := by
  have h := Module.Flat.lTensor_exact T (LinearMap.exact_subtype_mkQ B)
  exact h t

end FlatKer

end HomologyFlatBaseChange
p2m_reactivate "FermatProofs.S_Module_Flat_bijective_kerBaseChangeHom_and_nonempty_homology_baseChange_linearEquiv.HomologyFlatBaseChange"

open HomologyFlatBaseChange in

theorem solution
    {R : Type u} [CommRing R] (T : Type u) [CommRing T] [Algebra R T] [Module.Flat R T]
    {M N P : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]
    (f : M →ₗ[R] N) (g : N →ₗ[R] P) (hfg : g ∘ₗ f = 0) :
    letI : AddCommGroup ↥(LinearMap.ker (g.baseChange T)) :=
      Submodule.addCommGroup (M := T ⊗[R] N) (LinearMap.ker (g.baseChange T))
    Function.Bijective (TwoChartCech.kerBaseChangeHom g T) ∧
    Nonempty
      (T ⊗[R] (LinearMap.ker g ⧸ (LinearMap.range f).comap (LinearMap.ker g).subtype) ≃ₗ[T]
        (↥(LinearMap.ker (g.baseChange T)) ⧸
          (LinearMap.range (f.baseChange T)).comap (LinearMap.ker (g.baseChange T)).subtype)) ∧
    ((LinearMap.ker (g.baseChange T) ≤ LinearMap.range (f.baseChange T)) ↔
        Subsingleton (T ⊗[R] (LinearMap.ker g ⧸ (LinearMap.range f).comap (LinearMap.ker g).subtype))) ∧
    (Module.Finite R (LinearMap.ker g ⧸ (LinearMap.range f).comap (LinearMap.ker g).subtype) →
        Module.Finite T (↥(LinearMap.ker (g.baseChange T)) ⧸
          (LinearMap.range (f.baseChange T)).comap (LinearMap.ker (g.baseChange T)).subtype)) := by
  classical
  letI iK' : AddCommGroup ↥(LinearMap.ker (g.baseChange T)) :=
    Submodule.addCommGroup (M := T ⊗[R] N) (LinearMap.ker (g.baseChange T))

  have hfK : ∀ m, f m ∈ LinearMap.ker g := fun m => by
    rw [LinearMap.mem_ker, ← LinearMap.comp_apply, hfg, LinearMap.zero_apply]
  have hfB : ∀ m, f.codRestrict (LinearMap.ker g) hfK m ∈
      (LinearMap.range f).comap (LinearMap.ker g).subtype := fun m =>
    Submodule.mem_comap.mpr ⟨m, rfl⟩

  have hδ : Function.Surjective
      ((f.codRestrict (LinearMap.ker g) hfK).codRestrict _ hfB) := by
    rintro ⟨⟨y, hyK⟩, hyB⟩
    obtain ⟨m, hm⟩ := Submodule.mem_comap.mp hyB
    exact ⟨m, Subtype.ext (Subtype.ext hm)⟩
  have hfac : ((LinearMap.ker g).subtype ∘ₗ ((LinearMap.range f).comap (LinearMap.ker g).subtype).subtype) ∘ₗ
      ((f.codRestrict (LinearMap.ker g) hfK).codRestrict _ hfB) = f := by
    ext m
    rfl

  have hπ : Function.Surjective
      ((((LinearMap.range f).comap (LinearMap.ker g).subtype).mkQ).baseChange T) :=
    LinearMap.lTensor_surjective T (Submodule.mkQ_surjective _)
  have hΦ : Function.Surjective
      (((LinearMap.range (f.baseChange T)).comap (LinearMap.ker (g.baseChange T)).subtype).mkQ ∘ₗ
        (kerEquiv T g).toLinearMap) :=
    (Submodule.mkQ_surjective _).comp (kerEquiv T g).surjective
  have hker : LinearMap.ker ((((LinearMap.range f).comap (LinearMap.ker g).subtype).mkQ).baseChange T) =
      LinearMap.ker (((LinearMap.range (f.baseChange T)).comap
        (LinearMap.ker (g.baseChange T)).subtype).mkQ ∘ₗ (kerEquiv T g).toLinearMap) := by
    ext t
    rw [LinearMap.mem_ker, LinearMap.mem_ker, baseChange_mkQ_eq_zero_iff, LinearMap.comp_apply,
      LinearEquiv.coe_coe, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap,
      Submodule.subtype_apply, kerEquiv_apply_coe, LinearMap.mem_range]
    constructor
    · rintro ⟨b, rfl⟩
      obtain ⟨c, rfl⟩ : ∃ c, ((f.codRestrict (LinearMap.ker g) hfK).codRestrict _ hfB).baseChange T c = b :=
        LinearMap.lTensor_surjective T hδ b
      refine ⟨c, ?_⟩
      symm
      rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, ← LinearMap.comp_apply,
        ← LinearMap.baseChange_comp, hfac]
    · rintro ⟨c, hc⟩
      have h2 : (LinearMap.ker g).subtype.baseChange T
          ((((LinearMap.range f).comap (LinearMap.ker g).subtype).subtype.baseChange T)
            (((f.codRestrict (LinearMap.ker g) hfK).codRestrict _ hfB).baseChange T c)) =
          (LinearMap.ker g).subtype.baseChange T t := by
        rw [← hc, ← LinearMap.comp_apply, ← LinearMap.baseChange_comp, ← LinearMap.comp_apply,
          ← LinearMap.baseChange_comp, hfac]
      exact ⟨_, baseChange_subtype_injective T _ h2⟩

  let e : T ⊗[R] (LinearMap.ker g ⧸ (LinearMap.range f).comap (LinearMap.ker g).subtype) ≃ₗ[T]
      (↥(LinearMap.ker (g.baseChange T)) ⧸
        (LinearMap.range (f.baseChange T)).comap (LinearMap.ker (g.baseChange T)).subtype) :=
    (LinearMap.quotKerEquivOfSurjective _ hπ).symm.trans
      ((Submodule.quotEquivOfEq _ _ hker).trans (LinearMap.quotKerEquivOfSurjective _ hΦ))
  refine ⟨kerBaseChangeHom_bijective T g, ⟨e⟩, ?_, fun hfin => ?_⟩
  · constructor
    · intro hle
      haveI : Subsingleton (↥(LinearMap.ker (g.baseChange T)) ⧸
          (LinearMap.range (f.baseChange T)).comap (LinearMap.ker (g.baseChange T)).subtype) := by
        refine ⟨fun a b => ?_⟩
        obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ a
        obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ b
        rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq, Submodule.mem_comap]
        exact hle (x - y).2
      exact e.toEquiv.subsingleton
    · intro hs y hy
      haveI := hs
      haveI : Subsingleton (↥(LinearMap.ker (g.baseChange T)) ⧸
          (LinearMap.range (f.baseChange T)).comap (LinearMap.ker (g.baseChange T)).subtype) :=
        e.symm.toEquiv.subsingleton
      have h0 : ((LinearMap.range (f.baseChange T)).comap
          (LinearMap.ker (g.baseChange T)).subtype).mkQ ⟨y, hy⟩ = 0 := Subsingleton.elim _ _
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap] at h0
      exact h0
  · haveI := hfin
    exact Module.Finite.equiv e
end S_Module_Flat_bijective_kerBaseChangeHom_and_nonempty_homology_baseChange_linearEquiv
end FermatProofs
end
section

set_option autoImplicit false

universe u

open TensorProduct

theorem Module.Flat.bijective_kerBaseChangeHom_and_nonempty_homology_baseChange_linearEquiv
    {R : Type u} [CommRing R] (T : Type u) [CommRing T] [Algebra R T] [Module.Flat R T]
    {M N P : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]
    (f : M →ₗ[R] N) (g : N →ₗ[R] P) (hfg : g ∘ₗ f = 0) :
    letI : AddCommGroup ↥(LinearMap.ker (g.baseChange T)) :=
      Submodule.addCommGroup (M := T ⊗[R] N) (LinearMap.ker (g.baseChange T))
    Function.Bijective (TwoChartCech.kerBaseChangeHom g T) ∧
    Nonempty
      (T ⊗[R] (LinearMap.ker g ⧸ (LinearMap.range f).comap (LinearMap.ker g).subtype) ≃ₗ[T]
        (↥(LinearMap.ker (g.baseChange T)) ⧸
          (LinearMap.range (f.baseChange T)).comap (LinearMap.ker (g.baseChange T)).subtype)) ∧
    ((LinearMap.ker (g.baseChange T) ≤ LinearMap.range (f.baseChange T)) ↔
        Subsingleton (T ⊗[R] (LinearMap.ker g ⧸ (LinearMap.range f).comap (LinearMap.ker g).subtype))) ∧
    (Module.Finite R (LinearMap.ker g ⧸ (LinearMap.range f).comap (LinearMap.ker g).subtype) →
        Module.Finite T (↥(LinearMap.ker (g.baseChange T)) ⧸
          (LinearMap.range (f.baseChange T)).comap (LinearMap.ker (g.baseChange T)).subtype)) := by p2m_exact_reverting @_root_.FermatProofs.S_Module_Flat_bijective_kerBaseChangeHom_and_nonempty_homology_baseChange_linearEquiv.solution
end
section
namespace FermatProofs.S_Module_Flat_exists_forall_isUnit_ker_baseChange_le_range_of_ker_baseChange_residueField_le_range

set_option autoImplicit false

universe u

open TensorProduct

namespace ExactnessUnderConjugation

theorem ker_le_range_of_conj {A : Type*} [Semiring A]
    {X Y Z X' Y' Z' : Type*} [AddCommMonoid X] [AddCommMonoid Y] [AddCommMonoid Z]
    [AddCommMonoid X'] [AddCommMonoid Y'] [AddCommMonoid Z']
    [Module A X] [Module A Y] [Module A Z] [Module A X'] [Module A Y'] [Module A Z']
    (eX : X' ≃ₗ[A] X) (eY : Y' ≃ₗ[A] Y) (eZ : Z' ≃ₗ[A] Z)
    (f : X →ₗ[A] Y) (g : Y →ₗ[A] Z) (f' : X' →ₗ[A] Y') (g' : Y' →ₗ[A] Z')
    (hf : f' = (eY.symm : Y →ₗ[A] Y') ∘ₗ f ∘ₗ (eX : X' →ₗ[A] X))
    (hg : g' = (eZ.symm : Z →ₗ[A] Z') ∘ₗ g ∘ₗ (eY : Y' →ₗ[A] Y))
    (h : LinearMap.ker g ≤ LinearMap.range f) :
    LinearMap.ker g' ≤ LinearMap.range f' := by
  intro y hy
  rw [LinearMap.mem_ker, hg, LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.coe_coe, LinearEquiv.map_eq_zero_iff] at hy
  obtain ⟨x, hx⟩ := h hy
  refine ⟨eX.symm x, ?_⟩
  rw [hf, LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply, hx, LinearEquiv.symm_apply_apply]

theorem subsingleton_tensor {R : Type*} [CommRing R] (S : Type*) [CommRing S] [Algebra R S]
    (M : Type*) [AddCommGroup M] [Module R M] [Subsingleton M] : Subsingleton (S ⊗[R] M) := by
  refine ⟨fun x y => ?_⟩
  have h : ∀ z : S ⊗[R] M, z = 0 := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => rfl
    | tmul s m => rw [Subsingleton.elim m 0, TensorProduct.tmul_zero]
    | add a b ha hb => rw [ha, hb, add_zero]
  rw [h x, h y]

end ExactnessUnderConjugation

open ExactnessUnderConjugation in
theorem solution
    {R : Type u} [CommRing R] [IsNoetherianRing R]
    (C : ℕ → Type u) [∀ i, AddCommGroup (C i)] [∀ i, Module R (C i)] [∀ i, Module.Flat R (C i)]
    (d : ∀ i, C i →ₗ[R] C (i + 1)) (hdd : ∀ i, d (i + 1) ∘ₗ d i = 0)
    (n : ℕ) (hbd : ∀ i, n ≤ i → Subsingleton (C i))
    (hfin : ∀ i, Module.Finite R
      (LinearMap.ker (d (i + 1)) ⧸ (LinearMap.range (d i)).comap (LinearMap.ker (d (i + 1))).subtype))
    (𝔭 : PrimeSpectrum R)
    (exists_place_above₆ : ∀ i : ℕ,
      LinearMap.ker ((d (i + 1)).baseChange 𝔭.asIdeal.ResidueField) ≤
        LinearMap.range ((d i).baseChange 𝔭.asIdeal.ResidueField)) :
    ∃ g : R, g ∉ 𝔭.asIdeal ∧
      ∀ (S : Type u) [CommRing S] [Algebra R S] [IsLocalization.Away g S],
        ∀ i : ℕ, LinearMap.ker ((d (i + 1)).baseChange S) ≤ LinearMap.range ((d i).baseChange S) := by
  classical

  let S₀ : Type u := Localization.AtPrime 𝔭.asIdeal
  have hex₀ : ∀ i : ℕ, LinearMap.ker ((d (i + 1)).baseChange S₀) ≤ LinearMap.range ((d i).baseChange S₀) := by
    have key := Module.Flat.ker_baseChange_le_range_of_forall_ker_baseChange_residueField_le_range
      (R := S₀) (fun i => S₀ ⊗[R] C i) (fun i => (d i).baseChange S₀) ?_ n ?_ ?_ ?_
    · exact key.1
    · intro i
      show (d (i + 1)).baseChange S₀ ∘ₗ (d i).baseChange S₀ = 0
      rw [← LinearMap.baseChange_comp, hdd, LinearMap.baseChange_zero]
    · intro i hi
      haveI := hbd i hi
      exact subsingleton_tensor S₀ (C i)
    · intro i
      exact (Module.Flat.bijective_kerBaseChangeHom_and_nonempty_homology_baseChange_linearEquiv S₀ (d i)
        (d (i + 1)) (hdd i)).2.2.2 (hfin i)
    · intro i
      exact ker_le_range_of_conj
        (TensorProduct.AlgebraTensorModule.cancelBaseChange R S₀ _ _ (C i))
        (TensorProduct.AlgebraTensorModule.cancelBaseChange R S₀ _ _ (C (i + 1)))
        (TensorProduct.AlgebraTensorModule.cancelBaseChange R S₀ _ _ (C (i + 1 + 1)))
        _ _ _ _ (LinearMap.baseChange_baseChange (d i)) (LinearMap.baseChange_baseChange (d (i + 1))) (exists_place_above₆ i)

  have hsub₀ : ∀ i : ℕ, Subsingleton (S₀ ⊗[R]
      (LinearMap.ker (d (i + 1)) ⧸ (LinearMap.range (d i)).comap (LinearMap.ker (d (i + 1))).subtype)) :=
    fun i => (Module.Flat.bijective_kerBaseChangeHom_and_nonempty_homology_baseChange_linearEquiv S₀ (d i)
        (d (i + 1)) (hdd i)).2.2.1.mp (hex₀ i)
  have ha : ∀ i : ℕ, ∃ a : R, a ∉ 𝔭.asIdeal ∧ Subsingleton (LocalizedModule.Away a
      (LinearMap.ker (d (i + 1)) ⧸ (LinearMap.range (d i)).comap (LinearMap.ker (d (i + 1))).subtype)) := by
    intro i
    haveI := hfin i
    haveI := hsub₀ i
    obtain ⟨a, ha, hs⟩ := IsLocalizedModule.exists_subsingleton_away
      (TensorProduct.mk R S₀ (LinearMap.ker (d (i + 1)) ⧸
        (LinearMap.range (d i)).comap (LinearMap.ker (d (i + 1))).subtype) 1) 𝔭.asIdeal
    exact ⟨a, ha, hs⟩
  choose a ha hsa using ha
  refine ⟨∏ i ∈ Finset.range n, a i, ?_, ?_⟩
  · exact fun hmem => by
      obtain ⟨i, -, hi⟩ := Ideal.IsPrime.prod_mem_iff.mp hmem
      exact ha i hi
  · intro S _ _ _ i
    haveI : Module.Flat R S := IsLocalization.flat S (Submonoid.powers (∏ i ∈ Finset.range n, a i))
    refine (Module.Flat.bijective_kerBaseChangeHom_and_nonempty_homology_baseChange_linearEquiv S (d i)
        (d (i + 1)) (hdd i)).2.2.1.mpr ?_
    rw [IsLocalizedModule.subsingleton_iff (Submonoid.powers (∏ i ∈ Finset.range n, a i))
      (TensorProduct.mk R S (LinearMap.ker (d (i + 1)) ⧸
        (LinearMap.range (d i)).comap (LinearMap.ker (d (i + 1))).subtype) 1)]
    intro m
    by_cases hi : i < n
    · obtain ⟨r, ⟨k, rfl⟩, hr⟩ := (LocalizedModule.subsingleton_iff.mp (hsa i)) m
      obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem a (Finset.mem_range.mpr hi)
      refine ⟨(∏ i ∈ Finset.range n, a i) ^ k, ⟨k, rfl⟩, ?_⟩
      rw [hc, mul_pow, mul_comm, mul_smul, hr, smul_zero]
    · refine ⟨1, Submonoid.one_mem _, ?_⟩
      haveI : Subsingleton (C (i + 1)) := hbd (i + 1) (by omega)
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ m
      rw [one_smul, show x = 0 from Subtype.ext (Subsingleton.elim _ _), Submodule.Quotient.mk_zero]
end S_Module_Flat_exists_forall_isUnit_ker_baseChange_le_range_of_ker_baseChange_residueField_le_range
end FermatProofs
end
section

set_option autoImplicit false

universe u

open TensorProduct

theorem Module.Flat.exists_forall_isUnit_ker_baseChange_le_range_of_ker_baseChange_residueField_le_range
    {R : Type u} [CommRing R] [IsNoetherianRing R]
    (C : ℕ → Type u) [∀ i, AddCommGroup (C i)] [∀ i, Module R (C i)] [∀ i, Module.Flat R (C i)]
    (d : ∀ i, C i →ₗ[R] C (i + 1)) (hdd : ∀ i, d (i + 1) ∘ₗ d i = 0)
    (n : ℕ) (hbd : ∀ i, n ≤ i → Subsingleton (C i))
    (hfin : ∀ i, Module.Finite R
      (LinearMap.ker (d (i + 1)) ⧸ (LinearMap.range (d i)).comap (LinearMap.ker (d (i + 1))).subtype))
    (𝔭 : PrimeSpectrum R)
    (exists_place_above₆ : ∀ i : ℕ,
      LinearMap.ker ((d (i + 1)).baseChange 𝔭.asIdeal.ResidueField) ≤
        LinearMap.range ((d i).baseChange 𝔭.asIdeal.ResidueField)) :
    ∃ g : R, g ∉ 𝔭.asIdeal ∧
      ∀ (S : Type u) [CommRing S] [Algebra R S] [IsLocalization.Away g S],
        ∀ i : ℕ, LinearMap.ker ((d (i + 1)).baseChange S) ≤ LinearMap.range ((d i).baseChange S) := by p2m_exact_reverting @_root_.FermatProofs.S_Module_Flat_exists_forall_isUnit_ker_baseChange_le_range_of_ker_baseChange_residueField_le_range.solution
end
section
namespace FermatProofs.S_Module_Flat_projective_ker_baseChange_of_isLocalizationAway_of_ker_baseChange_le_range

set_option autoImplicit false

universe u uR uT uM

open TensorProduct

namespace ProjectiveKernelLocalization

section Transport

variable {A : Type*} [Semiring A]
  {M₀ M₁ M₂ N₀ N₁ N₂ : Type*}
  [AddCommMonoid M₀] [AddCommMonoid M₁] [AddCommMonoid M₂]
  [AddCommMonoid N₀] [AddCommMonoid N₁] [AddCommMonoid N₂]
  [Module A M₀] [Module A M₁] [Module A M₂] [Module A N₀] [Module A N₁] [Module A N₂]

theorem ker_le_range_transport (e₀ : M₀ ≃ₗ[A] N₀) (e₁ : M₁ ≃ₗ[A] N₁) (e₂ : M₂ ≃ₗ[A] N₂)
    (u : M₀ →ₗ[A] M₁) (v : M₁ →ₗ[A] M₂) (u' : N₀ →ₗ[A] N₁) (v' : N₁ →ₗ[A] N₂)
    (h₀ : ∀ x, e₁ (u x) = u' (e₀ x)) (h₁ : ∀ y, e₂ (v y) = v' (e₁ y))
    (hex : LinearMap.ker v ≤ LinearMap.range u) :
    LinearMap.ker v' ≤ LinearMap.range u' := by
  intro y' hy'
  rw [LinearMap.mem_ker] at hy'
  obtain ⟨y, rfl⟩ := e₁.surjective y'
  have hy : y ∈ LinearMap.ker v := by
    rw [LinearMap.mem_ker, ← e₂.map_eq_zero_iff, h₁, hy']
  obtain ⟨x, hx⟩ := hex hy
  exact ⟨e₀ x, by rw [← h₀, hx]⟩

end Transport

section Cancel

variable (R : Type*) (S : Type*) (B : Type*) [CommRing R] [CommRing S] [CommRing B]
  [Algebra R S] [Algebra R B] [Algebra S B] [IsScalarTower R S B]
  {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

theorem cancelBaseChange_baseChange_baseChange (f : M →ₗ[R] N) (x : B ⊗[S] (S ⊗[R] M)) :
    AlgebraTensorModule.cancelBaseChange R S B B N (((f.baseChange S).baseChange B) x) =
      (f.baseChange B) (AlgebraTensorModule.cancelBaseChange R S B B M x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul b y =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul s m =>
      simp [LinearMap.baseChange_tmul, AlgebraTensorModule.cancelBaseChange_tmul]
    | add y₁ y₂ h₁ h₂ => simp only [tmul_add, map_add, h₁, h₂]
  | add x₁ x₂ h₁ h₂ => simp only [map_add, h₁, h₂]

end Cancel

section FlatKer

variable {R : Type uR} [CommRing R] (T : Type uT) [CommRing T] [Algebra R T] [Module.Flat R T]
  {M N : Type uM} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

theorem baseChange_subtype_injective (f : M →ₗ[R] N) :
    Function.Injective ((LinearMap.ker f).subtype.baseChange T) := by
  intro x y h
  have hinj := Module.Flat.lTensor_preserves_injective_linearMap (M := T)
    (LinearMap.ker f).subtype (LinearMap.ker f).injective_subtype
  exact hinj h

theorem exists_baseChange_subtype_eq (f : M →ₗ[R] N) (y : T ⊗[R] M)
    (hy : f.baseChange T y = 0) :
    ∃ x : T ⊗[R] LinearMap.ker f, (LinearMap.ker f).subtype.baseChange T x = y := by
  have h := Module.Flat.lTensor_exact T (LinearMap.exact_subtype_ker_map f)
  exact (h y).mp hy

theorem kerBaseChangeHom_bijective (f : M →ₗ[R] N) :
    Function.Bijective (TwoChartCech.kerBaseChangeHom f T) := by
  constructor
  · intro x y h
    apply baseChange_subtype_injective T f
    rw [← TwoChartCech.kerBaseChangeHom_apply_coe, ← TwoChartCech.kerBaseChangeHom_apply_coe, h]
  · rintro ⟨y, hy⟩
    obtain ⟨x, hx⟩ := exists_baseChange_subtype_eq T f y hy
    exact ⟨x, Subtype.ext (by rw [TwoChartCech.kerBaseChangeHom_apply_coe, hx])⟩

noncomputable def kerEquiv (f : M →ₗ[R] N) :
    T ⊗[R] LinearMap.ker f ≃ₗ[T] LinearMap.ker (f.baseChange T) :=
  LinearEquiv.ofBijective _ (kerBaseChangeHom_bijective T f)

@[scoped simp] theorem kerEquiv_apply_coe (f : M →ₗ[R] N) (x : T ⊗[R] LinearMap.ker f) :
    (kerEquiv T f x : T ⊗[R] M) = (LinearMap.ker f).subtype.baseChange T x := by
  simp [kerEquiv, TwoChartCech.kerBaseChangeHom_apply_coe]

end FlatKer

section Key

variable (R : Type uR) (S : Type uR) (B : Type uT) [CommRing R] [CommRing S] [CommRing B]
  [Algebra R S] [Algebra R B] [Algebra S B] [IsScalarTower R S B] [Module.Flat R S]
  {M N : Type uM} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

theorem key (f : M →ₗ[R] N) (w : B ⊗[S] (S ⊗[R] LinearMap.ker f)) :
    ((LinearMap.ker f).subtype.baseChange B)
        (AlgebraTensorModule.cancelBaseChange R S B B (LinearMap.ker f) w) =
      AlgebraTensorModule.cancelBaseChange R S B B M
        ↑(TwoChartCech.kerBaseChangeHom (f.baseChange S) B
          (LinearEquiv.baseChange S B _ _ (kerEquiv S f) w)) := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul b t =>
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul s k =>
      simp [LinearEquiv.baseChange_tmul, TwoChartCech.kerBaseChangeHom_apply_coe,
        LinearMap.baseChange_tmul, AlgebraTensorModule.cancelBaseChange_tmul]
    | add t₁ t₂ h₁ h₂ => simp only [tmul_add, map_add, Submodule.coe_add, h₁, h₂]
  | add w₁ w₂ h₁ h₂ => simp only [map_add, Submodule.coe_add, h₁, h₂]

end Key

theorem subsingleton_tensor {R : Type*} [CommRing R] (T : Type*) [CommRing T] [Algebra R T]
    (M : Type*) [AddCommGroup M] [Module R M] [Subsingleton M] : Subsingleton (T ⊗[R] M) := by
  refine ⟨fun x y => ?_⟩
  have h : ∀ z : T ⊗[R] M, z = 0 := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => rfl
    | tmul t m => rw [Subsingleton.elim m 0, tmul_zero]
    | add a b ha hb => rw [ha, hb, add_zero]
  rw [h x, h y]

end ProjectiveKernelLocalization
p2m_reactivate "FermatProofs.S_Module_Flat_projective_ker_baseChange_of_isLocalizationAway_of_ker_baseChange_le_range.ProjectiveKernelLocalization"

open ProjectiveKernelLocalization in

theorem solution
    {R : Type u} [CommRing R] [IsNoetherianRing R]
    (C : ℕ → Type u) [∀ i, AddCommGroup (C i)] [∀ i, Module R (C i)] [∀ i, Module.Flat R (C i)]
    (d : ∀ i, C i →ₗ[R] C (i + 1)) (hdd : ∀ i, d (i + 1) ∘ₗ d i = 0)
    (n : ℕ) (hbd : ∀ i, n ≤ i → Subsingleton (C i))
    (hfin0 : Module.Finite R (LinearMap.ker (d 0)))
    (g : R) (S : Type u) [CommRing S] [Algebra R S] [IsLocalization.Away g S]
    (hex : ∀ i : ℕ, LinearMap.ker ((d (i + 1)).baseChange S) ≤ LinearMap.range ((d i).baseChange S))
    (A : Type u) [CommRing A] [Algebra R A] (hA : IsUnit (algebraMap R A g)) :
    Module.Finite A (LinearMap.ker ((d 0).baseChange A)) ∧
      Module.Projective A (LinearMap.ker ((d 0).baseChange A)) ∧
      (∀ i : ℕ, LinearMap.ker ((d (i + 1)).baseChange A) ≤ LinearMap.range ((d i).baseChange A)) ∧
      Function.Bijective (TwoChartCech.kerBaseChangeHom (d 0) A) := by
  classical

  haveI : Module.Flat R S := IsLocalization.flat S (Submonoid.powers g)
  haveI : IsNoetherianRing S :=
    IsLocalization.isNoetherianRing (Submonoid.powers g) S inferInstance
  letI : Algebra S A := (IsLocalization.Away.lift g (g := algebraMap R A) hA).toAlgebra
  haveI : IsScalarTower R S A :=
    IsScalarTower.of_algebraMap_eq fun x =>
      (IsLocalization.Away.lift_eq g (g := algebraMap R A) hA x).symm

  have hdd' : ∀ i, (d (i + 1)).baseChange S ∘ₗ (d i).baseChange S = 0 := fun i => by
    rw [← LinearMap.baseChange_comp, hdd, LinearMap.baseChange_zero]
  have hbd' : ∀ i, n ≤ i → Subsingleton (S ⊗[R] C i) := fun i hi => by
    haveI := hbd i hi
    exact subsingleton_tensor S (C i)
  obtain ⟨hflat', hbij', hex'⟩ :=
    Module.Flat.flat_ker_and_bijective_kerBaseChangeHom_of_forall_ker_le_range (R := S)
      (fun i => S ⊗[R] C i) (fun i => (d i).baseChange S) hdd' n hbd' hex

  have hexA : ∀ i : ℕ,
      LinearMap.ker ((d (i + 1)).baseChange A) ≤ LinearMap.range ((d i).baseChange A) :=
    fun i => ker_le_range_transport
      (AlgebraTensorModule.cancelBaseChange R S A A (C i))
      (AlgebraTensorModule.cancelBaseChange R S A A (C (i + 1)))
      (AlgebraTensorModule.cancelBaseChange R S A A (C (i + 1 + 1)))
      (((d i).baseChange S).baseChange A) (((d (i + 1)).baseChange S).baseChange A)
      ((d i).baseChange A) ((d (i + 1)).baseChange A)
      (cancelBaseChange_baseChange_baseChange R S A (d i))
      (cancelBaseChange_baseChange_baseChange R S A (d (i + 1))) (hex' A i)

  have hψ : Function.Bijective (TwoChartCech.kerBaseChangeHom ((d 0).baseChange S) A) := hbij' A
  have hbijA : Function.Bijective (TwoChartCech.kerBaseChangeHom (d 0) A) := by
    constructor
    · intro x y hxy
      obtain ⟨wx, rfl⟩ :=
        (AlgebraTensorModule.cancelBaseChange R S A A (LinearMap.ker (d 0))).surjective x
      obtain ⟨wy, rfl⟩ :=
        (AlgebraTensorModule.cancelBaseChange R S A A (LinearMap.ker (d 0))).surjective y
      have h1 := congrArg Subtype.val hxy
      rw [TwoChartCech.kerBaseChangeHom_apply_coe, TwoChartCech.kerBaseChangeHom_apply_coe,
        key R S A (d 0), key R S A (d 0)] at h1
      have h2 := hψ.1 (Subtype.val_injective
        ((AlgebraTensorModule.cancelBaseChange R S A A (C 0)).injective h1))
      rw [(LinearEquiv.baseChange S A _ _ (kerEquiv S (d 0))).injective h2]
    · rintro ⟨y, hy⟩
      obtain ⟨y₁, rfl⟩ := (AlgebraTensorModule.cancelBaseChange R S A A (C 0)).surjective y
      have hy₁ : ((d 0).baseChange S).baseChange A y₁ = 0 := by
        rw [LinearMap.mem_ker, ← cancelBaseChange_baseChange_baseChange R S A (d 0) y₁,
          LinearEquiv.map_eq_zero_iff] at hy
        exact hy
      obtain ⟨z, hz⟩ := hψ.2 ⟨y₁, hy₁⟩
      obtain ⟨w, rfl⟩ := (LinearEquiv.baseChange S A _ _ (kerEquiv S (d 0))).surjective z
      refine ⟨AlgebraTensorModule.cancelBaseChange R S A A (LinearMap.ker (d 0)) w, Subtype.ext ?_⟩
      rw [TwoChartCech.kerBaseChangeHom_apply_coe, key R S A (d 0), hz]

  have hfinA : Module.Finite A (LinearMap.ker ((d 0).baseChange A)) := by
    haveI := hfin0
    exact Module.Finite.equiv (LinearEquiv.ofBijective (TwoChartCech.kerBaseChangeHom (d 0) A) hbijA)
  have hprojS : Module.Projective S (LinearMap.ker ((d 0).baseChange S)) := by
    haveI : Module.Flat S (LinearMap.ker ((d 0).baseChange S)) := hflat'
    haveI : Module.Finite S (S ⊗[R] LinearMap.ker (d 0)) := by
      haveI := hfin0
      infer_instance
    haveI : Module.Finite S (LinearMap.ker ((d 0).baseChange S)) :=
      Module.Finite.of_surjective (TwoChartCech.kerBaseChangeHom (d 0) S)
        (kerBaseChangeHom_bijective S (d 0)).2
    haveI := Module.finitePresentation_of_finite S (LinearMap.ker ((d 0).baseChange S))
    exact Module.Flat.projective_of_finitePresentation (R := S)
      (M := LinearMap.ker ((d 0).baseChange S))
  have hprojA : Module.Projective A (LinearMap.ker ((d 0).baseChange A)) := by
    haveI := hprojS
    haveI : Module.Projective A (A ⊗[S] LinearMap.ker ((d 0).baseChange S)) :=
      Module.Projective.tensorProduct
    exact Module.Projective.of_equiv
      (((LinearEquiv.baseChange S A _ _ (kerEquiv S (d 0))).symm.trans
        (AlgebraTensorModule.cancelBaseChange R S A A (LinearMap.ker (d 0)))).trans
        (LinearEquiv.ofBijective (TwoChartCech.kerBaseChangeHom (d 0) A) hbijA))
  exact ⟨hfinA, hprojA, hexA, hbijA⟩
end S_Module_Flat_projective_ker_baseChange_of_isLocalizationAway_of_ker_baseChange_le_range
end FermatProofs
end
section

set_option autoImplicit false

universe u

open TensorProduct

theorem Module.Flat.projective_ker_baseChange_of_isLocalizationAway_of_ker_baseChange_le_range
    {R : Type u} [CommRing R] [IsNoetherianRing R]
    (C : ℕ → Type u) [∀ i, AddCommGroup (C i)] [∀ i, Module R (C i)] [∀ i, Module.Flat R (C i)]
    (d : ∀ i, C i →ₗ[R] C (i + 1)) (hdd : ∀ i, d (i + 1) ∘ₗ d i = 0)
    (n : ℕ) (hbd : ∀ i, n ≤ i → Subsingleton (C i))
    (hfin0 : Module.Finite R (LinearMap.ker (d 0)))
    (g : R) (S : Type u) [CommRing S] [Algebra R S] [IsLocalization.Away g S]
    (hex : ∀ i : ℕ, LinearMap.ker ((d (i + 1)).baseChange S) ≤ LinearMap.range ((d i).baseChange S))
    (A : Type u) [CommRing A] [Algebra R A] (hA : IsUnit (algebraMap R A g)) :
    Module.Finite A (LinearMap.ker ((d 0).baseChange A)) ∧
      Module.Projective A (LinearMap.ker ((d 0).baseChange A)) ∧
      (∀ i : ℕ, LinearMap.ker ((d (i + 1)).baseChange A) ≤ LinearMap.range ((d i).baseChange A)) ∧
      Function.Bijective (TwoChartCech.kerBaseChangeHom (d 0) A) := by p2m_exact_reverting @_root_.FermatProofs.S_Module_Flat_projective_ker_baseChange_of_isLocalizationAway_of_ker_baseChange_le_range.solution
end
section
namespace FermatProofs.S_Module_exists_forall_isUnit_rankAtStalk_baseChange_eq_finrank_residueField_tensor

set_option autoImplicit false

universe u

open TensorProduct

theorem solution
    {R : Type u} [CommRing R] [IsNoetherianRing R]
    (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M]
    (𝔭 : PrimeSpectrum R) (g : R) (hg : g ∉ 𝔭.asIdeal)
    (hproj : ∀ (A : Type u) [CommRing A] [Algebra R A], IsUnit (algebraMap R A g) → Module.Projective A (A ⊗[R] M)) :
    ∃ g' : R, g' ∉ 𝔭.asIdeal ∧
      (∀ (A : Type u) [CommRing A] [Algebra R A], IsUnit (algebraMap R A g') → IsUnit (algebraMap R A g)) ∧
      ∀ (A : Type u) [CommRing A] [Algebra R A], IsUnit (algebraMap R A g') →
        ∀ 𝔮 : PrimeSpectrum A,
          Module.rankAtStalk (A ⊗[R] M) 𝔮 =
            Module.finrank 𝔭.asIdeal.ResidueField (𝔭.asIdeal.ResidueField ⊗[R] M) := by
  classical

  let S := Localization.Away g
  haveI : IsNoetherianRing S := IsLocalization.isNoetherianRing (Submonoid.powers g) S inferInstance
  haveI : Module.Projective S (S ⊗[R] M) := hproj S (IsLocalization.Away.algebraMap_isUnit g)
  haveI : Module.Finite S (S ⊗[R] M) := inferInstance
  haveI : Module.FinitePresentation S (S ⊗[R] M) := Module.finitePresentation_of_finite S _
  haveI : Module.Flat S (S ⊗[R] M) := inferInstance
  have hlc : IsLocallyConstant (Module.rankAtStalk (R := S) (S ⊗[R] M)) := Module.isLocallyConstant_rankAtStalk

  have hdisj : Disjoint (Submonoid.powers g : Set R) ↑𝔭.asIdeal :=
    (Ideal.disjoint_powers_iff_notMem_of_isPrime (I := 𝔭.asIdeal) g).mpr hg
  let 𝔭S : PrimeSpectrum S := ⟨Ideal.map (algebraMap R S) 𝔭.asIdeal,
    IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers g) S 𝔭.asIdeal 𝔭.isPrime hdisj⟩
  have h𝔭S : PrimeSpectrum.comap (algebraMap R S) 𝔭S = 𝔭 :=
    PrimeSpectrum.ext (IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers g) S 𝔭.isPrime hdisj)

  set c : ℕ := Module.rankAtStalk (S ⊗[R] M) 𝔭S with hc
  have hUopen : IsOpen {q : PrimeSpectrum S | Module.rankAtStalk (S ⊗[R] M) q = c} := hlc.isOpen_fiber c
  have hemb : Topology.IsOpenEmbedding (PrimeSpectrum.comap (algebraMap R S)) :=
    PrimeSpectrum.localization_away_isOpenEmbedding S g
  have hVopen : IsOpen (PrimeSpectrum.comap (algebraMap R S) '' {q : PrimeSpectrum S | Module.rankAtStalk (S ⊗[R] M) q = c}) :=
    hemb.isOpenMap _ hUopen
  have h𝔭V : 𝔭 ∈ PrimeSpectrum.comap (algebraMap R S) '' {q : PrimeSpectrum S | Module.rankAtStalk (S ⊗[R] M) q = c} :=
    ⟨𝔭S, rfl, h𝔭S⟩
  obtain ⟨_, ⟨g₁, rfl⟩, hg₁𝔭, hD⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open h𝔭V hVopen
  have hg₁ : g₁ ∉ 𝔭.asIdeal := (PrimeSpectrum.mem_basicOpen g₁ 𝔭).mp hg₁𝔭
  have hnotin : g * g₁ ∉ 𝔭.asIdeal := by
    intro hmem
    rcases 𝔭.isPrime.mem_or_mem hmem with h1 | h1
    · exact hg h1
    · exact hg₁ h1

  have main : ∀ (A : Type u) [CommRing A] [Algebra R A], IsUnit (algebraMap R A (g * g₁)) →
      ∀ 𝔮 : PrimeSpectrum A, Module.rankAtStalk (A ⊗[R] M) 𝔮 = c := by
    intro A _ _ hu 𝔮
    rw [map_mul] at hu
    have hug : IsUnit (algebraMap R A g) := isUnit_of_mul_isUnit_left hu
    have hu₁ : IsUnit (algebraMap R A g₁) := isUnit_of_mul_isUnit_right hu
    letI : Algebra S A := (IsLocalization.Away.lift g (g := algebraMap R A) hug).toAlgebra
    haveI : IsScalarTower R S A :=
      IsScalarTower.of_algebraMap_eq fun r => (IsLocalization.Away.lift_eq g hug r).symm
    have e : A ⊗[S] (S ⊗[R] M) ≃ₗ[A] A ⊗[R] M := TensorProduct.AlgebraTensorModule.cancelBaseChange R S A A M
    rw [← congrFun (Module.rankAtStalk_eq_of_equiv e) 𝔮, Module.rankAtStalk_baseChange]

    have hq : PrimeSpectrum.comap (algebraMap R A) 𝔮 ∈ (PrimeSpectrum.basicOpen g₁ : Set (PrimeSpectrum R)) := by
      refine (PrimeSpectrum.mem_basicOpen g₁ _).mpr ?_
      intro hmem
      exact 𝔮.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hmem hu₁)
    obtain ⟨q, hqc, hqeq⟩ := hD hq
    have hcomap : PrimeSpectrum.comap (algebraMap R S) (PrimeSpectrum.comap (algebraMap S A) 𝔮) =
        PrimeSpectrum.comap (algebraMap R A) 𝔮 := by
      apply PrimeSpectrum.ext
      simp only [PrimeSpectrum.comap_asIdeal]
      rw [Ideal.comap_comap, ← IsScalarTower.algebraMap_eq R S A]
    have hqq : q = PrimeSpectrum.comap (algebraMap S A) 𝔮 := hemb.injective (hqeq.trans hcomap.symm)
    rw [← hqq]
    exact hqc
  refine ⟨g * g₁, hnotin, ?_, ?_⟩
  · intro A _ _ hu
    rw [map_mul] at hu
    exact isUnit_of_mul_isUnit_left hu
  · intro A _ _ hu 𝔮
    rw [main A hu 𝔮]

    have hκu : IsUnit (algebraMap R 𝔭.asIdeal.ResidueField (g * g₁)) := by
      rw [isUnit_iff_ne_zero, Ne, Ideal.algebraMap_residueField_eq_zero]
      exact hnotin
    have h1 := main 𝔭.asIdeal.ResidueField hκu ⟨⊥, Ideal.isPrime_bot⟩
    rw [congrFun (Module.rankAtStalk_eq_finrank_of_free (R := 𝔭.asIdeal.ResidueField)
      (M := 𝔭.asIdeal.ResidueField ⊗[R] M)) _] at h1
    simpa only [Pi.natCast_apply, Nat.cast_id] using h1.symm
end S_Module_exists_forall_isUnit_rankAtStalk_baseChange_eq_finrank_residueField_tensor
end FermatProofs
end
section

set_option autoImplicit false

universe u

open TensorProduct

theorem Module.exists_forall_isUnit_rankAtStalk_baseChange_eq_finrank_residueField_tensor
    {R : Type u} [CommRing R] [IsNoetherianRing R]
    (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M]
    (𝔭 : PrimeSpectrum R) (g : R) (hg : g ∉ 𝔭.asIdeal)
    (hproj : ∀ (A : Type u) [CommRing A] [Algebra R A], IsUnit (algebraMap R A g) → Module.Projective A (A ⊗[R] M)) :
    ∃ g' : R, g' ∉ 𝔭.asIdeal ∧
      (∀ (A : Type u) [CommRing A] [Algebra R A], IsUnit (algebraMap R A g') → IsUnit (algebraMap R A g)) ∧
      ∀ (A : Type u) [CommRing A] [Algebra R A], IsUnit (algebraMap R A g') →
        ∀ 𝔮 : PrimeSpectrum A,
          Module.rankAtStalk (A ⊗[R] M) 𝔮 =
            Module.finrank 𝔭.asIdeal.ResidueField (𝔭.asIdeal.ResidueField ⊗[R] M) := by p2m_exact_reverting @_root_.FermatProofs.S_Module_exists_forall_isUnit_rankAtStalk_baseChange_eq_finrank_residueField_tensor.solution
end
section
namespace FermatProofs.S_Module_Flat_exists_forall_isUnit_projective_ker_baseChange_of_ker_baseChange_residueField_le_range

set_option autoImplicit false

universe u

open TensorProduct

theorem solution
    {R : Type u} [CommRing R] [IsNoetherianRing R]
    (C : ℕ → Type u) [∀ i, AddCommGroup (C i)] [∀ i, Module R (C i)] [∀ i, Module.Flat R (C i)]
    (d : ∀ i, C i →ₗ[R] C (i + 1)) (hdd : ∀ i, d (i + 1) ∘ₗ d i = 0)
    (n : ℕ) (hbd : ∀ i, n ≤ i → Subsingleton (C i))
    (hfin0 : Module.Finite R (LinearMap.ker (d 0)))
    (hfin : ∀ i, Module.Finite R
      (LinearMap.ker (d (i + 1)) ⧸ (LinearMap.range (d i)).comap (LinearMap.ker (d (i + 1))).subtype))
    (𝔭 : PrimeSpectrum R)
    (exists_place_above₆ : ∀ i : ℕ,
      LinearMap.ker ((d (i + 1)).baseChange 𝔭.asIdeal.ResidueField) ≤
        LinearMap.range ((d i).baseChange 𝔭.asIdeal.ResidueField)) :
    ∃ g : R, g ∉ 𝔭.asIdeal ∧
      ∀ (A : Type u) [CommRing A] [Algebra R A], IsUnit (algebraMap R A g) →
        Module.Finite A (LinearMap.ker ((d 0).baseChange A)) ∧
        Module.Projective A (LinearMap.ker ((d 0).baseChange A)) ∧
        (∀ i : ℕ, LinearMap.ker ((d (i + 1)).baseChange A) ≤ LinearMap.range ((d i).baseChange A)) ∧
        Function.Bijective (TwoChartCech.kerBaseChangeHom (d 0) A) ∧
        (∀ 𝔮 : PrimeSpectrum A,
          Module.rankAtStalk (LinearMap.ker ((d 0).baseChange A)) 𝔮 =
            Module.finrank 𝔭.asIdeal.ResidueField (LinearMap.ker ((d 0).baseChange 𝔭.asIdeal.ResidueField))) := by
  classical
  obtain ⟨g, hg, hexS⟩ :=
    Module.Flat.exists_forall_isUnit_ker_baseChange_le_range_of_ker_baseChange_residueField_le_range
      C d hdd n hbd hfin 𝔭 exists_place_above₆
  have hB2 := fun (A : Type u) [CommRing A] [Algebra R A] (hA : IsUnit (algebraMap R A g)) =>
    Module.Flat.projective_ker_baseChange_of_isLocalizationAway_of_ker_baseChange_le_range
      C d hdd n hbd hfin0 g (Localization.Away g) (hexS (Localization.Away g)) A hA
  haveI := hfin0
  have hproj : ∀ (A : Type u) [CommRing A] [Algebra R A], IsUnit (algebraMap R A g) →
      Module.Projective A (A ⊗[R] LinearMap.ker (d 0)) := by
    intro A _ _ hA
    obtain ⟨-, hP, -, hbij⟩ := hB2 A hA
    exact Module.Projective.of_equiv (LinearEquiv.ofBijective (TwoChartCech.kerBaseChangeHom (d 0) A) hbij).symm
  obtain ⟨g', hg', hunit, hrank⟩ :=
    Module.exists_forall_isUnit_rankAtStalk_baseChange_eq_finrank_residueField_tensor
      (LinearMap.ker (d 0)) 𝔭 g hg hproj
  refine ⟨g', hg', fun A _ _ hA => ?_⟩
  obtain ⟨hf, hP, hex, hbij⟩ := hB2 A (hunit A hA)
  refine ⟨hf, hP, hex, hbij, fun 𝔮 => ?_⟩

  have hκ : IsUnit (algebraMap R 𝔭.asIdeal.ResidueField g) := by
    rw [isUnit_iff_ne_zero, ne_eq, Ideal.algebraMap_residueField_eq_zero]
    exact hg
  obtain ⟨-, -, -, hbijκ⟩ := hB2 𝔭.asIdeal.ResidueField hκ
  rw [← Module.rankAtStalk_eq_of_equiv (LinearEquiv.ofBijective (TwoChartCech.kerBaseChangeHom (d 0) A) hbij),
    hrank A hA 𝔮,
    ← (LinearEquiv.ofBijective (TwoChartCech.kerBaseChangeHom (d 0) 𝔭.asIdeal.ResidueField) hbijκ).finrank_eq]
end S_Module_Flat_exists_forall_isUnit_projective_ker_baseChange_of_ker_baseChange_residueField_le_range
end FermatProofs
end
section

set_option autoImplicit false

universe u

open TensorProduct

theorem Module.Flat.exists_forall_isUnit_projective_ker_baseChange_of_ker_baseChange_residueField_le_range
    {R : Type u} [CommRing R] [IsNoetherianRing R]
    (C : ℕ → Type u) [∀ i, AddCommGroup (C i)] [∀ i, Module R (C i)] [∀ i, Module.Flat R (C i)]
    (d : ∀ i, C i →ₗ[R] C (i + 1)) (hdd : ∀ i, d (i + 1) ∘ₗ d i = 0)
    (n : ℕ) (hbd : ∀ i, n ≤ i → Subsingleton (C i))
    (hfin0 : Module.Finite R (LinearMap.ker (d 0)))
    (hfin : ∀ i, Module.Finite R
      (LinearMap.ker (d (i + 1)) ⧸ (LinearMap.range (d i)).comap (LinearMap.ker (d (i + 1))).subtype))
    (𝔭 : PrimeSpectrum R)
    (exists_place_above₆ : ∀ i : ℕ,
      LinearMap.ker ((d (i + 1)).baseChange 𝔭.asIdeal.ResidueField) ≤
        LinearMap.range ((d i).baseChange 𝔭.asIdeal.ResidueField)) :
    ∃ g : R, g ∉ 𝔭.asIdeal ∧
      ∀ (A : Type u) [CommRing A] [Algebra R A], IsUnit (algebraMap R A g) →
        Module.Finite A (LinearMap.ker ((d 0).baseChange A)) ∧
        Module.Projective A (LinearMap.ker ((d 0).baseChange A)) ∧
        (∀ i : ℕ, LinearMap.ker ((d (i + 1)).baseChange A) ≤ LinearMap.range ((d i).baseChange A)) ∧
        Function.Bijective (TwoChartCech.kerBaseChangeHom (d 0) A) ∧
        (∀ 𝔮 : PrimeSpectrum A,
          Module.rankAtStalk (LinearMap.ker ((d 0).baseChange A)) 𝔮 =
            Module.finrank 𝔭.asIdeal.ResidueField (LinearMap.ker ((d 0).baseChange 𝔭.asIdeal.ResidueField))) := by p2m_exact_reverting @_root_.FermatProofs.S_Module_Flat_exists_forall_isUnit_projective_ker_baseChange_of_ker_baseChange_residueField_le_range.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_ProjSpace_ker_baseChange_le_range_and_finrank_ker_eq_of_point_of_isPullback

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial TensorProduct AlgebraicGeometry.HilbertFunctor

attribute [local instance] MvPolynomial.gradedAlgebra

namespace FibreExactnessOfPoint

section Pull
variable {A : Type u} [CommRing A] {n : ℕ} {Z : Scheme.{u}}
  (ι : Z ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A)) [IsAffineHom ι]
  (B : Type u) [CommRing B] [Algebra A B] {Z' : Scheme.{u}}
  (ι' : Z' ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) B)) [IsAffineHom ι']
  (e : Z' ⟶ Z)

local notation "𝒜A" => MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A
local notation "𝒜B" => MvPolynomial.homogeneousSubmodule (Fin (n + 1)) B

open HomogeneousLocalization

theorem X_eq_mvMapGraded_mul_one (i : Fin (n + 1)) :
    (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) B) = (ProjSpace.mvMapGraded A B n) (MvPolynomial.X i) * 1 := by
  rw [ProjSpace.mvMapGraded_X, mul_one]

theorem one_mem_zero : (1 : MvPolynomial (Fin (n + 1)) B) ∈ (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) B) 0 :=
  SetLike.one_mem_graded _

noncomputable def toB (i : Fin (n + 1)) : Away 𝒜A (MvPolynomial.X i) →+* Away 𝒜B (MvPolynomial.X i) :=
  (awayMap 𝒜B (one_mem_zero (n := n) B) (X_eq_mvMapGraded_mul_one (A := A) B i)).comp
    (Away.map (ProjSpace.mvMapGraded A B n) (MvPolynomial.X i))

theorem toB_ratio (i j : Fin (n + 1)) : toB (A := A) B i (ProjSpace.ratio A n i j) = ProjSpace.ratio B n i j := by
  apply HomogeneousLocalization.val_injective
  rw [toB, RingHom.comp_apply, ProjSpace.ratio, Away.map_mk]
  rw [Away.mk, val_awayMap_mk, ProjSpace.ratio, Away.val_mk, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  exact ⟨1, by simp [ProjSpace.mvMapGraded_X]⟩

theorem restrictFun_app_pullAway (hcomp : e ≫ ι = ι' ≫ ProjSpace.map A B n) (i : Fin (n + 1))
    (a : Away 𝒜A (MvPolynomial.X i)) {W' : Z'.Opens}
    (h₁ : W' ≤ e ⁻¹ᵁ ProjSpace.pullbackChart ι i) (h₂ : W' ≤ ProjSpace.pullbackChart ι' i) :
    ProjSpace.restrictFun h₁ ((e.app (ProjSpace.pullbackChart ι i)).hom
        ((ι.app (Proj.basicOpen 𝒜A (MvPolynomial.X i))).hom ((Proj.awayToSection 𝒜A (MvPolynomial.X i)).hom a)))
      = ProjSpace.restrictFun h₂ ((ι'.app (Proj.basicOpen 𝒜B (MvPolynomial.X i))).hom
          ((Proj.awayToSection 𝒜B (MvPolynomial.X i)).hom (toB (A := A) B i a))) := by

  have s1 : (e.app (ProjSpace.pullbackChart ι i)).hom
      ((ι.app (Proj.basicOpen 𝒜A (MvPolynomial.X i))).hom ((Proj.awayToSection 𝒜A (MvPolynomial.X i)).hom a))
      = ((e ≫ ι).app (Proj.basicOpen 𝒜A (MvPolynomial.X i))).hom ((Proj.awayToSection 𝒜A (MvPolynomial.X i)).hom a) := by
    rfl
  rw [s1]
  have s2 := Scheme.Hom.congr_app hcomp (Proj.basicOpen 𝒜A (MvPolynomial.X i))
  rw [s2]
  change ProjSpace.restrictFun h₁ ((Z'.presheaf.map _).hom
      ((ι'.app ((ProjSpace.map A B n) ⁻¹ᵁ Proj.basicOpen 𝒜A (MvPolynomial.X i))).hom
        (((ProjSpace.map A B n).app (Proj.basicOpen 𝒜A (MvPolynomial.X i))).hom
          ((Proj.awayToSection 𝒜A (MvPolynomial.X i)).hom a)))) = _

  have s3 : ((ProjSpace.map A B n).app (Proj.basicOpen 𝒜A (MvPolynomial.X i))).hom
      ((Proj.awayToSection 𝒜A (MvPolynomial.X i)).hom a)
      = (Proj.awayToSection 𝒜B ((ProjSpace.mvMapGraded A B n) (MvPolynomial.X i))).hom
          (Away.map (ProjSpace.mvMapGraded A B n) (MvPolynomial.X i) a) := by
    have := Proj.awayToSection_comp_appLE (ProjSpace.mvMapGraded A B n) (ProjSpace.irrelevant_le_map_mvMapGraded A B n)
      (ProjSpace.X_mem_one A n i)
    have h := congrArg (fun ψ => ψ.hom a) this
    simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom] at h
    have h' : ((ProjSpace.map A B n).appLE (Proj.basicOpen 𝒜A (MvPolynomial.X i))
        ((ProjSpace.map A B n) ⁻¹ᵁ Proj.basicOpen 𝒜A (MvPolynomial.X i)) le_rfl).hom
        ((Proj.awayToSection 𝒜A (MvPolynomial.X i)).hom a)
        = (Proj.awayToSection 𝒜B ((ProjSpace.mvMapGraded A B n) (MvPolynomial.X i))).hom
          (Away.map (ProjSpace.mvMapGraded A B n) (MvPolynomial.X i) a) := h
    rw [Scheme.Hom.appLE_eq_app] at h'
    exact h'
  rw [s3]

  have s4 := congrArg (fun ψ => ψ.hom (Away.map (ProjSpace.mvMapGraded A B n) (MvPolynomial.X i) a))
    (Proj.awayMap_awayToSection 𝒜B (one_mem_zero (n := n) B) (X_eq_mvMapGraded_mul_one (A := A) B i))
  simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom] at s4

  have s5 : (Proj.awayToSection 𝒜B (MvPolynomial.X i)).hom (toB (A := A) B i a)
      = ((Proj 𝒜B).presheaf.map (homOfLE (Proj.basicOpen_mono 𝒜B _ _
          ⟨_, X_eq_mvMapGraded_mul_one (A := A) B i⟩)).op).hom
        ((Proj.awayToSection 𝒜B ((ProjSpace.mvMapGraded A B n) (MvPolynomial.X i))).hom
          (Away.map (ProjSpace.mvMapGraded A B n) (MvPolynomial.X i) a)) := by
    rw [toB, RingHom.comp_apply]
    exact s4
  rw [s5]

  have s6 := congrArg (fun ψ => ψ.hom ((Proj.awayToSection 𝒜B ((ProjSpace.mvMapGraded A B n) (MvPolynomial.X i))).hom
          (Away.map (ProjSpace.mvMapGraded A B n) (MvPolynomial.X i) a)))
    (ι'.naturality (homOfLE (Proj.basicOpen_mono 𝒜B _ _ ⟨_, X_eq_mvMapGraded_mul_one (A := A) B i⟩)).op)
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at s6
  rw [s6]

  show (Z'.presheaf.map _ ≫ Z'.presheaf.map _).hom _ = (Z'.presheaf.map _ ≫ Z'.presheaf.map _).hom _
  rw [← Functor.map_comp, ← Functor.map_comp]
  rfl

theorem restrictFun_app_frameUnit (hcomp : e ≫ ι = ι' ≫ ProjSpace.map A B n) (i j : Fin (n + 1)) {W' : Z'.Opens}
    (h₁ : W' ≤ e ⁻¹ᵁ ProjSpace.pullbackChart ι i) (h₂ : W' ≤ ProjSpace.pullbackChart ι' i) :
    ProjSpace.restrictFun h₁ ((e.app (ProjSpace.pullbackChart ι i)).hom (ProjSpace.frameUnit ι i j))
      = ProjSpace.restrictFun h₂ (ProjSpace.frameUnit ι' i j) := by
  rw [ProjSpace.frameUnit, ProjSpace.frameUnit, restrictFun_app_pullAway ι B ι' e hcomp i _ h₁ h₂, toB_ratio]

theorem restrictFun_app_eq {U V : Z.Opens} (hVU : V ≤ U) {W' : Z'.Opens} (h₁ : W' ≤ e ⁻¹ᵁ V) (h₂ : W' ≤ e ⁻¹ᵁ U)
    (x : Γ(Z, U)) :
    ProjSpace.restrictFun h₁ ((e.app V).hom (ProjSpace.restrictFun hVU x)) = ProjSpace.restrictFun h₂ ((e.app U).hom x) := by
  have := congrArg (fun ψ => ψ.hom x) (e.naturality (homOfLE hVU).op)
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at this
  erw [this]
  show (Z'.presheaf.map _ ≫ Z'.presheaf.map _).hom _ = (Z'.presheaf.map _).hom _
  rw [← Functor.map_comp]
  rfl

theorem preimage_pullbackChart (hcomp : e ≫ ι = ι' ≫ ProjSpace.map A B n) (j : Fin (n + 1)) :
    e ⁻¹ᵁ ProjSpace.pullbackChart ι j = ProjSpace.pullbackChart ι' j := by
  rw [ProjSpace.pullbackChart_eq, ProjSpace.pullbackChart_eq, ← Scheme.Hom.comp_preimage, hcomp,
    Scheme.Hom.comp_preimage, ProjSpace.map_preimage_basicOpen_X]

theorem preimage_inter (hcomp : e ≫ ι = ι' ≫ ProjSpace.map A B n) {i : ℕ} (s : (ProjSpace.stdCoverPullback ι).Idx i) :
    e ⁻¹ᵁ (ProjSpace.stdCoverPullback ι).inter s = (ProjSpace.stdCoverPullback ι').inter s := by
  show e ⁻¹ᵁ (⨅ j, (ProjSpace.stdCoverPullback ι).U (s.1 j)) = ⨅ j, (ProjSpace.stdCoverPullback ι').U (s.1 j)
  rw [Scheme.OrderedAffineCover.preimage_iInf_fin]
  congr 1
  funext j
  rw [ProjSpace.stdCoverPullback_U, ProjSpace.stdCoverPullback_U, ProjSpace.stdCover_U, ProjSpace.stdCover_U,
    ← Scheme.Hom.comp_preimage, hcomp, Scheme.Hom.comp_preimage, ProjSpace.map_preimage_basicOpen_X]

theorem toB_mk (i : Fin (n + 1)) (d : ℕ) (F : MvPolynomial (Fin (n + 1)) A) (hF : F ∈ 𝒜A d) :
    toB (A := A) B i (HomogeneousLocalization.mk
      ({ deg := d, num := ⟨F, hF⟩,
         den := ⟨MvPolynomial.X i ^ d, (MvPolynomial.mem_homogeneousSubmodule d _).mpr (MvPolynomial.isHomogeneous_X_pow i d)⟩,
         den_mem := ⟨d, rfl⟩ } : NumDenSameDeg 𝒜A (Submonoid.powers (MvPolynomial.X i))))
    = HomogeneousLocalization.mk
      ({ deg := d, num := ⟨MvPolynomial.map (algebraMap A B) F, ((MvPolynomial.mem_homogeneousSubmodule d F).mp hF).map _⟩,
         den := ⟨MvPolynomial.X i ^ d, (MvPolynomial.mem_homogeneousSubmodule d _).mpr (MvPolynomial.isHomogeneous_X_pow i d)⟩,
         den_mem := ⟨d, rfl⟩ } : NumDenSameDeg 𝒜B (Submonoid.powers (MvPolynomial.X i))) := by
  have step : Away.map (ProjSpace.mvMapGraded A B n) (MvPolynomial.X i) (HomogeneousLocalization.mk
      ({ deg := d, num := ⟨F, hF⟩,
         den := ⟨MvPolynomial.X i ^ d, (MvPolynomial.mem_homogeneousSubmodule d _).mpr (MvPolynomial.isHomogeneous_X_pow i d)⟩,
         den_mem := ⟨d, rfl⟩ } : NumDenSameDeg 𝒜A (Submonoid.powers (MvPolynomial.X i))))
      = HomogeneousLocalization.mk
        ({ deg := d, num := ⟨(ProjSpace.mvMapGraded A B n) F, Graded.map_mem _ hF⟩,
           den := ⟨(ProjSpace.mvMapGraded A B n) (MvPolynomial.X i) ^ d, by
             rw [ProjSpace.mvMapGraded_X]
             exact (MvPolynomial.mem_homogeneousSubmodule d _).mpr (MvPolynomial.isHomogeneous_X_pow i d)⟩,
           den_mem := ⟨d, rfl⟩ } : NumDenSameDeg 𝒜B (Submonoid.powers ((ProjSpace.mvMapGraded A B n) (MvPolynomial.X i)))) := by
    apply HomogeneousLocalization.val_injective
    rw [Away.map, HomogeneousLocalization.map_mk, HomogeneousLocalization.val_mk, HomogeneousLocalization.val_mk,
      Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    exact ⟨1, by simp [map_pow]⟩
  apply HomogeneousLocalization.val_injective
  rw [toB, RingHom.comp_apply, step, val_awayMap_mk, HomogeneousLocalization.val_mk]
  simp only [one_pow, mul_one]
  rfl

end Pull

theorem subsingleton_HSucc_iff {R : Type u} [CommRing R] {V : Scheme.{u}} {π : V ⟶ Spec (.of R)}
    (F : OModulePresheaf π) (K : V.OrderedAffineCover) (i : ℕ) :
    Subsingleton (F.HSucc K i) ↔ LinearMap.ker (F.d K (i + 1)) ≤ LinearMap.range (F.d K i) := by
  constructor
  · intro h x hx
    have : (Submodule.Quotient.mk ⟨x, hx⟩ : F.HSucc K i) = 0 := Subsingleton.elim _ _
    rw [Submodule.Quotient.mk_eq_zero] at this
    exact this
  · intro h
    refine ⟨fun a b => ?_⟩
    induction a using Submodule.Quotient.induction_on with | _ a =>
    induction b using Submodule.Quotient.induction_on with | _ b =>
    rw [Submodule.Quotient.eq]
    show (a - b).1 ∈ LinearMap.range (F.d K i)
    exact h (a - b).2

end FibreExactnessOfPoint

open FibreExactnessOfPoint in
set_option maxHeartbeats 3200000 in
theorem solution
    {A₀ : Type u} [CommRing A₀] {n : ℕ} {Z₀ : Scheme.{u}}
    (ι₀ : Z₀ ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A₀)) [IsClosedImmersion ι₀]
    (K : Type u) [Field K] [Algebra A₀ K] {ZK : Scheme.{u}}
    (ιK : ZK ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K)) [IsClosedImmersion ιK]
    (e : ZK ⟶ Z₀)
    (hpb : IsPullback e (ιK ≫ ProjSpace.π K n) (ι₀ ≫ ProjSpace.π A₀ n) (Spec.map (CommRingCat.ofHom (algebraMap A₀ K))))
    (hcomp : e ≫ ι₀ = ιK ≫ ProjSpace.map A₀ K n) (d : ℕ)
    (Θ₀ : ↥(MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A₀ d) →ₗ[A₀] (ProjSpace.twist (ι₀ ≫ ProjSpace.π A₀ n) ι₀ d).cochain (ProjSpace.stdCoverPullback ι₀) 0)
    (hΘ₀ : ∀ (F : MvPolynomial (Fin (n + 1)) A₀) (hF : F.IsHomogeneous d) (s : (ProjSpace.stdCoverPullback ι₀).Idx 0) (i : Fin (n + 1)),
      (Θ₀ ⟨F, (MvPolynomial.mem_homogeneousSubmodule d F).mpr hF⟩ s).val i =
        ProjSpace.restrictFun
          (inf_le_right : (ProjSpace.stdCoverPullback ι₀).inter s ⊓ ProjSpace.pullbackChart ι₀ i ≤ ProjSpace.pullbackChart ι₀ i)
          ((ι₀.app (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A₀) (MvPolynomial.X i)))
                (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A₀) (MvPolynomial.X i)
                  (HomogeneousLocalization.mk
                    { deg := d
                      num := ⟨F, (MvPolynomial.mem_homogeneousSubmodule d F).mpr hF⟩
                      den := ⟨MvPolynomial.X i ^ d, (MvPolynomial.mem_homogeneousSubmodule d _).mpr
                        (MvPolynomial.isHomogeneous_X_pow i d)⟩
                      den_mem := ⟨d, rfl⟩ }))))
    (h : ℕ → ℕ) (q : Point K n h)
    (hq : ∀ (F : MvPolynomial (Fin (n + 1)) K) (hF : F.IsHomogeneous d),
      (F ∈ q.I ↔ ∀ i : Fin (n + 1), ((ιK.app (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K) (MvPolynomial.X i)))
                (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K) (MvPolynomial.X i)
                  (HomogeneousLocalization.mk
                    { deg := d
                      num := ⟨F, (MvPolynomial.mem_homogeneousSubmodule d F).mpr hF⟩
                      den := ⟨MvPolynomial.X i ^ d, (MvPolynomial.mem_homogeneousSubmodule d _).mpr
                        (MvPolynomial.isHomogeneous_X_pow i d)⟩
                      den_mem := ⟨d, rfl⟩ }))) = 0))
    (ha : ∀ i : ℕ, Subsingleton ((ProjSpace.twist (ιK ≫ ProjSpace.π K n) ιK d).HSucc (ProjSpace.stdCoverPullback ιK) i))
    (hb : ∀ c ∈ (ProjSpace.twist (ιK ≫ ProjSpace.π K n) ιK d).H0 (ProjSpace.stdCoverPullback ιK),
      ∃ (F : MvPolynomial (Fin (n + 1)) K) (hF : F.IsHomogeneous d),
        ∀ (s : (ProjSpace.stdCoverPullback ιK).Idx 0) (i : Fin (n + 1)),
          (c s).val i =
            ProjSpace.restrictFun
              (inf_le_right : (ProjSpace.stdCoverPullback ιK).inter s ⊓ ProjSpace.pullbackChart ιK i ≤ ProjSpace.pullbackChart ιK i)
              ((ιK.app (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K) (MvPolynomial.X i)))
                (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K) (MvPolynomial.X i)
                  (HomogeneousLocalization.mk
                    { deg := d
                      num := ⟨F, (MvPolynomial.mem_homogeneousSubmodule d F).mpr hF⟩
                      den := ⟨MvPolynomial.X i ^ d, (MvPolynomial.mem_homogeneousSubmodule d _).mpr
                        (MvPolynomial.isHomogeneous_X_pow i d)⟩
                      den_mem := ⟨d, rfl⟩ })))) :
    (∀ i : ℕ, LinearMap.ker (((ProjSpace.twist (ι₀ ≫ ProjSpace.π A₀ n) ι₀ d).d (ProjSpace.stdCoverPullback ι₀) (i + 1)).baseChange K) ≤
      LinearMap.range (((ProjSpace.twist (ι₀ ≫ ProjSpace.π A₀ n) ι₀ d).d (ProjSpace.stdCoverPullback ι₀) i).baseChange K)) ∧
    LinearMap.ker (((ProjSpace.twist (ι₀ ≫ ProjSpace.π A₀ n) ι₀ d).d (ProjSpace.stdCoverPullback ι₀) 0).baseChange K) ≤ LinearMap.range (Θ₀.baseChange K) ∧
    Module.finrank K (LinearMap.ker (((ProjSpace.twist (ι₀ ≫ ProjSpace.π A₀ n) ι₀ d).d (ProjSpace.stdCoverPullback ι₀) 0).baseChange K)) = h d := by
  classical
  obtain ⟨ε, hεd, hεval⟩ := AlgebraicGeometry.ProjSpace.exists_linearEquiv_baseChange_cochain_twist_of_isPullback ι₀ K ιK e hpb hcomp d
  have hεd' : ∀ (i : ℕ) (y), ε (i + 1) (((ProjSpace.twist (ι₀ ≫ ProjSpace.π A₀ n) ι₀ d).d (ProjSpace.stdCoverPullback ι₀) i).baseChange K y) = (ProjSpace.twist (ιK ≫ ProjSpace.π K n) ιK d).d (ProjSpace.stdCoverPullback ιK) i (ε i y) :=
    fun i y => LinearMap.congr_fun (hεd i) y

  have hi : ∀ i : ℕ, LinearMap.ker (((ProjSpace.twist (ι₀ ≫ ProjSpace.π A₀ n) ι₀ d).d (ProjSpace.stdCoverPullback ι₀) (i + 1)).baseChange K) ≤ LinearMap.range (((ProjSpace.twist (ι₀ ≫ ProjSpace.π A₀ n) ι₀ d).d (ProjSpace.stdCoverPullback ι₀) i).baseChange K) := by
    intro i x hx
    have hx' : ε (i + 1) x ∈ LinearMap.ker ((ProjSpace.twist (ιK ≫ ProjSpace.π K n) ιK d).d (ProjSpace.stdCoverPullback ιK) (i + 1)) := by
      rw [LinearMap.mem_ker, ← hεd', show ((ProjSpace.twist (ι₀ ≫ ProjSpace.π A₀ n) ι₀ d).d (ProjSpace.stdCoverPullback ι₀) (i + 1)).baseChange K x = 0 from hx, map_zero]
    obtain ⟨w, hw⟩ := (subsingleton_HSucc_iff _ _ i).1 (ha i) hx'
    obtain ⟨z, rfl⟩ := (ε i).surjective w
    refine ⟨z, (ε (i + 1)).injective ?_⟩
    rw [hεd', hw]

  obtain ⟨θK, hθKval, hθKiff⟩ := AlgebraicGeometry.ProjSpace.exists_linearMap_homogeneousSubmodule_twistObj_top_val_eq ιK d (k := K)
  let r0K : ProjSpace.twistObj (ιK ≫ ProjSpace.π K n) ιK d ⊤ →ₗ[K] (ProjSpace.twist (ιK ≫ ProjSpace.π K n) ιK d).cochain (ProjSpace.stdCoverPullback ιK) 0 :=
    LinearMap.pi (fun s => (ProjSpace.twist (ιK ≫ ProjSpace.π K n) ιK d).res (le_top : (ProjSpace.stdCoverPullback ιK).inter s ≤ ⊤))
  let cK : ↥(MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K d) →ₗ[K] (ProjSpace.twist (ιK ≫ ProjSpace.π K n) ιK d).cochain (ProjSpace.stdCoverPullback ιK) 0 := r0K ∘ₗ θK
  have hcK : ∀ p s, cK p s = (ProjSpace.twist (ιK ≫ ProjSpace.π K n) ιK d).res (le_top : (ProjSpace.stdCoverPullback ιK).inter s ≤ ⊤) (θK p) := fun _ _ => rfl
  have hsingle : ∀ j : Fin (n + 1), ∃ s : (ProjSpace.stdCoverPullback ιK).Idx 0, ProjSpace.pullbackChart ιK j ≤ (ProjSpace.stdCoverPullback ιK).inter s := by
    intro j
    refine ⟨⟨fun _ => ⟨j⟩, fun a b h => absurd h (by omega)⟩, ?_⟩
    refine le_iInf fun t => ?_
    rw [ProjSpace.stdCoverPullback_U, ProjSpace.stdCover_U, ProjSpace.pullbackChart_eq]
  have hr0K_inj : ∀ g, r0K g = 0 → g = 0 := by
    intro g hg
    apply ProjSpace.twistObj.ext
    funext j
    obtain ⟨s, hs⟩ := hsingle j
    have hs0 : (ProjSpace.twist (ιK ≫ ProjSpace.π K n) ιK d).res (le_top : (ProjSpace.stdCoverPullback ιK).inter s ≤ ⊤) g = 0 := congr_fun hg s
    have h1 : ((ProjSpace.twist (ιK ≫ ProjSpace.π K n) ιK d).res (le_top : (ProjSpace.stdCoverPullback ιK).inter s ≤ ⊤) g).val j = 0 := by
      rw [hs0]; rfl
    rw [ProjSpace.twist_res_val] at h1
    have h2 : (⊤ : ZK.Opens) ⊓ ProjSpace.pullbackChart ιK j ≤ (ProjSpace.stdCoverPullback ιK).inter s ⊓ ProjSpace.pullbackChart ιK j :=
      le_inf (inf_le_right.trans hs) inf_le_right
    have := congrArg (ProjSpace.restrictFun h2) h1
    rw [ProjSpace.restrictFun_restrictFun, map_zero] at this
    rw [ProjSpace.twistObj.zero_val, Pi.zero_apply, ← this]
    exact (ProjSpace.restrictFun_refl _).symm

  have hker : LinearMap.ker cK = Submodule.comap (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K d).subtype (q.I.restrictScalars K) := by
    ext p
    obtain ⟨F, hFmem⟩ := p
    have hF : F.IsHomogeneous d := (MvPolynomial.mem_homogeneousSubmodule d F).mp hFmem
    rw [LinearMap.mem_ker, Submodule.mem_comap, Submodule.subtype_apply, Submodule.restrictScalars_mem]
    change cK ⟨F, (MvPolynomial.mem_homogeneousSubmodule d F).mpr hF⟩ = 0 ↔ F ∈ q.I
    rw [hq F hF, ← (hθKiff F hF)]
    constructor
    · intro h0; exact hr0K_inj _ h0
    · intro h0; show r0K (θK _) = 0; rw [h0, map_zero]

  have hrange_le : LinearMap.range cK ≤ (ProjSpace.twist (ιK ≫ ProjSpace.π K n) ιK d).H0 (ProjSpace.stdCoverPullback ιK) := by
    rintro _ ⟨p, rfl⟩
    show (ProjSpace.twist (ιK ≫ ProjSpace.π K n) ιK d).d (ProjSpace.stdCoverPullback ιK) 0 (cK p) = 0
    funext s
    rw [OModulePresheaf.d_apply, Fin.sum_univ_two]
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul, hcK, OModulePresheaf.res_res]
    exact add_neg_cancel _
  have hrange_ge : (ProjSpace.twist (ιK ≫ ProjSpace.π K n) ιK d).H0 (ProjSpace.stdCoverPullback ιK) ≤ LinearMap.range cK := by
    intro c hc
    obtain ⟨F, hF, hcF⟩ := hb c hc
    refine ⟨⟨F, (MvPolynomial.mem_homogeneousSubmodule d F).mpr hF⟩, ?_⟩
    funext s
    apply ProjSpace.twistObj.ext
    funext j
    show ((ProjSpace.twist (ιK ≫ ProjSpace.π K n) ιK d).res (le_top : (ProjSpace.stdCoverPullback ιK).inter s ≤ ⊤) (θK ⟨F, _⟩)).val j = (c s).val j
    rw [ProjSpace.twist_res_val, hθKval F hF j, ProjSpace.restrictFun_restrictFun, hcF s j]
  have hrange : LinearMap.range cK = (ProjSpace.twist (ιK ≫ ProjSpace.π K n) ιK d).H0 (ProjSpace.stdCoverPullback ιK) := le_antisymm hrange_le hrange_ge

  have hkerε : ∀ y, y ∈ LinearMap.ker (((ProjSpace.twist (ι₀ ≫ ProjSpace.π A₀ n) ι₀ d).d (ProjSpace.stdCoverPullback ι₀) 0).baseChange K) ↔ ε 0 y ∈ (ProjSpace.twist (ιK ≫ ProjSpace.π K n) ιK d).H0 (ProjSpace.stdCoverPullback ιK) := by
    intro y
    rw [LinearMap.mem_ker]
    constructor
    · intro hy; show (ProjSpace.twist (ιK ≫ ProjSpace.π K n) ιK d).d (ProjSpace.stdCoverPullback ιK) 0 (ε 0 y) = 0; rw [← hεd', hy, map_zero]
    · intro hy; apply (ε 1).injective; rw [hεd', map_zero]; exact hy

  have hnat : ∀ (G : MvPolynomial (Fin (n + 1)) A₀) (hG : G.IsHomogeneous d),
      ε 0 ((1 : K) ⊗ₜ[A₀] Θ₀ ⟨G, (MvPolynomial.mem_homogeneousSubmodule d G).mpr hG⟩)
        = cK ⟨MvPolynomial.map (algebraMap A₀ K) G, (MvPolynomial.mem_homogeneousSubmodule d _).mpr (hG.map _)⟩ := by
    intro G hG
    funext s
    apply ProjSpace.twistObj.ext
    funext j
    have hj : (ProjSpace.stdCoverPullback ιK).inter s ⊓ ProjSpace.pullbackChart ιK j ≤ e ⁻¹ᵁ ProjSpace.pullbackChart ι₀ j := by
      rw [preimage_pullbackChart ι₀ K ιK e hcomp]; exact inf_le_right
    have h : (ProjSpace.stdCoverPullback ιK).inter s ⊓ ProjSpace.pullbackChart ιK j ≤ e ⁻¹ᵁ ((ProjSpace.stdCoverPullback ι₀).inter s ⊓ ProjSpace.pullbackChart ι₀ j) :=
      show _ ≤ e ⁻¹ᵁ ((ProjSpace.stdCoverPullback ι₀).inter s ⊓ ProjSpace.pullbackChart ι₀ j) from
        le_inf (inf_le_left.trans (preimage_inter ι₀ K ιK e hcomp s).ge) hj
    rw [hεval 0 _ s j h, hcK, hΘ₀ G hG s j]
    show ProjSpace.restrictFun h ((e.app _) (ProjSpace.restrictFun _ _)) =
      ((ProjSpace.twist (ιK ≫ ProjSpace.π K n) ιK d).res (le_top : (ProjSpace.stdCoverPullback ιK).inter s ≤ ⊤) (θK ⟨MvPolynomial.map (algebraMap A₀ K) G, _⟩)).val j
    rw [ProjSpace.twist_res_val, hθKval (MvPolynomial.map (algebraMap A₀ K) G) (hG.map _) j,
      ProjSpace.restrictFun_restrictFun, restrictFun_app_eq e _ h hj]
    exact (restrictFun_app_pullAway ι₀ K ιK e hcomp j _ hj inf_le_right).trans (by rw [toB_mk])

  have hii : LinearMap.ker (((ProjSpace.twist (ι₀ ≫ ProjSpace.π A₀ n) ι₀ d).d (ProjSpace.stdCoverPullback ι₀) 0).baseChange K) ≤ LinearMap.range (Θ₀.baseChange K) := by
    intro y hy
    have hy' := (hkerε y).1 hy
    rw [← hrange] at hy'
    obtain ⟨p, hp⟩ := hy'

    obtain ⟨F, hFmem⟩ := p
    have hF : F.IsHomogeneous d := (MvPolynomial.mem_homogeneousSubmodule d F).mp hFmem

    have key : ∀ (α : Fin (n + 1) →₀ ℕ) (hα : α ∈ F.support), ∃ t : K ⊗[A₀] ↥(MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A₀ d),
        ε 0 ((Θ₀.baseChange K) t) = cK ⟨MvPolynomial.monomial α (MvPolynomial.coeff α F), by
          rw [MvPolynomial.mem_homogeneousSubmodule]
          exact (MvPolynomial.isHomogeneous_monomial _ (by
            rw [Finsupp.degree_eq_weight_one]; exact hF (MvPolynomial.mem_support_iff.mp hα)))⟩ := by
      intro α hα
      have hdeg : (MvPolynomial.monomial α (1 : A₀)).IsHomogeneous d :=
        MvPolynomial.isHomogeneous_monomial _ (by
          rw [Finsupp.degree_eq_weight_one]; exact hF (MvPolynomial.mem_support_iff.mp hα))
      refine ⟨MvPolynomial.coeff α F ⊗ₜ[A₀] ⟨MvPolynomial.monomial α 1, (MvPolynomial.mem_homogeneousSubmodule d _).mpr hdeg⟩, ?_⟩
      have hc : MvPolynomial.coeff α F ⊗ₜ[A₀] (⟨MvPolynomial.monomial α 1, (MvPolynomial.mem_homogeneousSubmodule d _).mpr hdeg⟩ :
            ↥(MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A₀ d))
          = MvPolynomial.coeff α F • ((1 : K) ⊗ₜ[A₀] ⟨MvPolynomial.monomial α 1, (MvPolynomial.mem_homogeneousSubmodule d _).mpr hdeg⟩) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [hc, LinearMap.map_smul, LinearEquiv.map_smul, LinearMap.baseChange_tmul, hnat _ hdeg, ← LinearMap.map_smul]
      congr 1
      apply Subtype.ext
      show MvPolynomial.coeff α F • MvPolynomial.map (algebraMap A₀ K) (MvPolynomial.monomial α 1) = MvPolynomial.monomial α (MvPolynomial.coeff α F)
      rw [MvPolynomial.map_monomial, map_one, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    choose tα htα using key
    refine ⟨∑ α ∈ F.support.attach, tα α.1 α.2, ?_⟩
    apply (ε 0).injective
    rw [map_sum, map_sum, ← hp]
    rw [Finset.sum_congr rfl (fun α _ => htα α.1 α.2), ← map_sum]
    congr 1
    apply Subtype.ext
    rw [Submodule.coe_sum]
    show ∑ α ∈ F.support.attach, MvPolynomial.monomial α.1 (MvPolynomial.coeff α.1 F) = F
    rw [Finset.sum_attach F.support (fun α => MvPolynomial.monomial α (MvPolynomial.coeff α F))]
    exact (MvPolynomial.as_sum F).symm

  have hiii : Module.finrank K ↥(LinearMap.ker (((ProjSpace.twist (ι₀ ≫ ProjSpace.π A₀ n) ι₀ d).d (ProjSpace.stdCoverPullback ι₀) 0).baseChange K)) = h d := by
    have eK : ↥(LinearMap.ker (((ProjSpace.twist (ι₀ ≫ ProjSpace.π A₀ n) ι₀ d).d (ProjSpace.stdCoverPullback ι₀) 0).baseChange K)) ≃ₗ[K] ↥((ProjSpace.twist (ιK ≫ ProjSpace.π K n) ιK d).H0 (ProjSpace.stdCoverPullback ιK)) := by
      refine LinearEquiv.ofSubmodules (ε 0) _ _ ?_
      apply le_antisymm
      · rintro _ ⟨y, hy, rfl⟩; exact (hkerε y).1 hy
      · intro x hx
        refine ⟨(ε 0).symm x, (hkerε _).2 (by rw [LinearEquiv.apply_symm_apply]; exact hx), (ε 0).apply_symm_apply x⟩
    rw [eK.finrank_eq, ← (LinearEquiv.ofEq _ _ hrange).finrank_eq, ← cK.quotKerEquivRange.finrank_eq,
      ← (Submodule.quotEquivOfEq _ _ hker.symm).finrank_eq]

    haveI := q.finite_piece d
    haveI := q.projective_piece d
    have hr := q.rankAtStalk_piece d ⟨(⊥ : Ideal K), Ideal.isPrime_bot⟩
    rw [Module.rankAtStalk_eq_finrank_of_free] at hr
    exact hr
  exact ⟨hi, hii, hiii⟩
end S_AlgebraicGeometry_ProjSpace_ker_baseChange_le_range_and_finrank_ker_eq_of_point_of_isPullback
end FermatProofs
end
section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial TensorProduct AlgebraicGeometry.HilbertFunctor

attribute [local instance] MvPolynomial.gradedAlgebra

theorem AlgebraicGeometry.ProjSpace.ker_baseChange_le_range_and_finrank_ker_eq_of_point_of_isPullback
    {A₀ : Type u} [CommRing A₀] {n : ℕ} {Z₀ : Scheme.{u}}
    (ι₀ : Z₀ ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A₀)) [IsClosedImmersion ι₀]
    (K : Type u) [Field K] [Algebra A₀ K] {ZK : Scheme.{u}}
    (ιK : ZK ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K)) [IsClosedImmersion ιK]
    (e : ZK ⟶ Z₀)
    (hpb : IsPullback e (ιK ≫ ProjSpace.π K n) (ι₀ ≫ ProjSpace.π A₀ n) (Spec.map (CommRingCat.ofHom (algebraMap A₀ K))))
    (hcomp : e ≫ ι₀ = ιK ≫ ProjSpace.map A₀ K n) (d : ℕ)
    (Θ₀ : ↥(MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A₀ d) →ₗ[A₀] (ProjSpace.twist (ι₀ ≫ ProjSpace.π A₀ n) ι₀ d).cochain (ProjSpace.stdCoverPullback ι₀) 0)
    (hΘ₀ : ∀ (F : MvPolynomial (Fin (n + 1)) A₀) (hF : F.IsHomogeneous d) (s : (ProjSpace.stdCoverPullback ι₀).Idx 0) (i : Fin (n + 1)),
      (Θ₀ ⟨F, (MvPolynomial.mem_homogeneousSubmodule d F).mpr hF⟩ s).val i =
        ProjSpace.restrictFun
          (inf_le_right : (ProjSpace.stdCoverPullback ι₀).inter s ⊓ ProjSpace.pullbackChart ι₀ i ≤ ProjSpace.pullbackChart ι₀ i)
          ((ι₀.app (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A₀) (MvPolynomial.X i)))
                (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A₀) (MvPolynomial.X i)
                  (HomogeneousLocalization.mk
                    { deg := d
                      num := ⟨F, (MvPolynomial.mem_homogeneousSubmodule d F).mpr hF⟩
                      den := ⟨MvPolynomial.X i ^ d, (MvPolynomial.mem_homogeneousSubmodule d _).mpr
                        (MvPolynomial.isHomogeneous_X_pow i d)⟩
                      den_mem := ⟨d, rfl⟩ }))))
    (h : ℕ → ℕ) (q : Point K n h)
    (hq : ∀ (F : MvPolynomial (Fin (n + 1)) K) (hF : F.IsHomogeneous d),
      (F ∈ q.I ↔ ∀ i : Fin (n + 1), ((ιK.app (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K) (MvPolynomial.X i)))
                (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K) (MvPolynomial.X i)
                  (HomogeneousLocalization.mk
                    { deg := d
                      num := ⟨F, (MvPolynomial.mem_homogeneousSubmodule d F).mpr hF⟩
                      den := ⟨MvPolynomial.X i ^ d, (MvPolynomial.mem_homogeneousSubmodule d _).mpr
                        (MvPolynomial.isHomogeneous_X_pow i d)⟩
                      den_mem := ⟨d, rfl⟩ }))) = 0))
    (ha : ∀ i : ℕ, Subsingleton ((ProjSpace.twist (ιK ≫ ProjSpace.π K n) ιK d).HSucc (ProjSpace.stdCoverPullback ιK) i))
    (hb : ∀ c ∈ (ProjSpace.twist (ιK ≫ ProjSpace.π K n) ιK d).H0 (ProjSpace.stdCoverPullback ιK),
      ∃ (F : MvPolynomial (Fin (n + 1)) K) (hF : F.IsHomogeneous d),
        ∀ (s : (ProjSpace.stdCoverPullback ιK).Idx 0) (i : Fin (n + 1)),
          (c s).val i =
            ProjSpace.restrictFun
              (inf_le_right : (ProjSpace.stdCoverPullback ιK).inter s ⊓ ProjSpace.pullbackChart ιK i ≤ ProjSpace.pullbackChart ιK i)
              ((ιK.app (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K) (MvPolynomial.X i)))
                (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K) (MvPolynomial.X i)
                  (HomogeneousLocalization.mk
                    { deg := d
                      num := ⟨F, (MvPolynomial.mem_homogeneousSubmodule d F).mpr hF⟩
                      den := ⟨MvPolynomial.X i ^ d, (MvPolynomial.mem_homogeneousSubmodule d _).mpr
                        (MvPolynomial.isHomogeneous_X_pow i d)⟩
                      den_mem := ⟨d, rfl⟩ })))) :
    (∀ i : ℕ, LinearMap.ker (((ProjSpace.twist (ι₀ ≫ ProjSpace.π A₀ n) ι₀ d).d (ProjSpace.stdCoverPullback ι₀) (i + 1)).baseChange K) ≤
      LinearMap.range (((ProjSpace.twist (ι₀ ≫ ProjSpace.π A₀ n) ι₀ d).d (ProjSpace.stdCoverPullback ι₀) i).baseChange K)) ∧
    LinearMap.ker (((ProjSpace.twist (ι₀ ≫ ProjSpace.π A₀ n) ι₀ d).d (ProjSpace.stdCoverPullback ι₀) 0).baseChange K) ≤ LinearMap.range (Θ₀.baseChange K) ∧
    Module.finrank K (LinearMap.ker (((ProjSpace.twist (ι₀ ≫ ProjSpace.π A₀ n) ι₀ d).d (ProjSpace.stdCoverPullback ι₀) 0).baseChange K)) = h d := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_ProjSpace_ker_baseChange_le_range_and_finrank_ker_eq_of_point_of_isPullback.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_HilbertFunctor_exists_point_I_eq_span_of_forall_surjective_of_forall_projective

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial TensorProduct AlgebraicGeometry.HilbertFunctor

attribute [local instance] MvPolynomial.gradedAlgebra

namespace PointOfSurjectiveProjective

variable {A : Type u} [CommRing A] {n : ℕ}

theorem finite_homogeneousSubmodule (d : ℕ) :
    Module.Finite A ↥(homogeneousSubmodule (Fin (n + 1)) A d) := by
  rw [MvPolynomial.homogeneousSubmodule_eq_finsupp_supported]
  haveI : Finite {x : Fin (n + 1) →₀ ℕ | x.degree = d} :=
    ((Finsupp.finite_of_degree_le d).subset fun x (hx : x.degree = d) => le_of_eq hx).to_subtype
  exact Module.Finite.of_basis (MvPolynomial.basisRestrictSupport A {x : Fin (n + 1) →₀ ℕ | x.degree = d})

theorem free_homogeneousSubmodule (d : ℕ) :
    Module.Free A ↥(homogeneousSubmodule (Fin (n + 1)) A d) := by
  rw [MvPolynomial.homogeneousSubmodule_eq_finsupp_supported]
  exact Module.Free.of_basis (MvPolynomial.basisRestrictSupport A {x : Fin (n + 1) →₀ ℕ | x.degree = d})

theorem natCard_degree_eq (d : ℕ) : Nat.card {s : Fin (n + 1) →₀ ℕ // s.degree = d} = (n + d).choose n := by
  classical
  let e : {s : Fin (n + 1) →₀ ℕ // s.degree = d} ≃ Sym (Fin (n + 1)) d :=
    { toFun := fun s => ⟨Finsupp.toMultiset s.1, by
        have h2 := s.2
        rw [Finsupp.degree_apply] at h2
        rw [Finsupp.card_toMultiset]
        simpa [Finsupp.sum] using h2⟩
      invFun := fun t => ⟨Multiset.toFinsupp (t : Multiset (Fin (n + 1))), by
        have h1 := Finsupp.card_toMultiset (Multiset.toFinsupp (t : Multiset (Fin (n + 1))))
        rw [Multiset.toFinsupp_toMultiset] at h1
        rw [Finsupp.degree_apply]
        have h2 : (t : Multiset (Fin (n + 1))).card = d := t.2
        simpa [Finsupp.sum, h2] using h1.symm⟩
      left_inv := fun s => by
        apply Subtype.ext
        simp
      right_inv := fun t => by
        apply Subtype.ext
        simp }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Sym.card_sym_eq_choose, Fintype.card_fin,
    show n + 1 + d - 1 = n + d by omega, Nat.choose_symm_add]

theorem finrank_homogeneousSubmodule [Nontrivial A] (d : ℕ) :
    Module.finrank A ↥(homogeneousSubmodule (Fin (n + 1)) A d) = (n + d).choose n := by
  rw [MvPolynomial.homogeneousSubmodule_eq_finsupp_supported]
  exact (Module.finrank_eq_nat_card_basis
    (MvPolynomial.basisRestrictSupport A {x : Fin (n + 1) →₀ ℕ | x.degree = d})).trans (natCard_degree_eq d)

theorem coe_decompose (φ : MvPolynomial (Fin (n + 1)) A) (i : ℕ) :
    ((DirectSum.decompose (homogeneousSubmodule (Fin (n + 1)) A) φ) i : MvPolynomial (Fin (n + 1)) A) =
      homogeneousComponent i φ :=
  MvPolynomial.decomposition.decompose'_apply φ i

theorem homogeneousComponent_mul_of_mem_right {e : ℕ} (a : MvPolynomial (Fin (n + 1)) A)
    {g : MvPolynomial (Fin (n + 1)) A} (hg : g ∈ homogeneousSubmodule (Fin (n + 1)) A e) (d : ℕ) :
    homogeneousComponent d (a * g) = if e ≤ d then homogeneousComponent (d - e) a * g else 0 := by
  classical
  have h := DirectSum.coe_decompose_mul_of_right_mem (homogeneousSubmodule (Fin (n + 1)) A) (a := a) d hg
  simpa only [coe_decompose] using h

theorem exists_finset_sum_mul_eq (J₀ : Set (MvPolynomial (Fin (n + 1)) A))
    (hJ₀ : ∀ G ∈ J₀, ∃ e : ℕ, G.IsHomogeneous e)
    {d : ℕ} {F : MvPolynomial (Fin (n + 1)) A} (hF : F.IsHomogeneous d) (hFJ : F ∈ Ideal.span J₀) :
    ∃ (s : Finset (MvPolynomial (Fin (n + 1)) A)) (e : MvPolynomial (Fin (n + 1)) A → ℕ)
      (c : MvPolynomial (Fin (n + 1)) A → MvPolynomial (Fin (n + 1)) A),
      ↑s ⊆ J₀ ∧
      (∀ G ∈ s, e G ≤ d ∧ G.IsHomogeneous (e G) ∧ (c G).IsHomogeneous (d - e G)) ∧
      F = ∑ G ∈ s, c G * G := by
  classical
  obtain ⟨a, t, ht, -, hsum⟩ := Submodule.mem_span_iff_exists_finset_subset.mp hFJ
  have hdeg : ∀ G : MvPolynomial (Fin (n + 1)) A, ∃ e : ℕ, G ∈ J₀ → G.IsHomogeneous e := by
    intro G
    by_cases hG : G ∈ J₀
    · obtain ⟨e, he⟩ := hJ₀ G hG; exact ⟨e, fun _ => he⟩
    · exact ⟨0, fun h => (hG h).elim⟩
  choose e he using hdeg
  refine ⟨t.filter (fun G => e G ≤ d), e, fun G => homogeneousComponent (d - e G) (a G), ?_, ?_, ?_⟩
  · intro G hG
    exact ht (Finset.mem_filter.mp hG).1
  · intro G hG
    obtain ⟨hGt, hGe⟩ := Finset.mem_filter.mp hG
    exact ⟨hGe, he G (ht hGt), homogeneousComponent_isHomogeneous _ _⟩
  · have hFd : homogeneousComponent d F = F := by
      rw [homogeneousComponent_of_mem ((mem_homogeneousSubmodule d F).mpr hF), if_pos rfl]
    rw [Finset.sum_filter, ← hFd, ← hsum, map_sum]
    refine Finset.sum_congr rfl fun G hG => ?_
    rw [smul_eq_mul,
      homogeneousComponent_mul_of_mem_right (a G) ((mem_homogeneousSubmodule (e G) G).mpr (he G (ht hG))) d]

end PointOfSurjectiveProjective

open PointOfSurjectiveProjective in

theorem solution
    (n m : ℕ) (A : Type u) [CommRing A] (h : ℕ → ℕ)
    (hlow : ∀ d : ℕ, d < m → h d = Nat.choose (n + d) n)
    (N : ℕ → Type u) [∀ d, AddCommGroup (N d)] [∀ d, Module A (N d)]
    (Θ : ∀ d : ℕ, ↥(MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A d) →ₗ[A] N d)
    (hfin : ∀ d : ℕ, m ≤ d → Module.Finite A (N d))
    (hproj : ∀ d : ℕ, m ≤ d → Module.Projective A (N d))
    (hrank : ∀ d : ℕ, m ≤ d → ∀ 𝔮 : PrimeSpectrum A, Module.rankAtStalk (N d) 𝔮 = h d)
    (hsurj : ∀ d : ℕ, m ≤ d → Function.Surjective (Θ d))
    (hmul : ∀ d : ℕ, m ≤ d → ∀ (F : MvPolynomial (Fin (n + 1)) A) (hF : F.IsHomogeneous d)
      (e : ℕ) (G : MvPolynomial (Fin (n + 1)) A) (hG : G.IsHomogeneous e),
      Θ d ⟨F, (MvPolynomial.mem_homogeneousSubmodule d F).mpr hF⟩ = 0 →
        Θ (e + d) ⟨G * F, (MvPolynomial.mem_homogeneousSubmodule (e + d) (G * F)).mpr (hG.mul hF)⟩ = 0) :
    ∃ p : Point A n h,
      p.I = Ideal.span {F : MvPolynomial (Fin (n + 1)) A | ∃ (d : ℕ) (hF : F.IsHomogeneous d), m ≤ d ∧
        Θ d ⟨F, (MvPolynomial.mem_homogeneousSubmodule d F).mpr hF⟩ = 0} := by
  classical

  have hΘ_transport : ∀ (a b : ℕ) (hab : a = b) (x : ↥(homogeneousSubmodule (Fin (n + 1)) A a))
      (y : ↥(homogeneousSubmodule (Fin (n + 1)) A b)),
      (x : MvPolynomial (Fin (n + 1)) A) = y → Θ a x = 0 → Θ b y = 0 := by
    rintro a b rfl x y hxy hx
    rw [Subtype.ext hxy] at hx
    exact hx

  set V : Set (MvPolynomial (Fin (n + 1)) A) := {F : MvPolynomial (Fin (n + 1)) A | ∃ (d : ℕ) (hF : F.IsHomogeneous d),
      m ≤ d ∧ Θ d ⟨F, (MvPolynomial.mem_homogeneousSubmodule d F).mpr hF⟩ = 0} with hV
  have hVhom : ∀ G ∈ V, ∃ e : ℕ, G.IsHomogeneous e := fun G ⟨d, hG, _, _⟩ => ⟨d, hG⟩
  have hIhom : (Ideal.span V).IsHomogeneous (homogeneousSubmodule (Fin (n + 1)) A) :=
    Ideal.homogeneous_span _ V fun G ⟨d, hG, _, _⟩ => ⟨d, (mem_homogeneousSubmodule d G).mpr hG⟩

  have key : ∀ (d : ℕ) (F : MvPolynomial (Fin (n + 1)) A) (hF : F.IsHomogeneous d), F ∈ Ideal.span V →
      (m ≤ d → Θ d ⟨F, (MvPolynomial.mem_homogeneousSubmodule d F).mpr hF⟩ = 0) ∧ (d < m → F = 0) := by
    intro d F hF hFI
    obtain ⟨s, e, c, hs, hprop, hsum⟩ := exists_finset_sum_mul_eq V hVhom hF hFI

    have hgen : ∀ (G : MvPolynomial (Fin (n + 1)) A) (hG : G ∈ s), G ≠ 0 →
        m ≤ e G ∧ Θ (e G) ⟨G, (MvPolynomial.mem_homogeneousSubmodule (e G) G).mpr (hprop G hG).2.1⟩ = 0 := by
      intro G hG hG0
      obtain ⟨dG, hGh, hmdG, hΘG⟩ := hs hG
      have hed : dG = e G := hGh.inj_right (hprop G hG).2.1 hG0
      subst hed
      exact ⟨hmdG, hΘG⟩
    constructor
    · intro hmd
      have hmemd : ∀ G ∈ s, c G * G ∈ homogeneousSubmodule (Fin (n + 1)) A d := fun G hG =>
        (MvPolynomial.mem_homogeneousSubmodule d (c G * G)).mpr (by
          have := (hprop G hG).2.2.mul (hprop G hG).2.1
          rwa [Nat.sub_add_cancel (hprop G hG).1] at this)
      have hterm : ∀ (G : MvPolynomial (Fin (n + 1)) A) (hG : G ∈ s), Θ d ⟨c G * G, hmemd G hG⟩ = 0 := by
        intro G hG
        by_cases hG0 : G = 0
        · have h0 : (⟨c G * G, hmemd G hG⟩ : ↥(homogeneousSubmodule (Fin (n + 1)) A d)) = 0 :=
            Subtype.ext (by simp [hG0])
          rw [h0, map_zero]
        · obtain ⟨hmeG, hΘG⟩ := hgen G hG hG0
          have h1 := hmul (e G) hmeG G (hprop G hG).2.1 (d - e G) (c G) (hprop G hG).2.2 hΘG
          exact hΘ_transport _ _ (Nat.sub_add_cancel (hprop G hG).1) _ _ rfl h1
      have hFsub : (⟨F, (MvPolynomial.mem_homogeneousSubmodule d F).mpr hF⟩ :
          ↥(homogeneousSubmodule (Fin (n + 1)) A d)) = ∑ G ∈ s.attach, ⟨c G.1 * G.1, hmemd G.1 G.2⟩ := by
        apply Subtype.ext
        rw [Submodule.coe_sum]
        calc F = ∑ G ∈ s, c G * G := hsum
          _ = ∑ G ∈ s.attach, c G.1 * G.1 := (Finset.sum_attach s (fun G => c G * G)).symm
          _ = _ := rfl
      rw [hFsub, map_sum]
      exact Finset.sum_eq_zero fun G _ => hterm G.1 G.2
    · intro hdm
      rw [hsum]
      refine Finset.sum_eq_zero fun G hG => ?_
      by_cases hG0 : G = 0
      · rw [hG0, mul_zero]
      · exfalso
        have := (hgen G hG hG0).1
        have := (hprop G hG).1
        omega

  have hcomap_ge : ∀ d : ℕ, m ≤ d →
      Submodule.comap (homogeneousSubmodule (Fin (n + 1)) A d).subtype ((Ideal.span V).restrictScalars A) =
        LinearMap.ker (Θ d) := by
    intro d hd
    ext ⟨F, hF⟩
    have hF' : F.IsHomogeneous d := (MvPolynomial.mem_homogeneousSubmodule d F).mp hF
    simp only [Submodule.mem_comap, Submodule.subtype_apply, Submodule.restrictScalars_mem, LinearMap.mem_ker]
    constructor
    · intro hFI; exact (key d F hF' hFI).1 hd
    · intro h0; exact Ideal.subset_span ⟨d, hF', hd, h0⟩
  have hcomap_lt : ∀ d : ℕ, d < m →
      Submodule.comap (homogeneousSubmodule (Fin (n + 1)) A d).subtype ((Ideal.span V).restrictScalars A) = ⊥ := by
    intro d hd
    rw [eq_bot_iff]
    rintro ⟨F, hF⟩ hFI
    have hF' : F.IsHomogeneous d := (MvPolynomial.mem_homogeneousSubmodule d F).mp hF
    simp only [Submodule.mem_comap, Submodule.subtype_apply, Submodule.restrictScalars_mem] at hFI
    rw [Submodule.mem_bot]
    exact Subtype.ext ((key d F hF' hFI).2 hd)
  have e_ge : ∀ d : ℕ, m ≤ d → Nonempty (piece (Ideal.span V) d ≃ₗ[A] N d) := fun d hd =>
    ⟨(Submodule.quotEquivOfEq _ _ (hcomap_ge d hd)).trans ((Θ d).quotKerEquivOfSurjective (hsurj d hd))⟩
  have e_lt : ∀ d : ℕ, d < m →
      Nonempty (piece (Ideal.span V) d ≃ₗ[A] ↥(homogeneousSubmodule (Fin (n + 1)) A d)) := fun d hd =>
    ⟨Submodule.quotEquivOfEqBot _ (hcomap_lt d hd)⟩
  refine ⟨{ I := Ideal.span V
            homogeneous := fun p hp d => by
              have := hIhom d hp
              rwa [coe_decompose] at this
            finite_piece := fun d => ?_
            projective_piece := fun d => ?_
            rankAtStalk_piece := fun d 𝔮 => ?_ }, rfl⟩
  · rcases Nat.lt_or_ge d m with hd | hd
    · obtain ⟨e⟩ := e_lt d hd
      haveI := finite_homogeneousSubmodule (A := A) (n := n) d
      exact Module.Finite.equiv e.symm
    · obtain ⟨e⟩ := e_ge d hd
      haveI := hfin d hd
      exact Module.Finite.equiv e.symm
  · rcases Nat.lt_or_ge d m with hd | hd
    · obtain ⟨e⟩ := e_lt d hd
      haveI := free_homogeneousSubmodule (A := A) (n := n) d
      exact Module.Projective.of_equiv e.symm
    · obtain ⟨e⟩ := e_ge d hd
      haveI := hproj d hd
      exact Module.Projective.of_equiv e.symm
  · rcases Nat.lt_or_ge d m with hd | hd
    · obtain ⟨e⟩ := e_lt d hd
      haveI : Nontrivial A := ⟨⟨1, 0, fun h10 => 𝔮.2.ne_top
        ((Ideal.eq_top_iff_one _).mpr (h10.symm ▸ 𝔮.1.zero_mem))⟩⟩
      haveI := free_homogeneousSubmodule (A := A) (n := n) d
      rw [congrFun (Module.rankAtStalk_eq_of_equiv e) 𝔮,
        congrFun (Module.rankAtStalk_eq_finrank_of_free (R := A)
          (M := ↥(homogeneousSubmodule (Fin (n + 1)) A d))) 𝔮,
        finrank_homogeneousSubmodule, hlow d hd]
      simp only [Pi.natCast_apply, Nat.cast_id]
    · obtain ⟨e⟩ := e_ge d hd
      rw [congrFun (Module.rankAtStalk_eq_of_equiv e) 𝔮]
      exact hrank d hd 𝔮
end S_AlgebraicGeometry_HilbertFunctor_exists_point_I_eq_span_of_forall_surjective_of_forall_projective
end FermatProofs
end
section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial TensorProduct AlgebraicGeometry.HilbertFunctor

attribute [local instance] MvPolynomial.gradedAlgebra

theorem AlgebraicGeometry.HilbertFunctor.exists_point_I_eq_span_of_forall_surjective_of_forall_projective
    (n m : ℕ) (A : Type u) [CommRing A] (h : ℕ → ℕ)
    (hlow : ∀ d : ℕ, d < m → h d = Nat.choose (n + d) n)
    (N : ℕ → Type u) [∀ d, AddCommGroup (N d)] [∀ d, Module A (N d)]
    (Θ : ∀ d : ℕ, ↥(MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A d) →ₗ[A] N d)
    (hfin : ∀ d : ℕ, m ≤ d → Module.Finite A (N d))
    (hproj : ∀ d : ℕ, m ≤ d → Module.Projective A (N d))
    (hrank : ∀ d : ℕ, m ≤ d → ∀ 𝔮 : PrimeSpectrum A, Module.rankAtStalk (N d) 𝔮 = h d)
    (hsurj : ∀ d : ℕ, m ≤ d → Function.Surjective (Θ d))
    (hmul : ∀ d : ℕ, m ≤ d → ∀ (F : MvPolynomial (Fin (n + 1)) A) (hF : F.IsHomogeneous d)
      (e : ℕ) (G : MvPolynomial (Fin (n + 1)) A) (hG : G.IsHomogeneous e),
      Θ d ⟨F, (MvPolynomial.mem_homogeneousSubmodule d F).mpr hF⟩ = 0 →
        Θ (e + d) ⟨G * F, (MvPolynomial.mem_homogeneousSubmodule (e + d) (G * F)).mpr (hG.mul hF)⟩ = 0) :
    ∃ p : Point A n h,
      p.I = Ideal.span {F : MvPolynomial (Fin (n + 1)) A | ∃ (d : ℕ) (hF : F.IsHomogeneous d), m ≤ d ∧
        Θ d ⟨F, (MvPolynomial.mem_homogeneousSubmodule d F).mpr hF⟩ = 0} := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_HilbertFunctor_exists_point_I_eq_span_of_forall_surjective_of_forall_projective.solution
end
section
namespace FermatProofs.S_Module_exists_forall_isUnit_surjective_baseChange_of_surjective_baseChange_residueField

set_option autoImplicit false

universe u

open TensorProduct

namespace SurjectivitySpreadsFromFibre

variable {R : Type u} [CommRing R] {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

theorem lTensor_surjective_of_subsingleton (f : M →ₗ[R] N) (A : Type u) [AddCommGroup A] [Module R A]
    (h : Subsingleton (A ⊗[R] (N ⧸ LinearMap.range f))) : Function.Surjective (f.lTensor A) := by
  have ex := lTensor_exact A (LinearMap.exact_map_mkQ_range f) (Submodule.mkQ_surjective _)
  rw [← LinearMap.range_eq_top, ← ex.linearMap_ker_eq, LinearMap.ker_eq_top]
  ext x
  exact Subsingleton.elim _ _

theorem subsingleton_tensor_of_smul_eq_zero (Q : Type u) [AddCommGroup Q] [Module R Q] (g : R)
    (hg : ∀ q : Q, g • q = 0) (A : Type u) [CommRing A] [Algebra R A] (hu : IsUnit (algebraMap R A g)) :
    Subsingleton (A ⊗[R] Q) := by
  refine ⟨fun x y => ?_⟩
  suffices h0 : ∀ z : A ⊗[R] Q, z = 0 by rw [h0 x, h0 y]
  intro z
  induction z using TensorProduct.induction_on with
  | zero => rfl
  | tmul a q =>
    obtain ⟨v, hv⟩ := hu
    have : a = g • ((v⁻¹ : Aˣ).1 * a) := by
      rw [Algebra.smul_def, ← mul_assoc, ← hv, Units.mul_inv, one_mul]
    rw [this, ← smul_tmul', ← tmul_smul, hg, tmul_zero]
  | add x y hx hy => rw [hx, hy, add_zero]

end SurjectivitySpreadsFromFibre

open SurjectivitySpreadsFromFibre in
theorem solution
    {R : Type u} [CommRing R]
    {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Module.Finite R N]
    (f : M →ₗ[R] N) (𝔭 : PrimeSpectrum R)
    (hf : Function.Surjective (f.baseChange 𝔭.asIdeal.ResidueField)) :
    ∃ g : R, g ∉ 𝔭.asIdeal ∧
      ∀ (A : Type u) [CommRing A] [Algebra R A], IsUnit (algebraMap R A g) →
        Function.Surjective (f.baseChange A) := by
  classical
  set Q := N ⧸ LinearMap.range f with hQ

  have hsub : Subsingleton (𝔭.asIdeal.ResidueField ⊗[R] Q) := by
    have ex := lTensor_exact 𝔭.asIdeal.ResidueField (LinearMap.exact_map_mkQ_range f)
      (Submodule.mkQ_surjective _)
    have hsurj : Function.Surjective ((LinearMap.range f).mkQ.lTensor 𝔭.asIdeal.ResidueField) :=
      LinearMap.lTensor_surjective _ (Submodule.mkQ_surjective _)
    have hzero : (LinearMap.range f).mkQ.lTensor 𝔭.asIdeal.ResidueField = 0 := by
      rw [← LinearMap.ker_eq_top, ex.linearMap_ker_eq, LinearMap.range_eq_top]
      have : ⇑(f.baseChange 𝔭.asIdeal.ResidueField) = ⇑(f.lTensor 𝔭.asIdeal.ResidueField) :=
        LinearMap.baseChange_eq_ltensor f
      rw [← this]; exact hf
    refine ⟨fun x y => ?_⟩
    obtain ⟨x', rfl⟩ := hsurj x; obtain ⟨y', rfl⟩ := hsurj y
    rw [hzero]; rfl

  have hnot : 𝔭 ∉ Module.support R Q := by
    rw [Module.mem_support_iff_nontrivial_residueField_tensorProduct, not_nontrivial_iff_subsingleton]
    exact hsub
  rw [Module.mem_support_iff_of_finite, SetLike.not_le_iff_exists] at hnot
  obtain ⟨g, hgann, hg𝔭⟩ := hnot
  refine ⟨g, hg𝔭, fun A _ _ hu => ?_⟩
  have hsubA := subsingleton_tensor_of_smul_eq_zero Q g (fun q => Module.mem_annihilator.mp hgann q) A hu
  have := lTensor_surjective_of_subsingleton f A hsubA
  have hfun : ⇑(f.baseChange A) = ⇑(f.lTensor A) := LinearMap.baseChange_eq_ltensor f
  rw [hfun]; exact this
end S_Module_exists_forall_isUnit_surjective_baseChange_of_surjective_baseChange_residueField
end FermatProofs
end
section

set_option autoImplicit false

universe u

open TensorProduct

theorem Module.exists_forall_isUnit_surjective_baseChange_of_surjective_baseChange_residueField
    {R : Type u} [CommRing R]
    {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Module.Finite R N]
    (f : M →ₗ[R] N) (𝔭 : PrimeSpectrum R)
    (hf : Function.Surjective (f.baseChange 𝔭.asIdeal.ResidueField)) :
    ∃ g : R, g ∉ 𝔭.asIdeal ∧
      ∀ (A : Type u) [CommRing A] [Algebra R A], IsUnit (algebraMap R A g) →
        Function.Surjective (f.baseChange A) := by p2m_exact_reverting @_root_.FermatProofs.S_Module_exists_forall_isUnit_surjective_baseChange_of_surjective_baseChange_residueField.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_HilbertFunctor_exists_point_I_eq_span_of_isClosedImmersion_of_flat_of_locallyOfFinitePresentation
attribute [-instance] AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero PresheafOfModules.instMonoidalClosed PresheafOfModules.InternalHom.instModuleCarrierObjOppositeCommRingCatSubtypePiFamilyMemAddSubgroupNaturalFamilies PresheafOfModules.InternalHom.instModuleCarrierObjOppositeRingCatCompCommRingCatForget₂RingHomCarrierCarrierAbPresheaf PresheafOfModules.InternalHom.instSMulCarrierObjOppositeCommRingCatSubtypePiFamilyMemAddSubgroupNaturalFamilies AlgebraicGeometry.Scheme.PresheafOfModules.symmetricCategory SheafOfModules.instFaithfulRingSheafPModToPMod SheafOfModules.symmetricCategory AlgebraicGeometry.Scheme.PresheafOfModules.monoidalCategory AlgebraicGeometry.Scheme.PresheafOfModules.monoidalClosed SheafOfModules.instFullRingSheafPModToPMod SheafOfModules.monoidalCategory AlgebraicGeometry.Scheme.Modules.symmetricCategory SheafOfModules.monoidalClosed SheafOfModules.instIsLocalizationPModRingSheafSheafifyFunctorPresheafW SheafOfModules.sheafifyFunctor_monoidal AlgebraicGeometry.Scheme.Modules.monoidalClosed AlgebraicGeometry.instMonoidalPresheafOfModulesModulesSheafify AlgebraicGeometry.Scheme.Modules.monoidalCategory PresheafOfModules.PullbackMonoidal.pullback_monoidal PresheafOfModules.PullbackMonoidal.isIso_δ PresheafOfModules.pushforward_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_η PresheafOfModules.free_monoidal PresheafOfModules.restrictScalars_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_pullback_oplax_tensorator PresheafOfModules.pullback_oplaxMonoidal PresheafOfModules.PullbackMonoidal.instPreservesColimitsOfSizeCompOppositeCommRingCatRingCatForget₂RingHomCarrierCarrierPb PresheafOfModules.pullback_monoidal' AlgebraicGeometry.Scheme.Modules.preservesBinaryProducts_opensMap AlgebraicGeometry.Scheme.Modules.pullback_monoidal AlgebraicGeometry.Scheme.Modules.sheafify_isLocalization' AlgebraicGeometry.Scheme.Modules.preservesTerminal_opensMap AlgebraicGeometry.Scheme.Modules.pullback₀_monoidal AlgebraicGeometry.Scheme.Modules.preservesFiniteProducts_opensMap AlgebraicGeometry.Scheme.Modules.instLiftingPresheafOfModulesSheafifyPresheafWOpensCarrierCarrierCommRingCatGrothendieckTopologyObjFunctorOppositeIsSheafSheafCompPullback₀Pullback AlgebraicGeometry.Scheme.Hom.opensMapFinal AlgebraicGeometry.RelPicard.RigidifiedLineBundle.setoid AlgebraicGeometry.RelPicard.RigidifiedLineBundle.instInhabited AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower
attribute [-instance] AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I AlgebraicGeometry.Scheme.Modules.GlueOfCocycle.instSMulCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensSubtypeForallMinMemAddSubgroupFamilies AlgebraicGeometry.Scheme.Modules.GlueOfCocycle.instModulePreGlue AlgebraicGeometry.Scheme.Modules.GlueOfCocycle.instModuleCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensSubtypeForallMinMemAddSubgroupFamilies IsDirectLimit.Module.instDirectLimitCoeLinearMapIdOfOfNonempty AlgebraicGeometry.SubalgebraStages.compactSpace_pullback AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_pullback AlgebraicGeometry.SubalgebraStages.compactSpace_obj AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_obj AlgebraicGeometry.SubalgebraStages.quasiCompact_snd AlgebraicGeometry.SubalgebraStages.isAffineHom_leg AlgebraicGeometry.SubalgebraStages.isAffineHom_trans AlgebraicGeometry.SubalgebraStages.isAffineHom_diagram_map AlgebraicGeometry.SubalgebraStages.quasiSeparated_snd AlgebraicGeometry.SubalgebraStages.isCofiltered_op
attribute [-simp] AlgebraicGeometry.OModulePresheaf.prod_obj AlgebraicGeometry.OModulePresheaf.restrOpen_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq AlgebraicGeometry.OModulePresheaf.pushforward_obj AlgebraicGeometry.OModulePresheaf.im_obj AlgebraicGeometry.OModulePresheaf.pow_obj AlgebraicGeometry.OModulePresheaf.fstHom_app AlgebraicGeometry.OModulePresheaf.ker_obj AlgebraicGeometry.OModulePresheaf.coker_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U AlgebraicGeometry.OModulePresheaf.sndHom_app AlgebraicGeometry.Scheme.Modules.ProjPresentation.mk.injEq AlgebraicGeometry.Scheme.Modules.ProjPresentation.mk.sizeOf_spec AlgebraicGeometry.Scheme.Modules.tensorPow_zero AlgebraicGeometry.Scheme.Modules.tensorPow_succ PresheafOfModules.InternalHom.presheaf_map_apply PresheafOfModules.InternalHom.curryFamily_app PresheafOfModules.InternalHom.add_app PresheafOfModules.InternalHom.smul_app PresheafOfModules.InternalHom.zero_app PresheafOfModules.ihomObj_map_val PresheafOfModules.ihomFunctor_map PresheafOfModules.InternalHom.restrict_app PresheafOfModules.InternalHom.postcomp_app PresheafOfModules.InternalHom.neg_app PresheafOfModules.curry'_app_val PresheafOfModules.InternalHom.presheaf_obj PresheafOfModules.ihomFunctor_obj PresheafOfModules.ihomObj_obj PresheafOfModules.InternalHom.sub_app PresheafOfModules.ihomMap_app_val SheafOfModules.tensorUnit_eq AlgebraicGeometry.Scheme.Modules.tensorUnit_eq PresheafOfModules.freeεIso_hom_app PresheafOfModules.freeμIso_hom_app AlgebraicGeometry.Scheme.Modules.tensorSections_zero_right AlgebraicGeometry.Scheme.Modules.map_unitSection AlgebraicGeometry.Scheme.Modules.tensorSectionsBilin_apply AlgebraicGeometry.Scheme.Modules.tensorPowSection_zero
attribute [-simp] AlgebraicGeometry.Scheme.Modules.tensorSections_zero_left AlgebraicGeometry.RelPicard.RigidifiedLineBundle.mk.sizeOf_spec AlgebraicGeometry.RelPicard.RigidifiedLineBundle.mk.injEq NeronModelInfra.specGenericFibreInclusion_eq NeronModelInfra.genericFibreRestrict_coe_comp_snd NeronModelInfra.genericFibreRestrict_coe_comp_fst AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq AlgebraicGeometry.Scheme.Modules.glueComponent_glueMk AlgebraicGeometry.Scheme.Modules.UnitCocycle.mk.injEq AlgebraicGeometry.Scheme.Modules.UnitCocycle.mk.sizeOf_spec IsDirectLimit.Module.linearEquiv_symm_apply IsDirectLimit.linearEquiv_symm_apply IsDirectLimit.lift_of IsDirectLimit.Module.linearEquiv_apply IsDirectLimit.Module.lift_of IsDirectLimit.Equiv_apply AlgebraicGeometry.SubalgebraStages.specCone_π_app AlgebraicGeometry.SubalgebraStages.specLeg_specHom AlgebraicGeometry.SubalgebraStages.specLeg_specTrans AlgebraicGeometry.SubalgebraStages.cone_pt AlgebraicGeometry.SubalgebraStages.trans_fst AlgebraicGeometry.SubalgebraStages.diagram_obj AlgebraicGeometry.SubalgebraStages.leg_snd AlgebraicGeometry.SubalgebraStages.diagram_map AlgebraicGeometry.SubalgebraStages.specTrans_refl AlgebraicGeometry.SubalgebraStages.trans_snd AlgebraicGeometry.SubalgebraStages.specTrans_specHom AlgebraicGeometry.SubalgebraStages.specCone_pt AlgebraicGeometry.SubalgebraStages.cone_π_app AlgebraicGeometry.SubalgebraStages.specDiagram_map
attribute [-simp] AlgebraicGeometry.SubalgebraStages.specDiagram_obj AlgebraicGeometry.SubalgebraStages.leg_fst AlgebraicGeometry.SubalgebraStages.leg_trans

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial TensorProduct AlgebraicGeometry.HilbertFunctor

attribute [local instance] MvPolynomial.gradedAlgebra

noncomputable section

namespace PointOfFlatSubscheme

universe u

theorem res_top_mem_H0 {R : Type u} [CommRing R] {V : Scheme.{u}} {π : V ⟶ Spec (.of R)}
    (F : OModulePresheaf π) (K : V.OrderedAffineCover) (g : F.obj ⊤) :
    (fun s : K.Idx 0 => F.res (le_top : K.inter s ≤ ⊤) g) ∈ F.H0 K := by
  rw [LinearMap.mem_ker]
  funext s
  rw [OModulePresheaf.d_apply, Fin.sum_univ_two, Pi.zero_apply]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_smul, F.res_res]
  exact add_neg_cancel _

variable {A : Type u} [CommRing A] {n : ℕ} {Z : Scheme.{u}}

theorem exists_theta (ι : Z ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A)) [IsClosedImmersion ι] (d : ℕ) :
    ∃ Θ : ↥(MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A d) →ₗ[A] (ProjSpace.twist (ι ≫ ProjSpace.π A n) ι d).cochain (ProjSpace.stdCoverPullback ι) 0,
      (∀ (F : MvPolynomial (Fin (n + 1)) A) (hF : F.IsHomogeneous d) (s : (ProjSpace.stdCoverPullback ι).Idx 0) (i : Fin (n + 1)),
        (Θ ⟨F, (MvPolynomial.mem_homogeneousSubmodule d F).mpr hF⟩ s).val i =
          ProjSpace.restrictFun
            (inf_le_right : (ProjSpace.stdCoverPullback ι).inter s ⊓ ProjSpace.pullbackChart ι i ≤ ProjSpace.pullbackChart ι i)
            ((ι.app (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A) (MvPolynomial.X i)))
                (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A) (MvPolynomial.X i)
                  (HomogeneousLocalization.mk
                    { deg := d
                      num := ⟨F, (MvPolynomial.mem_homogeneousSubmodule d F).mpr hF⟩
                      den := ⟨MvPolynomial.X i ^ d, (MvPolynomial.mem_homogeneousSubmodule d _).mpr
                        (MvPolynomial.isHomogeneous_X_pow i d)⟩
                      den_mem := ⟨d, rfl⟩ })))) ∧
      (∀ x, Θ x ∈ (ProjSpace.twist (ι ≫ ProjSpace.π A n) ι d).H0 (ProjSpace.stdCoverPullback ι)) := by
  obtain ⟨θ, hθ, -⟩ :=
    AlgebraicGeometry.ProjSpace.exists_linearMap_homogeneousSubmodule_twistObj_top_val_eq (k := A) (n := n) ι d
  let ψ : ∀ s : (ProjSpace.stdCoverPullback ι).Idx 0, ↥(MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A d) →ₗ[A]
      (ProjSpace.twist (ι ≫ ProjSpace.π A n) ι d).obj ((ProjSpace.stdCoverPullback ι).inter s) :=
    fun s => (ProjSpace.twist (ι ≫ ProjSpace.π A n) ι d).res (le_top : (ProjSpace.stdCoverPullback ι).inter s ≤ ⊤) ∘ₗ θ
  refine ⟨{ toFun := fun x s => ψ s x,
            map_add' := fun x y => funext fun s => (ψ s).map_add x y,
            map_smul' := fun a x => funext fun s => (ψ s).map_smul a x }, ?_, ?_⟩
  · intro F hF s i
    show ((ProjSpace.twist (ι ≫ ProjSpace.π A n) ι d).res (le_top : (ProjSpace.stdCoverPullback ι).inter s ≤ ⊤)
      (θ ⟨F, (MvPolynomial.mem_homogeneousSubmodule d F).mpr hF⟩)).val i = _
    rw [ProjSpace.twist_res_val]
    exact (congrArg _ (hθ F hF i)).trans (ProjSpace.restrictFun_restrictFun _ _ _)
  · intro x
    exact res_top_mem_H0 (ProjSpace.twist (ι ≫ ProjSpace.π A n) ι d) (ProjSpace.stdCoverPullback ι) (θ x)

def vertex₀ (ι : Z ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A)) [IsClosedImmersion ι] (i : Fin (n + 1)) :
    (ProjSpace.stdCoverPullback ι).Idx 0 :=
  ⟨fun _ => ULift.up i, fun a b hab => absurd (Fin.lt_def.mp hab) (by have := a.isLt; have := b.isLt; omega)⟩

theorem pullbackChart_le_inter_vertex₀ (ι : Z ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A)) [IsClosedImmersion ι]
    (i : Fin (n + 1)) :
    ProjSpace.pullbackChart ι i ≤ (ProjSpace.stdCoverPullback ι).inter (vertex₀ ι i) ⊓ ProjSpace.pullbackChart ι i :=
  le_inf (le_iInf fun _ => le_rfl) le_rfl

theorem theta_eq_zero_iff (ι : Z ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A)) [IsClosedImmersion ι] (d : ℕ)
    (Θ : ↥(MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A d) →ₗ[A] (ProjSpace.twist (ι ≫ ProjSpace.π A n) ι d).cochain (ProjSpace.stdCoverPullback ι) 0)
    (hΘ : ∀ (F : MvPolynomial (Fin (n + 1)) A) (hF : F.IsHomogeneous d) (s : (ProjSpace.stdCoverPullback ι).Idx 0) (i : Fin (n + 1)),
      (Θ ⟨F, (MvPolynomial.mem_homogeneousSubmodule d F).mpr hF⟩ s).val i =
        ProjSpace.restrictFun
          (inf_le_right : (ProjSpace.stdCoverPullback ι).inter s ⊓ ProjSpace.pullbackChart ι i ≤ ProjSpace.pullbackChart ι i)
          ((ι.app (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A) (MvPolynomial.X i)))
                (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A) (MvPolynomial.X i)
                  (HomogeneousLocalization.mk
                    { deg := d
                      num := ⟨F, (MvPolynomial.mem_homogeneousSubmodule d F).mpr hF⟩
                      den := ⟨MvPolynomial.X i ^ d, (MvPolynomial.mem_homogeneousSubmodule d _).mpr
                        (MvPolynomial.isHomogeneous_X_pow i d)⟩
                      den_mem := ⟨d, rfl⟩ }))))
    (F : MvPolynomial (Fin (n + 1)) A) (hF : F.IsHomogeneous d) :
    Θ ⟨F, (MvPolynomial.mem_homogeneousSubmodule d F).mpr hF⟩ = 0 ↔
      ∀ i : Fin (n + 1), ((ι.app (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A) (MvPolynomial.X i)))
                (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A) (MvPolynomial.X i)
                  (HomogeneousLocalization.mk
                    { deg := d
                      num := ⟨F, (MvPolynomial.mem_homogeneousSubmodule d F).mpr hF⟩
                      den := ⟨MvPolynomial.X i ^ d, (MvPolynomial.mem_homogeneousSubmodule d _).mpr
                        (MvPolynomial.isHomogeneous_X_pow i d)⟩
                      den_mem := ⟨d, rfl⟩ }))) = 0 := by
  constructor
  · intro hz i

    have h1 := hΘ F hF (vertex₀ ι i) i
    rw [hz] at h1
    have h2 : ProjSpace.restrictFun
        (inf_le_right : (ProjSpace.stdCoverPullback ι).inter (vertex₀ ι i) ⊓ ProjSpace.pullbackChart ι i ≤
          ProjSpace.pullbackChart ι i)
        ((ι.app (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A) (MvPolynomial.X i)))
          (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A) (MvPolynomial.X i)
            (HomogeneousLocalization.mk
              { deg := d
                num := ⟨F, (MvPolynomial.mem_homogeneousSubmodule d F).mpr hF⟩
                den := ⟨MvPolynomial.X i ^ d, (MvPolynomial.mem_homogeneousSubmodule d _).mpr
                  (MvPolynomial.isHomogeneous_X_pow i d)⟩
                den_mem := ⟨d, rfl⟩ }))) = 0 := by
      rw [← h1]; rfl

    have h3 : ∀ x : Γ(Z, ProjSpace.pullbackChart ι i),
        x = ProjSpace.restrictFun (pullbackChart_le_inter_vertex₀ ι i)
          (ProjSpace.restrictFun
            (inf_le_right : (ProjSpace.stdCoverPullback ι).inter (vertex₀ ι i) ⊓ ProjSpace.pullbackChart ι i ≤
              ProjSpace.pullbackChart ι i) x) := by
      intro x
      rw [ProjSpace.restrictFun_restrictFun]
      exact (ProjSpace.restrictFun_refl x).symm
    rw [h3 ((ι.app (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A) (MvPolynomial.X i)))
          (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A) (MvPolynomial.X i)
            (HomogeneousLocalization.mk
              { deg := d
                num := ⟨F, (MvPolynomial.mem_homogeneousSubmodule d F).mpr hF⟩
                den := ⟨MvPolynomial.X i ^ d, (MvPolynomial.mem_homogeneousSubmodule d _).mpr
                  (MvPolynomial.isHomogeneous_X_pow i d)⟩
                den_mem := ⟨d, rfl⟩ }))), h2, map_zero]
    rfl
  · intro h
    funext s
    refine ProjSpace.twistObj.ext (funext fun i => ?_)
    rw [hΘ F hF s i, h i]
    refine (map_zero _).trans ?_
    rfl

theorem chart_vanish_mul (ι : Z ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A)) (d : ℕ)
    (F : MvPolynomial (Fin (n + 1)) A) (hF : F.IsHomogeneous d)
    (e : ℕ) (G : MvPolynomial (Fin (n + 1)) A) (hG : G.IsHomogeneous e)
    (h0 : ∀ i : Fin (n + 1), ((ι.app (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A) (MvPolynomial.X i)))
                (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A) (MvPolynomial.X i)
                  (HomogeneousLocalization.mk
                    { deg := d
                      num := ⟨F, (MvPolynomial.mem_homogeneousSubmodule d F).mpr hF⟩
                      den := ⟨MvPolynomial.X i ^ d, (MvPolynomial.mem_homogeneousSubmodule d _).mpr
                        (MvPolynomial.isHomogeneous_X_pow i d)⟩
                      den_mem := ⟨d, rfl⟩ }))) = 0) :
    ∀ i : Fin (n + 1), ((ι.app (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A) (MvPolynomial.X i)))
                (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A) (MvPolynomial.X i)
                  (HomogeneousLocalization.mk
                    { deg := (e + d)
                      num := ⟨(G * F), (MvPolynomial.mem_homogeneousSubmodule (e + d) (G * F)).mpr (hG.mul hF)⟩
                      den := ⟨MvPolynomial.X i ^ (e + d), (MvPolynomial.mem_homogeneousSubmodule (e + d) _).mpr
                        (MvPolynomial.isHomogeneous_X_pow i (e + d))⟩
                      den_mem := ⟨(e + d), rfl⟩ }))) = 0 := by
  intro i
  have hmk :
      (HomogeneousLocalization.mk
          { deg := (e + d)
            num := ⟨(G * F), (MvPolynomial.mem_homogeneousSubmodule (e + d) (G * F)).mpr (hG.mul hF)⟩
            den := ⟨MvPolynomial.X i ^ (e + d), (MvPolynomial.mem_homogeneousSubmodule (e + d) _).mpr
              (MvPolynomial.isHomogeneous_X_pow i (e + d))⟩
            den_mem := ⟨(e + d), rfl⟩ } :
        HomogeneousLocalization.Away (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A) (MvPolynomial.X i)) =
      (HomogeneousLocalization.mk
          { deg := e
            num := ⟨G, (MvPolynomial.mem_homogeneousSubmodule e G).mpr hG⟩
            den := ⟨MvPolynomial.X i ^ e, (MvPolynomial.mem_homogeneousSubmodule e _).mpr
              (MvPolynomial.isHomogeneous_X_pow i e)⟩
            den_mem := ⟨e, rfl⟩ } : HomogeneousLocalization.Away (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A) (MvPolynomial.X i)) *
        (HomogeneousLocalization.mk
          { deg := d
            num := ⟨F, (MvPolynomial.mem_homogeneousSubmodule d F).mpr hF⟩
            den := ⟨MvPolynomial.X i ^ d, (MvPolynomial.mem_homogeneousSubmodule d _).mpr
              (MvPolynomial.isHomogeneous_X_pow i d)⟩
            den_mem := ⟨d, rfl⟩ } : HomogeneousLocalization.Away (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A) (MvPolynomial.X i)) := by
    apply HomogeneousLocalization.val_injective
    rw [HomogeneousLocalization.val_mul, HomogeneousLocalization.val_mk, HomogeneousLocalization.val_mk,
      HomogeneousLocalization.val_mk, Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    exact ⟨1, by simp [pow_add]⟩
  rw [hmk, map_mul, map_mul, h0 i, mul_zero]

theorem exists_theta_eq_of_forall_H0 (ι : Z ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A)) [IsClosedImmersion ι] (d : ℕ)
    (Θ : ↥(MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A d) →ₗ[A] (ProjSpace.twist (ι ≫ ProjSpace.π A n) ι d).cochain (ProjSpace.stdCoverPullback ι) 0)
    (hΘ : ∀ (F : MvPolynomial (Fin (n + 1)) A) (hF : F.IsHomogeneous d) (s : (ProjSpace.stdCoverPullback ι).Idx 0) (i : Fin (n + 1)),
      (Θ ⟨F, (MvPolynomial.mem_homogeneousSubmodule d F).mpr hF⟩ s).val i =
        ProjSpace.restrictFun
          (inf_le_right : (ProjSpace.stdCoverPullback ι).inter s ⊓ ProjSpace.pullbackChart ι i ≤ ProjSpace.pullbackChart ι i)
          ((ι.app (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A) (MvPolynomial.X i)))
                (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A) (MvPolynomial.X i)
                  (HomogeneousLocalization.mk
                    { deg := d
                      num := ⟨F, (MvPolynomial.mem_homogeneousSubmodule d F).mpr hF⟩
                      den := ⟨MvPolynomial.X i ^ d, (MvPolynomial.mem_homogeneousSubmodule d _).mpr
                        (MvPolynomial.isHomogeneous_X_pow i d)⟩
                      den_mem := ⟨d, rfl⟩ }))))
    (hb : (∀ c ∈ (ProjSpace.twist (ι ≫ ProjSpace.π A n) ι d).H0 (ProjSpace.stdCoverPullback ι),
          ∃ (F : MvPolynomial (Fin (n + 1)) A) (hF : F.IsHomogeneous d),
            ∀ (s : (ProjSpace.stdCoverPullback ι).Idx 0) (i : Fin (n + 1)),
              (c s).val i =
                ProjSpace.restrictFun
                  (inf_le_right : (ProjSpace.stdCoverPullback ι).inter s ⊓ ProjSpace.pullbackChart ι i ≤ ProjSpace.pullbackChart ι i)
                  ((ι.app (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A) (MvPolynomial.X i)))
                (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A) (MvPolynomial.X i)
                  (HomogeneousLocalization.mk
                    { deg := d
                      num := ⟨F, (MvPolynomial.mem_homogeneousSubmodule d F).mpr hF⟩
                      den := ⟨MvPolynomial.X i ^ d, (MvPolynomial.mem_homogeneousSubmodule d _).mpr
                        (MvPolynomial.isHomogeneous_X_pow i d)⟩
                      den_mem := ⟨d, rfl⟩ })))))
    (c : (ProjSpace.twist (ι ≫ ProjSpace.π A n) ι d).cochain (ProjSpace.stdCoverPullback ι) 0) (hc : c ∈ (ProjSpace.twist (ι ≫ ProjSpace.π A n) ι d).H0 (ProjSpace.stdCoverPullback ι)) :
    ∃ x : ↥(MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A d), Θ x = c := by
  obtain ⟨F, hF, hcF⟩ := hb c hc
  refine ⟨⟨F, (MvPolynomial.mem_homogeneousSubmodule d F).mpr hF⟩, ?_⟩
  funext s
  refine ProjSpace.twistObj.ext (funext fun i => ?_)
  rw [hΘ F hF s i, hcF s i]

set_option maxHeartbeats 1600000 in
theorem local_data {A : Type} [CommRing A] {n : ℕ} {Z : Scheme.{0}}
    (ι : Z ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A)) [IsClosedImmersion ι]
    (A₀ : Type) [CommRing A₀] [IsNoetherianRing A₀] [Algebra A₀ A] {Z₀ : Scheme.{0}}
    (ι₀ : Z₀ ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A₀)) [IsClosedImmersion ι₀]
    (hfl₀ : Flat (ι₀ ≫ ProjSpace.π A₀ n))
    (g : Z ⟶ Z₀)
    (hpb₀ : IsPullback g (ι ≫ ProjSpace.π A n) (ι₀ ≫ ProjSpace.π A₀ n) (Spec.map (CommRingCat.ofHom (algebraMap A₀ A))))
    (hcomp₀ : g ≫ ι₀ = ι ≫ ProjSpace.map A₀ A n)
    (h : ℕ → ℕ) (m d : ℕ) (hd : m ≤ d)
    (Θ₀ : ↥(MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A₀ d) →ₗ[A₀] (ProjSpace.twist (ι₀ ≫ ProjSpace.π A₀ n) ι₀ d).cochain (ProjSpace.stdCoverPullback ι₀) 0)
    (hΘ₀ : ∀ (F : MvPolynomial (Fin (n + 1)) A₀) (hF : F.IsHomogeneous d) (s : (ProjSpace.stdCoverPullback ι₀).Idx 0) (i : Fin (n + 1)),
      (Θ₀ ⟨F, (MvPolynomial.mem_homogeneousSubmodule d F).mpr hF⟩ s).val i =
        ProjSpace.restrictFun
          (inf_le_right : (ProjSpace.stdCoverPullback ι₀).inter s ⊓ ProjSpace.pullbackChart ι₀ i ≤ ProjSpace.pullbackChart ι₀ i)
          ((ι₀.app (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A₀) (MvPolynomial.X i)))
                (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A₀) (MvPolynomial.X i)
                  (HomogeneousLocalization.mk
                    { deg := d
                      num := ⟨F, (MvPolynomial.mem_homogeneousSubmodule d F).mpr hF⟩
                      den := ⟨MvPolynomial.X i ^ d, (MvPolynomial.mem_homogeneousSubmodule d _).mpr
                        (MvPolynomial.isHomogeneous_X_pow i d)⟩
                      den_mem := ⟨d, rfl⟩ }))))
    (hΘ₀ker : ∀ x, Θ₀ x ∈ (ProjSpace.twist (ι₀ ≫ ProjSpace.π A₀ n) ι₀ d).H0 (ProjSpace.stdCoverPullback ι₀))
    (exists_place_above₆ : ∀ (k : Type) [Field k] [IsAlgClosed k] [Algebra A k]
        (Zk : Scheme.{0}) (ιk : Zk ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)) (e : Zk ⟶ Z),
        IsClosedImmersion ιk →
        IsPullback e (ιk ≫ ProjSpace.π k n) (ι ≫ ProjSpace.π A n) (Spec.map (CommRingCat.ofHom (algebraMap A k))) →
        e ≫ ι = ιk ≫ ProjSpace.map A k n →
        ∃ q : Point k n h, (∀ (d' : ℕ), m ≤ d' → ∀ (F : MvPolynomial (Fin (n + 1)) k) (hF : F.IsHomogeneous d'),
          (F ∈ q.I ↔ ∀ i : Fin (n + 1), ((ιk.app (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i)))
                (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i)
                  (HomogeneousLocalization.mk
                    { deg := d'
                      num := ⟨F, (MvPolynomial.mem_homogeneousSubmodule d' F).mpr hF⟩
                      den := ⟨MvPolynomial.X i ^ d', (MvPolynomial.mem_homogeneousSubmodule d' _).mpr
                        (MvPolynomial.isHomogeneous_X_pow i d')⟩
                      den_mem := ⟨d', rfl⟩ }))) = 0)))
    (hREG : ∀ (k : Type) [Field k] (Zk : Scheme.{0})
        (ιk : Zk ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)) [IsClosedImmersion ιk] (q : Point k n h),
        (∀ (d' : ℕ), m ≤ d' → ∀ (F : MvPolynomial (Fin (n + 1)) k) (hF : F.IsHomogeneous d'),
          (F ∈ q.I ↔ ∀ i : Fin (n + 1), ((ιk.app (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i)))
                (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i)
                  (HomogeneousLocalization.mk
                    { deg := d'
                      num := ⟨F, (MvPolynomial.mem_homogeneousSubmodule d' F).mpr hF⟩
                      den := ⟨MvPolynomial.X i ^ d', (MvPolynomial.mem_homogeneousSubmodule d' _).mpr
                        (MvPolynomial.isHomogeneous_X_pow i d')⟩
                      den_mem := ⟨d', rfl⟩ }))) = 0)) →
        ∀ d' : ℕ, m ≤ d' → (∀ i : ℕ, Subsingleton ((ProjSpace.twist (ιk ≫ ProjSpace.π k n) ιk d').HSucc (ProjSpace.stdCoverPullback ιk) i)) ∧ (∀ c ∈ (ProjSpace.twist (ιk ≫ ProjSpace.π k n) ιk d').H0 (ProjSpace.stdCoverPullback ιk),
          ∃ (F : MvPolynomial (Fin (n + 1)) k) (hF : F.IsHomogeneous d'),
            ∀ (s : (ProjSpace.stdCoverPullback ιk).Idx 0) (i : Fin (n + 1)),
              (c s).val i =
                ProjSpace.restrictFun
                  (inf_le_right : (ProjSpace.stdCoverPullback ιk).inter s ⊓ ProjSpace.pullbackChart ιk i ≤ ProjSpace.pullbackChart ιk i)
                  ((ιk.app (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i)))
                (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X i)
                  (HomogeneousLocalization.mk
                    { deg := d'
                      num := ⟨F, (MvPolynomial.mem_homogeneousSubmodule d' F).mpr hF⟩
                      den := ⟨MvPolynomial.X i ^ d', (MvPolynomial.mem_homogeneousSubmodule d' _).mpr
                        (MvPolynomial.isHomogeneous_X_pow i d')⟩
                      den_mem := ⟨d', rfl⟩ })))))
    (𝔮 : PrimeSpectrum A) (𝔭₀ : PrimeSpectrum A₀) (h𝔭₀ : 𝔭₀ = PrimeSpectrum.comap (algebraMap A₀ A) 𝔮)
    (kb : Type) [Field kb] [IsAlgClosed kb] [Algebra A kb] [Algebra A₀ kb]
    (hST : ∀ x : A₀, algebraMap A kb (algebraMap A₀ A x) = algebraMap A₀ kb x)
    [Algebra 𝔭₀.asIdeal.ResidueField kb]
    (hST' : ∀ x : A₀, algebraMap 𝔭₀.asIdeal.ResidueField kb (algebraMap A₀ 𝔭₀.asIdeal.ResidueField x) =
      algebraMap A₀ kb x) :
    ∃ g₀ : A₀, algebraMap A₀ A g₀ ∉ 𝔮.asIdeal ∧
      ∀ (A' : Type) [CommRing A'] [Algebra A₀ A'], IsUnit (algebraMap A₀ A' g₀) →
        Module.Finite A' (LinearMap.ker (((ProjSpace.twist (ι₀ ≫ ProjSpace.π A₀ n) ι₀ d).d (ProjSpace.stdCoverPullback ι₀) 0).baseChange A')) ∧
        Module.Projective A' (LinearMap.ker (((ProjSpace.twist (ι₀ ≫ ProjSpace.π A₀ n) ι₀ d).d (ProjSpace.stdCoverPullback ι₀) 0).baseChange A')) ∧
        (∀ 𝔮' : PrimeSpectrum A', Module.rankAtStalk
          (LinearMap.ker (((ProjSpace.twist (ι₀ ≫ ProjSpace.π A₀ n) ι₀ d).d (ProjSpace.stdCoverPullback ι₀) 0).baseChange A')) 𝔮' = h d) ∧
        LinearMap.ker (((ProjSpace.twist (ι₀ ≫ ProjSpace.π A₀ n) ι₀ d).d (ProjSpace.stdCoverPullback ι₀) 0).baseChange A') ≤ LinearMap.range (Θ₀.baseChange A') := by
  classical
  haveI := IsScalarTower.of_algebraMap_eq (R := A₀) (S := A) (A := kb) fun x => (hST x).symm
  haveI := IsScalarTower.of_algebraMap_eq (R := A₀) (S := 𝔭₀.asIdeal.ResidueField) (A := kb) fun x => (hST' x).symm
  have h8 := AlgebraicGeometry.ProjSpace.exists_isClosedImmersion_isPullback_comp_eq_map ι kb
  obtain ⟨Zk, ιk, hclk, e, hpb, hcomp⟩ := h8
  haveI := hclk
  have hfq := exists_place_above₆ kb Zk ιk e hclk hpb hcomp
  obtain ⟨q, hq⟩ := hfq
  have hreg := hREG kb Zk ιk q hq d hd
  have hG := AlgebraicGeometry.ProjSpace.isPullback_comp_and_comp_eq_map_of_isScalarTower A kb ι₀ ι ιk g e hpb₀ hcomp₀ hpb hcomp
  obtain ⟨hpb', hcomp'⟩ := hG
  have hC := AlgebraicGeometry.ProjSpace.ker_baseChange_le_range_and_finrank_ker_eq_of_point_of_isPullback ι₀ kb ιk (e ≫ g) hpb' hcomp' d Θ₀ hΘ₀ h q (hq d hd) hreg.1 hreg.2
  have hE := Module.ker_baseChange_le_range_and_finrank_eq_of_field_extension
    (fun i => (ProjSpace.twist (ι₀ ≫ ProjSpace.π A₀ n) ι₀ d).cochain (ProjSpace.stdCoverPullback ι₀) i)
    (fun i => (ProjSpace.twist (ι₀ ≫ ProjSpace.π A₀ n) ι₀ d).d (ProjSpace.stdCoverPullback ι₀) i) Θ₀ 𝔭₀.asIdeal.ResidueField kb (h d) hC.1 hC.2.1 hC.2.2
  obtain ⟨hE1, hE2, hE3⟩ := hE

  have hA1 := AlgebraicGeometry.ProjSpace.flat_cochain_twist_and_subsingleton_cochain_of_flat ι₀ hfl₀ d
  have hA2 := AlgebraicGeometry.ProjSpace.finite_H0_twist_and_finite_HSucc_twist_of_isClosedImmersion ι₀ d
  haveI : ∀ i : ℕ, Module.Flat A₀ ((ProjSpace.twist (ι₀ ≫ ProjSpace.π A₀ n) ι₀ d).cochain (ProjSpace.stdCoverPullback ι₀) i) := hA1.1

  have hB := Module.Flat.exists_forall_isUnit_projective_ker_baseChange_of_ker_baseChange_residueField_le_range
    (fun i => (ProjSpace.twist (ι₀ ≫ ProjSpace.π A₀ n) ι₀ d).cochain (ProjSpace.stdCoverPullback ι₀) i)
    (fun i => (ProjSpace.twist (ι₀ ≫ ProjSpace.π A₀ n) ι₀ d).d (ProjSpace.stdCoverPullback ι₀) i)
    (fun i => AlgebraicGeometry.OModulePresheaf.d_comp_d (ProjSpace.twist (ι₀ ≫ ProjSpace.π A₀ n) ι₀ d) (ProjSpace.stdCoverPullback ι₀) i)
    (n + 1) hA1.2 hA2.1 hA2.2 𝔭₀ hE1
  obtain ⟨g₁, hg₁, H₁⟩ := hB

  let Θ' : ↥(MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A₀ d) →ₗ[A₀]
      ↥(LinearMap.ker ((ProjSpace.twist (ι₀ ≫ ProjSpace.π A₀ n) ι₀ d).d (ProjSpace.stdCoverPullback ι₀) 0)) :=
    LinearMap.codRestrict _ Θ₀ hΘ₀ker
  have hΘ' : (LinearMap.ker ((ProjSpace.twist (ι₀ ≫ ProjSpace.π A₀ n) ι₀ d).d (ProjSpace.stdCoverPullback ι₀) 0)).subtype ∘ₗ Θ' = Θ₀ := LinearMap.subtype_comp_codRestrict _ _ _
  have hunitκ : IsUnit (algebraMap A₀ 𝔭₀.asIdeal.ResidueField g₁) := by
    rw [isUnit_iff_ne_zero, ne_eq, Ideal.algebraMap_residueField_eq_zero]; exact hg₁
  obtain ⟨-, -, -, hbijκ, -⟩ := H₁ 𝔭₀.asIdeal.ResidueField hunitκ
  have hsurjκ : Function.Surjective (Θ'.baseChange 𝔭₀.asIdeal.ResidueField) := by
    intro y
    obtain ⟨w, hw⟩ := hE2 (TwoChartCech.kerBaseChangeHom ((ProjSpace.twist (ι₀ ≫ ProjSpace.π A₀ n) ι₀ d).d (ProjSpace.stdCoverPullback ι₀) 0) 𝔭₀.asIdeal.ResidueField y).2
    refine ⟨w, hbijκ.1 ?_⟩
    apply Subtype.ext
    rw [TwoChartCech.kerBaseChangeHom_apply_coe, TwoChartCech.kerBaseChangeHom_apply_coe,
      ← LinearMap.comp_apply, ← LinearMap.baseChange_comp, hΘ', hw, TwoChartCech.kerBaseChangeHom_apply_coe]
  haveI : Module.Finite A₀ ↥(LinearMap.ker ((ProjSpace.twist (ι₀ ≫ ProjSpace.π A₀ n) ι₀ d).d (ProjSpace.stdCoverPullback ι₀) 0)) := hA2.1
  have hF := Module.exists_forall_isUnit_surjective_baseChange_of_surjective_baseChange_residueField Θ' 𝔭₀ hsurjκ
  obtain ⟨g₂, hg₂, H₂⟩ := hF

  refine ⟨g₁ * g₂, ?_, ?_⟩
  · rw [h𝔭₀] at hg₁ hg₂
    intro hmem
    rw [map_mul] at hmem
    rcases 𝔮.isPrime.mem_or_mem hmem with h1 | h2
    · exact hg₁ h1
    · exact hg₂ h2
  intro A' _ _ hunit
  rw [map_mul] at hunit
  obtain ⟨hfinA, hprojA, -, hbijA, hrankA⟩ := H₁ A' (isUnit_of_mul_isUnit_left hunit)
  have hsurjA := H₂ A' (isUnit_of_mul_isUnit_right hunit)
  refine ⟨hfinA, hprojA, fun 𝔮' => (hrankA 𝔮').trans hE3, ?_⟩
  intro x hx
  obtain ⟨y, hy⟩ := hbijA.2 ⟨x, hx⟩
  obtain ⟨w, hw⟩ := hsurjA y
  refine ⟨w, ?_⟩
  have := congrArg (fun t => (TwoChartCech.kerBaseChangeHom ((ProjSpace.twist (ι₀ ≫ ProjSpace.π A₀ n) ι₀ d).d (ProjSpace.stdCoverPullback ι₀) 0) A' t : A' ⊗[A₀] (ProjSpace.twist (ι₀ ≫ ProjSpace.π A₀ n) ι₀ d).cochain (ProjSpace.stdCoverPullback ι₀) 0)) hw
  rw [hy, TwoChartCech.kerBaseChangeHom_apply_coe, ← LinearMap.comp_apply, ← LinearMap.baseChange_comp, hΘ'] at this
  exact this

end PointOfFlatSubscheme

open PointOfFlatSubscheme in
set_option maxHeartbeats 3200000 in
theorem solution
    (n : ℕ) (P : Polynomial ℚ)
    (hP : ∃ (K : Type) (_ : Field K) (I : Ideal (MvPolynomial (Fin (n + 1)) K)),
      (∀ p ∈ I, ∀ d : ℕ, homogeneousComponent d p ∈ I) ∧
      ∃ d₁ : ℕ, ∀ d : ℕ, d₁ ≤ d → (Module.finrank K (piece I d) : ℚ) = P.eval (d : ℚ)) :
    ∃ D₀ : ℕ, ∀ m : ℕ, D₀ ≤ m → ∀ (A : Type) [CommRing A] (Z : Scheme.{0})
      (ι : Z ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A)),
      IsClosedImmersion ι → Flat (ι ≫ ProjSpace.π A n) → LocallyOfFinitePresentation (ι ≫ ProjSpace.π A n) →
      (∀ (k : Type) [Field k] [IsAlgClosed k] [Algebra A k]
          (Zk : Scheme.{0}) (ιk : Zk ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)) (e : Zk ⟶ Z),
          IsClosedImmersion ιk →
          IsPullback e (ιk ≫ ProjSpace.π k n) (ι ≫ ProjSpace.π A n) (Spec.map (CommRingCat.ofHom (algebraMap A k))) →
          e ≫ ι = ιk ≫ ProjSpace.map A k n →
          ∃ q : Point k n (hilbertFunctionOf n P m), ∀ (d : ℕ), m ≤ d →
            ∀ (F : MvPolynomial (Fin (n + 1)) k) (hF : F.IsHomogeneous d),
              (F ∈ q.I ↔ ∀ i : Fin (n + 1),
            ιk.app (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (X i))
              ((Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (X i))
                (HomogeneousLocalization.mk
                  { deg := d
                    num := ⟨F, (MvPolynomial.mem_homogeneousSubmodule d F).mpr hF⟩
                    den := ⟨X i ^ d, (MvPolynomial.mem_homogeneousSubmodule d _).mpr (MvPolynomial.isHomogeneous_X_pow i d)⟩
                    den_mem := ⟨d, rfl⟩ })) = 0)) →
      ∃ p : Point A n (hilbertFunctionOf n P m),
        p.I = Ideal.span { F : MvPolynomial (Fin (n + 1)) A | ∃ (d : ℕ) (hF : F.IsHomogeneous d), m ≤ d ∧
          ∀ i : Fin (n + 1),
            ι.app (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A) (X i))
              ((Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A) (X i))
                (HomogeneousLocalization.mk
                  { deg := d
                    num := ⟨F, (MvPolynomial.mem_homogeneousSubmodule d F).mpr hF⟩
                    den := ⟨X i ^ d, (MvPolynomial.mem_homogeneousSubmodule d _).mpr (MvPolynomial.isHomogeneous_X_pow i d)⟩
                    den_mem := ⟨d, rfl⟩ })) = 0 } := by
  classical
  obtain ⟨D₀, hREG⟩ :=
    AlgebraicGeometry.HilbertFunctor.exists_forall_subsingleton_HSucc_twist_and_forall_H0_exists_of_point_hilbertFunctionOf n P hP
  refine ⟨D₀, fun m hm A _ Z ι hcl hfl hlfp exists_place_above₆ => ?_⟩
  haveI := hcl

  obtain ⟨A₀, hA₀, Z₀, ι₀, g, hcl₀, hfl₀, hlfp₀, hpb₀, hcomp₀⟩ :=
    AlgebraicGeometry.ProjSpace.exists_fg_subalgebra_isClosedImmersion_flat_isPullback_comp_map_of_isClosedImmersion_of_flat_of_locallyOfFinitePresentation n Z ι hcl hfl hlfp
  haveI := hcl₀
  haveI : IsNoetherianRing ↥A₀ := by
    haveI : Algebra.FiniteType ℤ ↥A₀ := ⟨(Subalgebra.fg_top A₀).mpr hA₀⟩
    exact Algebra.FiniteType.isNoetherianRing ℤ ↥A₀

  choose Θ₀ hΘ₀ hΘ₀ker using fun d => exists_theta (A := ↥A₀) ι₀ d
  choose Θ hΘ hΘker using fun d => exists_theta (A := A) ι d

  have hH : ∀ d : ℕ, m ≤ d →
      Module.Finite A (LinearMap.ker (((ProjSpace.twist (ι₀ ≫ ProjSpace.π ↥A₀ n) ι₀ d).d (ProjSpace.stdCoverPullback ι₀) 0).baseChange A)) ∧
      Module.Projective A (LinearMap.ker (((ProjSpace.twist (ι₀ ≫ ProjSpace.π ↥A₀ n) ι₀ d).d (ProjSpace.stdCoverPullback ι₀) 0).baseChange A)) ∧
      (∀ 𝔮 : PrimeSpectrum A, Module.rankAtStalk
        (LinearMap.ker (((ProjSpace.twist (ι₀ ≫ ProjSpace.π ↥A₀ n) ι₀ d).d (ProjSpace.stdCoverPullback ι₀) 0).baseChange A)) 𝔮 = hilbertFunctionOf n P m d) ∧
      LinearMap.ker (((ProjSpace.twist (ι₀ ≫ ProjSpace.π ↥A₀ n) ι₀ d).d (ProjSpace.stdCoverPullback ι₀) 0).baseChange A) ≤ LinearMap.range ((Θ₀ d).baseChange A) := by
    intro d hd
    refine Module.finite_projective_ker_baseChange_of_forall_exists_isUnit A (((ProjSpace.twist (ι₀ ≫ ProjSpace.π ↥A₀ n) ι₀ d).d (ProjSpace.stdCoverPullback ι₀) 0)) (Θ₀ d) (hilbertFunctionOf n P m d) (fun 𝔮 => ?_)

    letI algκ : Algebra (PrimeSpectrum.comap (algebraMap (↥A₀) A) 𝔮).asIdeal.ResidueField
        (AlgebraicClosure 𝔮.asIdeal.ResidueField) :=
      ((algebraMap 𝔮.asIdeal.ResidueField (AlgebraicClosure 𝔮.asIdeal.ResidueField)).comp
        (Ideal.ResidueField.map (PrimeSpectrum.comap (algebraMap (↥A₀) A) 𝔮).asIdeal 𝔮.asIdeal
          (algebraMap (↥A₀) A) rfl)).toAlgebra
    exact local_data ι (↥A₀) ι₀ hfl₀ g hpb₀ hcomp₀ (hilbertFunctionOf n P m) m d hd (Θ₀ d) (hΘ₀ d) (hΘ₀ker d)
      exists_place_above₆ (hREG m hm) 𝔮 (PrimeSpectrum.comap (algebraMap (↥A₀) A) 𝔮) rfl
      (AlgebraicClosure 𝔮.asIdeal.ResidueField)
      (fun x => (IsScalarTower.algebraMap_apply (↥A₀) A (AlgebraicClosure 𝔮.asIdeal.ResidueField) x).symm)
      (fun x => by
        rw [RingHom.algebraMap_toAlgebra, RingHom.comp_apply, Ideal.ResidueField.map_algebraMap]
        exact (IsScalarTower.algebraMap_apply (↥A₀) 𝔮.asIdeal.ResidueField
          (AlgebraicClosure 𝔮.asIdeal.ResidueField) x).symm)

  have hI := fun d (hd : m ≤ d) =>
    AlgebraicGeometry.ProjSpace.finite_projective_H0_twist_of_ker_baseChange_of_isPullback ι₀ A ι g hpb₀ hcomp₀ d (Θ₀ d) (hΘ₀ d)
      (hilbertFunctionOf n P m d) (hH d hd).1 (hH d hd).2.1 (hH d hd).2.2.1 (hH d hd).2.2.2

  let ΘZ : ∀ d : ℕ, ↥(MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A d) →ₗ[A] ↥((ProjSpace.twist (ι ≫ ProjSpace.π A n) ι d).H0 (ProjSpace.stdCoverPullback ι)) :=
    fun d => LinearMap.codRestrict _ (Θ d) (hΘker d)
  obtain ⟨p, hp⟩ := AlgebraicGeometry.HilbertFunctor.exists_point_I_eq_span_of_forall_surjective_of_forall_projective n m A (hilbertFunctionOf n P m)
    (fun d hdm => by simp [hilbertFunctionOf, hdm])
    (fun d => ↥((ProjSpace.twist (ι ≫ ProjSpace.π A n) ι d).H0 (ProjSpace.stdCoverPullback ι))) ΘZ
    (fun d hd => (hI d hd).1) (fun d hd => (hI d hd).2.1) (fun d hd => (hI d hd).2.2.1)
    (fun d hd => fun y => by
      obtain ⟨x, hx⟩ := exists_theta_eq_of_forall_H0 ι d (Θ d) (hΘ d) (hI d hd).2.2.2 y.1 y.2
      exact ⟨x, Subtype.ext hx⟩)
    (fun d hd F hF e G hG hzero => by
      apply Subtype.ext
      have hF0 : Θ d ⟨F, (MvPolynomial.mem_homogeneousSubmodule d F).mpr hF⟩ = 0 := congrArg Subtype.val hzero
      exact (theta_eq_zero_iff ι (e + d) (Θ (e + d)) (hΘ (e + d)) (G * F) (hG.mul hF)).mpr
        (chart_vanish_mul ι d F hF e G hG ((theta_eq_zero_iff ι d (Θ d) (hΘ d) F hF).mp hF0)))
  refine ⟨p, ?_⟩
  rw [hp]
  congr 1
  ext F
  simp only [Set.mem_setOf_eq]
  refine exists_congr fun d => exists_congr fun hF => and_congr_right fun _ => ?_
  exact (Iff.intro (fun h => congrArg Subtype.val h) (fun h => Subtype.ext h)).trans
    (theta_eq_zero_iff ι d (Θ d) (hΘ d) F hF)
end
end S_AlgebraicGeometry_HilbertFunctor_exists_point_I_eq_span_of_isClosedImmersion_of_flat_of_locallyOfFinitePresentation
end FermatProofs
end
section
attribute [-instance] AlgebraicGeometry.OModulePresheaf.isScalarTower AlgebraicGeometry.Scheme.OrderedAffineCover.instLinearOrder AlgebraicGeometry.OModulePresheaf.module AlgebraicGeometry.Scheme.OrderedAffineCover.instFintype AlgebraicGeometry.Scheme.OrderedAffineCover.instFintypeIdx AlgebraicGeometry.OModulePresheaf.addCommGroup AlgebraicGeometry.Scheme.OrderedAffineCover.instDecidableEqIdx AlgebraicGeometry.OModulePresheaf.moduleSections TwoChartCech.Sections.M0_moduleA TwoChartCech.Sections.M1_module TwoChartCech.Cover.A01_algebra TwoChartCech.Cover.A0_algebra TwoChartCech.Cover.A1_commRing TwoChartCech.Cover.A1_algebra TwoChartCech.Sections.M01_module TwoChartCech.Sections.M0_addCommGroup TwoChartCech.Sections.M0_tower TwoChartCech.Sections.M01_addCommGroup TwoChartCech.Cover.A0_commRing TwoChartCech.Sections.M1_tower TwoChartCech.Sections.M01_moduleA TwoChartCech.Sections.M0_module TwoChartCech.Sections.M1_moduleA TwoChartCech.Sections.M1_addCommGroup TwoChartCech.Cover.A01_commRing TwoChartCech.Sections.M01_tower CoherentBaseChange.TwoTermComplex.C0_module CoherentBaseChange.TwoTermComplex.C0_addCommGroup CoherentBaseChange.TwoTermComplex.C1_module CoherentBaseChange.TwoTermComplex.C1_addCommGroup CoherentBaseChange.TwoTermComplex.C0_free CoherentBaseChange.TwoTermComplex.C1_finite CoherentBaseChange.TwoTermComplex.C0_finite CoherentBaseChange.TwoTermComplex.C1_free AlgebraicGeometry.ProjSpace.twistObj.addCommGroup AlgebraicGeometry.ProjSpace.twistFam.module AlgebraicGeometry.ProjSpace.twistObj.module AlgebraicGeometry.ProjSpace.twistObj.moduleSections AlgebraicGeometry.ProjSpace.twistFam.addCommGroup ProjSpaceCech.GradedModule.H.module
attribute [-instance] ProjSpaceCech.GradedModule.H.addCommGroup ProjSpaceCech.GradedModule.sec.instAdd ProjSpaceCech.GradedModule.sec.instNeg ProjSpaceCech.GradedModule.addCommGroup₂ ProjSpaceCech.GradedModule.Frac.setoid ProjSpaceCech.GradedModule.modR ProjSpaceCech.GradedModule.sec.instModule ProjSpaceCech.GradedModule.sec.instAddCommGroup ProjSpaceCech.GradedModule.sec.instZero ProjSpaceCech.GradedModule.Presentation.fJ ProjSpaceCech.GradedModule.sec.instSMul ProjSpaceCech.Twist.H.module ProjSpaceCech.Idx.instFintype ProjSpaceCech.Twist.H.addCommGroup ProjSpaceCech.Idx.instDecidableEq ProjSpaceCech.Twist.Mon.instDecidableEq ProjSpaceCech.Twist.cochain.instAddCommGroup ProjSpaceCech.Twist.cochain.instModule AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero PresheafOfModules.instMonoidalClosed PresheafOfModules.InternalHom.instModuleCarrierObjOppositeCommRingCatSubtypePiFamilyMemAddSubgroupNaturalFamilies PresheafOfModules.InternalHom.instModuleCarrierObjOppositeRingCatCompCommRingCatForget₂RingHomCarrierCarrierAbPresheaf PresheafOfModules.InternalHom.instSMulCarrierObjOppositeCommRingCatSubtypePiFamilyMemAddSubgroupNaturalFamilies AlgebraicGeometry.Scheme.PresheafOfModules.symmetricCategory SheafOfModules.instFaithfulRingSheafPModToPMod SheafOfModules.symmetricCategory AlgebraicGeometry.Scheme.PresheafOfModules.monoidalCategory AlgebraicGeometry.Scheme.PresheafOfModules.monoidalClosed SheafOfModules.instFullRingSheafPModToPMod SheafOfModules.monoidalCategory AlgebraicGeometry.Scheme.Modules.symmetricCategory SheafOfModules.monoidalClosed SheafOfModules.instIsLocalizationPModRingSheafSheafifyFunctorPresheafW SheafOfModules.sheafifyFunctor_monoidal AlgebraicGeometry.Scheme.Modules.monoidalClosed AlgebraicGeometry.instMonoidalPresheafOfModulesModulesSheafify AlgebraicGeometry.Scheme.Modules.monoidalCategory PresheafOfModules.PullbackMonoidal.pullback_monoidal PresheafOfModules.PullbackMonoidal.isIso_δ PresheafOfModules.pushforward_laxMonoidal
attribute [-instance] PresheafOfModules.PullbackMonoidal.isIso_η PresheafOfModules.free_monoidal PresheafOfModules.restrictScalars_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_pullback_oplax_tensorator PresheafOfModules.pullback_oplaxMonoidal PresheafOfModules.PullbackMonoidal.instPreservesColimitsOfSizeCompOppositeCommRingCatRingCatForget₂RingHomCarrierCarrierPb PresheafOfModules.pullback_monoidal' AlgebraicGeometry.Scheme.Modules.preservesBinaryProducts_opensMap AlgebraicGeometry.Scheme.Modules.pullback_monoidal AlgebraicGeometry.Scheme.Modules.sheafify_isLocalization' AlgebraicGeometry.Scheme.Modules.preservesTerminal_opensMap AlgebraicGeometry.Scheme.Modules.pullback₀_monoidal AlgebraicGeometry.Scheme.Modules.preservesFiniteProducts_opensMap AlgebraicGeometry.Scheme.Modules.instLiftingPresheafOfModulesSheafifyPresheafWOpensCarrierCarrierCommRingCatGrothendieckTopologyObjFunctorOppositeIsSheafSheafCompPullback₀Pullback AlgebraicGeometry.Scheme.Hom.opensMapFinal AlgebraicGeometry.RelPicard.RigidifiedLineBundle.setoid AlgebraicGeometry.RelPicard.RigidifiedLineBundle.instInhabited AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I AlgebraicGeometry.Scheme.Modules.GlueOfCocycle.instSMulCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensSubtypeForallMinMemAddSubgroupFamilies AlgebraicGeometry.Scheme.Modules.GlueOfCocycle.instModulePreGlue AlgebraicGeometry.Scheme.Modules.GlueOfCocycle.instModuleCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensSubtypeForallMinMemAddSubgroupFamilies IsDirectLimit.Module.instDirectLimitCoeLinearMapIdOfOfNonempty
attribute [-instance] AlgebraicGeometry.SubalgebraStages.compactSpace_pullback AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_pullback AlgebraicGeometry.SubalgebraStages.compactSpace_obj AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_obj AlgebraicGeometry.SubalgebraStages.quasiCompact_snd AlgebraicGeometry.SubalgebraStages.isAffineHom_leg AlgebraicGeometry.SubalgebraStages.isAffineHom_trans AlgebraicGeometry.SubalgebraStages.isAffineHom_diagram_map AlgebraicGeometry.SubalgebraStages.quasiSeparated_snd AlgebraicGeometry.SubalgebraStages.isCofiltered_op
attribute [-simp] AlgebraicGeometry.Scheme.OrderedAffineCover.mk.injEq AlgebraicGeometry.OModulePresheaf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.sizeOf_spec AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U1 AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U0 TwoChartCech.Sections.mk.injEq TwoChartCech.Cover.mk.injEq TwoChartCech.GrothendieckComplex.mk.injEq TwoChartCech.Sections.mk.sizeOf_spec TwoChartCech.Cover.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r0_apply TwoChartCech.GrothendieckComplex.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r1_apply CoherentBaseChange.TwoTermComplex.mk.sizeOf_spec CoherentBaseChange.TwoTermComplex.mk.injEq AlgebraicGeometry.ProjSpace.twistObj.mk.injEq AlgebraicGeometry.ProjSpace.twistObj.zero_val AlgebraicGeometry.ProjSpace.twistObj.add_val AlgebraicGeometry.ProjSpace.twist_res_val AlgebraicGeometry.ProjSpace.twist_smul_val AlgebraicGeometry.ProjSpace.twistGradeToObj_val AlgebraicGeometry.ProjSpace.twistObj.smul_val AlgebraicGeometry.ProjSpace.twistGradeEquiv_apply_val AlgebraicGeometry.ProjSpace.twistObj.mk.sizeOf_spec ProjSpaceCech.GradedModule.mk.injEq ProjSpaceCech.GradedModule.mk.sizeOf_spec ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec ProjSpaceCech.GradedModule.Presentation.mk.injEq ProjSpaceCech.GradedModule.Frac.mk.injEq ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.shift_toLinearMap ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app
attribute [-simp] AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq AlgebraicGeometry.OModulePresheaf.prod_obj AlgebraicGeometry.OModulePresheaf.restrOpen_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq AlgebraicGeometry.OModulePresheaf.pushforward_obj AlgebraicGeometry.OModulePresheaf.im_obj AlgebraicGeometry.OModulePresheaf.pow_obj AlgebraicGeometry.OModulePresheaf.fstHom_app AlgebraicGeometry.OModulePresheaf.ker_obj AlgebraicGeometry.OModulePresheaf.coker_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U AlgebraicGeometry.OModulePresheaf.sndHom_app AlgebraicGeometry.Scheme.Modules.ProjPresentation.mk.injEq AlgebraicGeometry.Scheme.Modules.ProjPresentation.mk.sizeOf_spec AlgebraicGeometry.Scheme.Modules.tensorPow_zero AlgebraicGeometry.Scheme.Modules.tensorPow_succ PresheafOfModules.InternalHom.presheaf_map_apply PresheafOfModules.InternalHom.curryFamily_app PresheafOfModules.InternalHom.add_app PresheafOfModules.InternalHom.smul_app PresheafOfModules.InternalHom.zero_app PresheafOfModules.ihomObj_map_val PresheafOfModules.ihomFunctor_map PresheafOfModules.InternalHom.restrict_app PresheafOfModules.InternalHom.postcomp_app PresheafOfModules.InternalHom.neg_app PresheafOfModules.curry'_app_val PresheafOfModules.InternalHom.presheaf_obj
attribute [-simp] PresheafOfModules.ihomFunctor_obj PresheafOfModules.ihomObj_obj PresheafOfModules.InternalHom.sub_app PresheafOfModules.ihomMap_app_val SheafOfModules.tensorUnit_eq AlgebraicGeometry.Scheme.Modules.tensorUnit_eq PresheafOfModules.freeεIso_hom_app PresheafOfModules.freeμIso_hom_app AlgebraicGeometry.Scheme.Modules.tensorSections_zero_right AlgebraicGeometry.Scheme.Modules.map_unitSection AlgebraicGeometry.Scheme.Modules.tensorSectionsBilin_apply AlgebraicGeometry.Scheme.Modules.tensorPowSection_zero AlgebraicGeometry.Scheme.Modules.tensorSections_zero_left AlgebraicGeometry.RelPicard.RigidifiedLineBundle.mk.sizeOf_spec AlgebraicGeometry.RelPicard.RigidifiedLineBundle.mk.injEq NeronModelInfra.specGenericFibreInclusion_eq NeronModelInfra.genericFibreRestrict_coe_comp_snd NeronModelInfra.genericFibreRestrict_coe_comp_fst AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq AlgebraicGeometry.Scheme.Modules.glueComponent_glueMk AlgebraicGeometry.Scheme.Modules.UnitCocycle.mk.injEq AlgebraicGeometry.Scheme.Modules.UnitCocycle.mk.sizeOf_spec IsDirectLimit.Module.linearEquiv_symm_apply IsDirectLimit.linearEquiv_symm_apply IsDirectLimit.lift_of IsDirectLimit.Module.linearEquiv_apply IsDirectLimit.Module.lift_of IsDirectLimit.Equiv_apply AlgebraicGeometry.SubalgebraStages.specCone_π_app AlgebraicGeometry.SubalgebraStages.specLeg_specHom
attribute [-simp] AlgebraicGeometry.SubalgebraStages.specLeg_specTrans AlgebraicGeometry.SubalgebraStages.cone_pt AlgebraicGeometry.SubalgebraStages.trans_fst AlgebraicGeometry.SubalgebraStages.diagram_obj AlgebraicGeometry.SubalgebraStages.leg_snd AlgebraicGeometry.SubalgebraStages.diagram_map AlgebraicGeometry.SubalgebraStages.specTrans_refl AlgebraicGeometry.SubalgebraStages.trans_snd AlgebraicGeometry.SubalgebraStages.specTrans_specHom AlgebraicGeometry.SubalgebraStages.specCone_pt AlgebraicGeometry.SubalgebraStages.cone_π_app AlgebraicGeometry.SubalgebraStages.specDiagram_map AlgebraicGeometry.SubalgebraStages.specDiagram_obj AlgebraicGeometry.SubalgebraStages.leg_fst AlgebraicGeometry.SubalgebraStages.leg_trans

set_option autoImplicit false
open MvPolynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.HilbertFunctor
attribute [local instance] MvPolynomial.gradedAlgebra

theorem AlgebraicGeometry.HilbertFunctor.exists_point_I_eq_span_of_isClosedImmersion_of_flat_of_locallyOfFinitePresentation
    (n : ℕ) (P : Polynomial ℚ)
    (hP : ∃ (K : Type) (_ : Field K) (I : Ideal (MvPolynomial (Fin (n + 1)) K)),
      (∀ p ∈ I, ∀ d : ℕ, homogeneousComponent d p ∈ I) ∧
      ∃ d₁ : ℕ, ∀ d : ℕ, d₁ ≤ d → (Module.finrank K (piece I d) : ℚ) = P.eval (d : ℚ)) :
    ∃ D₀ : ℕ, ∀ m : ℕ, D₀ ≤ m → ∀ (A : Type) [CommRing A] (Z : Scheme.{0})
      (ι : Z ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A)),
      IsClosedImmersion ι → Flat (ι ≫ ProjSpace.π A n) → LocallyOfFinitePresentation (ι ≫ ProjSpace.π A n) →
      (∀ (k : Type) [Field k] [IsAlgClosed k] [Algebra A k]
          (Zk : Scheme.{0}) (ιk : Zk ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)) (e : Zk ⟶ Z),
          IsClosedImmersion ιk →
          IsPullback e (ιk ≫ ProjSpace.π k n) (ι ≫ ProjSpace.π A n) (Spec.map (CommRingCat.ofHom (algebraMap A k))) →
          e ≫ ι = ιk ≫ ProjSpace.map A k n →
          ∃ q : Point k n (hilbertFunctionOf n P m), ∀ (d : ℕ), m ≤ d →
            ∀ (F : MvPolynomial (Fin (n + 1)) k) (hF : F.IsHomogeneous d),
              (F ∈ q.I ↔ ∀ i : Fin (n + 1),
            ιk.app (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (X i))
              ((Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (X i))
                (HomogeneousLocalization.mk
                  { deg := d
                    num := ⟨F, (MvPolynomial.mem_homogeneousSubmodule d F).mpr hF⟩
                    den := ⟨X i ^ d, (MvPolynomial.mem_homogeneousSubmodule d _).mpr (MvPolynomial.isHomogeneous_X_pow i d)⟩
                    den_mem := ⟨d, rfl⟩ })) = 0)) →
      ∃ p : Point A n (hilbertFunctionOf n P m),
        p.I = Ideal.span { F : MvPolynomial (Fin (n + 1)) A | ∃ (d : ℕ) (hF : F.IsHomogeneous d), m ≤ d ∧
          ∀ i : Fin (n + 1),
            ι.app (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A) (X i))
              ((Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A) (X i))
                (HomogeneousLocalization.mk
                  { deg := d
                    num := ⟨F, (MvPolynomial.mem_homogeneousSubmodule d F).mpr hF⟩
                    den := ⟨X i ^ d, (MvPolynomial.mem_homogeneousSubmodule d _).mpr (MvPolynomial.isHomogeneous_X_pow i d)⟩
                    den_mem := ⟨d, rfl⟩ })) = 0 } := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_HilbertFunctor_exists_point_I_eq_span_of_isClosedImmersion_of_flat_of_locallyOfFinitePresentation.solution
end
