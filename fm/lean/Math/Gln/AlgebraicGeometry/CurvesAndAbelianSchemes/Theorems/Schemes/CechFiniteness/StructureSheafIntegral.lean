import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ProjectiveSpace.Basic
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.RationalMap
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Mathlib.RingTheory.TensorProduct.Basic
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ModulePresheaf.LerayDoubleComplex
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Leray.RowsExact
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Leray.AugmentationCommutesWithDifferential
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.LinearAlgebra.Quotient.Pi
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ProjectiveSpace.StandardCover
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.CechFiniteness.StructureSheafProjective
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Leray.ChowDirectImageCoherent
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Leray.ChowDirectImageQuasicoherent
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Leray.ChowDirectImageSupport
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Leray.ChowShortExactSequence
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.HomologicalAlgebra.DoubleComplex.FinitenessOfBottomRow
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.HomologicalAlgebra.DoubleComplex.BoundedSpectralSequence
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.CechFiniteness.ShortExactLeft
import Mathlib.RingTheory.Noetherian.Basic
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.CechCohomology.OrderedAffineCover
section
namespace FermatProofs.S_AlgebraicGeometry_ChowDatum_nonempty

set_option autoImplicit false
set_option maxHeartbeats 6400000
set_option synthInstance.maxHeartbeats 1600000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits TopologicalSpace MvPolynomial

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "Spec.map_comp Scheme.Hom.resLE_comp_ι IsLocallyNoetherian Scheme.IdealSheafData.ideal_bot IsOpenImmersion.lift Surjective Scheme.IdealSheafData.radical_ideal Scheme.IdealSheafData.le_support_iff_le_vanishingIdeal IsProper LocallyOfFiniteType.isLocallyNoetherian Scheme.Opens.range_ι Scheme.Hom IsSchemeTheoreticallyDominant.isReduced QuasiCompact Scheme.Pullback.range_fst IsAffine Scheme.topIso Scheme.Hom.support_ker LocallyOfFiniteType Spec IsIntegral Scheme.IdealSheafData.range_subschemeι Spec.map Scheme.toSpecΓ_naturality Scheme ext_of_isDominant Proj.fromOfGlobalSections_toSpecZero QuasiCompact.compactSpace_of_compactSpace ext_of_isDominant_of_isSeparated IsOpenImmersion Scheme.Hom.comp_base Proj IsSchemeTheoreticallyDominant IsClosedImmersion.iff_isProper_and_mono IsClosedImmersion.spec_of_surjective Scheme.IdealSheafData.ext_of_iSup_eq_top IsClosedImmersion IsReduced IsSeparated Proj.fromOfGlobalSections_preimage_basicOpen IsClosedImmersion.lift ext_to_Spec isAffineOpen_top toSpecΓ_SpecMap_ΓSpecIso_inv IsClosedImmersion.lift_fac IsProper.of_comp Scheme.pullback_map_isOpenImmersion Proj.basicOpen Proj.fromOfGlobalSections_resLE Scheme.isBasis_affineOpens IsDominant IsAffineOpen Scheme.Hom.toImage IsNoetherian Scheme.Hom.preimage_iSup Scheme.Hom.ker_apply Scheme.Opens Scheme.homOfLE_ι Scheme.basicOpen_one isIso_of_isClosedImmersion_of_surjective Scheme.Hom.toImage_app_injective Scheme.Hom.comp_preimage Proj.fromOfGlobalSections isReduced_of_isOpenImmersion Scheme.Hom.toImage_imageι Scheme.IdealSheafData.vanishingIdeal_support IsOpenImmersion.lift_fac toSpecΓ IsAffine.affine range_eq_univ Proj.toBasicOpenOfGlobalSections Scheme.IdealSheafData Scheme.ΓSpecIso isIntegral_of_irreducibleSpace_of_isReduced ProjSpace.grad0Equiv ProjSpace.π ProjSpace.prodOver ProjSpace.prodOverπ ProjSpace.isProper_prodOverπ ProjSpace.prodProjection ProjSpace.prodProjection_comp_π ProjSpace.prodLift ProjSpace.prodLift_comp_prodOverπ ProjSpace.prodLift_comp_prodProjection ChowDatum"
p2m_open "AlgebraicGeometry"

attribute [local instance] MvPolynomial.gradedAlgebra

namespace ChowLemma

structure FinAffCover (V : Scheme.{u}) where

  ι : Type u
  [fι : Fintype ι]
  [linι : LinearOrder ι]

  U : ι → V.Opens

  hU : ∀ i, IsAffineOpen (U i)

  hcov : ⨆ i, U i = ⊤

attribute [scoped instance] FinAffCover.fι FinAffCover.linι

theorem FinAffCover.exists_of_isProper {R : Type u} [CommRing R] {V : Scheme.{u}}
    (π : V ⟶ Spec (CommRingCat.of R)) [IsProper π] :
    Nonempty (FinAffCover V) := by
  haveI : CompactSpace V := QuasiCompact.compactSpace_of_compactSpace π

  have hcov_all : (⊤ : Set V) ⊆ ⋃ W : V.affineOpens, (W.1 : Set V) := fun x _ => by
    obtain ⟨W, hWaff, hxW, -⟩ :=
      TopologicalSpace.Opens.isBasis_iff_nbhd.mp V.isBasis_affineOpens
        (show x ∈ (⊤ : V.Opens) from trivial)
    exact Set.mem_iUnion.mpr ⟨⟨W, hWaff⟩, hxW⟩
  obtain ⟨S, hS⟩ := isCompact_univ.elim_finite_subcover (fun W : V.affineOpens => (W.1 : Set V))
    (fun W => W.1.2) hcov_all

  let _lo : LinearOrder V.affineOpens := IsWellOrder.linearOrder WellOrderingRel
  refine ⟨{ ι := S, U := fun i => i.1.1, hU := fun i => i.1.2, hcov := ?_ }⟩
  refine le_antisymm le_top (fun x _ => ?_)
  rcases Set.mem_iUnion₂.mp (hS (Set.mem_univ x)) with ⟨W, hWS, hxW⟩
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨W, hWS⟩, hxW⟩

section CanonicalAlg

variable {R : Type u} [CommRing R] {V : Scheme.{u}} (π : V ⟶ Spec (CommRingCat.of R))

@[reducible] def canonicalAlg (W : V.Opens) : Algebra R Γ(V, W) :=
  ((V.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op).hom.comp
    (π.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom)).toAlgebra

theorem canonicalAlgebra_algebraMap_compatible (W : V.Opens) :
    ∀ c, letI := canonicalAlg π W
      algebraMap R Γ(V, W) c = (V.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op).hom
        (π.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom c)) :=
  fun _ => rfl

end CanonicalAlg

section PerChart

open AlgebraicGeometry.Proj

variable {R : Type u} [CommRing R] {V : Scheme.{u}} (π : V ⟶ Spec (.of R)) [IsProper π]
variable (W : V.Opens) (hW : IsAffineOpen W)
include hW

theorem gammaFiniteType :
    letI := canonicalAlg π W
    Algebra.FiniteType R Γ(V, W) := by
  letI := canonicalAlg π W
  have happ : (π.appLE ⊤ W le_top).hom.FiniteType :=
    π.finiteType_appLE (isAffineOpen_top _) hW le_top
  have hcomp : ((π.appLE ⊤ W le_top).hom.comp
      (Scheme.ΓSpecIso (.of R)).symm.commRingCatIsoToRingEquiv.toRingHom).FiniteType :=
    RingHom.finiteType_respectsIso.2 _ _ happ
  refine RingHom.finiteType_algebraMap.mp ?_
  convert hcomp using 2
  exact RingHom.ext fun _ => rfl

def chartN : ℕ :=
  letI := canonicalAlg π W
  (Algebra.FiniteType.iff_quotient_mvPolynomial''.mp
    (gammaFiniteType π W hW)).choose

local notation "𝒜W" =>
  MvPolynomial.homogeneousSubmodule (Fin (chartN π W hW + 1)) R

def chartφ :
    MvPolynomial (Fin (chartN π W hW + 1)) R →+* Γ(W.toScheme, ⊤) :=
  letI := canonicalAlg π W
  let hft := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp
    (gammaFiniteType π W hW)
  let f₀ : MvPolynomial (Fin hft.choose) R →ₐ[R] Γ(V, W) := hft.choose_spec.choose
  W.topIso.inv.hom.comp
    (MvPolynomial.eval₂Hom (algebraMap R _) (Fin.cons 1 (fun k => f₀ (MvPolynomial.X k))))

theorem chartφ_surj : Function.Surjective (chartφ π W hW) := by
  letI := canonicalAlg π W
  refine (W.topIso.symm.commRingCatIsoToRingEquiv.surjective).comp ?_
  set hft := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp
    (gammaFiniteType π W hW) with hft_def
  set f₀ : MvPolynomial (Fin hft.choose) R →ₐ[R] Γ(V, W) := hft.choose_spec.choose with f₀_def
  have hf₀surj : Function.Surjective f₀ := hft.choose_spec.choose_spec
  intro x
  obtain ⟨p, rfl⟩ := hf₀surj x
  refine ⟨MvPolynomial.rename Fin.succ p, ?_⟩
  show MvPolynomial.eval₂Hom (algebraMap R _)
      (Fin.cons 1 (fun k => f₀ (MvPolynomial.X k))) (MvPolynomial.rename Fin.succ p) = f₀ p
  induction p using MvPolynomial.induction_on with
  | C r => simp [MvPolynomial.algebraMap_eq]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp =>
    simp only [map_mul, MvPolynomial.rename_X, MvPolynomial.eval₂Hom_X', hp, Fin.cons_succ]

theorem chartφ_X0 : chartφ π W hW (MvPolynomial.X 0) = 1 := by
  unfold chartφ
  simp only [RingHom.coe_comp, Function.comp_apply, MvPolynomial.eval₂Hom_X', Fin.cons_zero,
    map_one]

theorem chartφ_irr :
    (HomogeneousIdeal.irrelevant 𝒜W).toIdeal.map (chartφ π W hW) = ⊤ := by
  rw [Ideal.eq_top_iff_one, ← chartφ_X0 π W hW]
  refine Ideal.mem_map_of_mem _ ?_
  show (MvPolynomial.X 0 : MvPolynomial _ R) ∈ HomogeneousIdeal.irrelevant 𝒜W
  rw [HomogeneousIdeal.mem_irrelevant_iff, GradedRing.proj_apply,
    DirectSum.decompose_of_mem_ne _
      ((MvPolynomial.mem_homogeneousSubmodule 1 _).mpr (MvPolynomial.isHomogeneous_X R _))
      one_ne_zero]

def chartJ : W.toScheme ⟶ Proj 𝒜W :=
  Proj.fromOfGlobalSections _ (chartφ π W hW) (chartφ_irr π W hW)

theorem chartJ_over :
    chartJ π W hW ≫ ProjSpace.π R (chartN π W hW)
      = W.ι ≫ π := by
  letI := canonicalAlg π W

  rw [chartJ, ProjSpace.π, ← Category.assoc,
    Proj.fromOfGlobalSections_toSpecZero, Category.assoc, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp]
  have hg : CommRingCat.ofHom (((chartφ π W hW).comp (algebraMap _ _)).comp
        (ProjSpace.grad0Equiv R (chartN π W hW)).toRingHom)
      = (Scheme.ΓSpecIso (.of R)).inv ≫ (W.ι ≫ π).appTop := by
    ext r

    show chartφ π W hW
        ((algebraMap (𝒜W 0) (MvPolynomial (Fin (chartN π W hW + 1)) R))
          ((ProjSpace.grad0Equiv R (chartN π W hW)) r))
      = ((Scheme.ΓSpecIso (.of R)).inv ≫ (W.ι ≫ π).appTop) r
    have hCr : (algebraMap (𝒜W 0) (MvPolynomial (Fin (chartN π W hW + 1)) R))
        ((ProjSpace.grad0Equiv R (chartN π W hW)) r) = MvPolynomial.C r := rfl
    rw [hCr]
    show W.topIso.inv.hom (MvPolynomial.eval₂Hom (algebraMap R Γ(V, W)) _ (MvPolynomial.C r))
      = ((Scheme.ΓSpecIso (.of R)).inv ≫ (W.ι ≫ π).appTop) r
    rw [MvPolynomial.eval₂Hom_C, canonicalAlgebra_algebraMap_compatible π W r]

    change (V.presheaf.map _)
        ((V.presheaf.map _) (π.appTop ((Scheme.ΓSpecIso (.of R)).inv r)))
      = (V.presheaf.map _) (π.appTop ((Scheme.ΓSpecIso (.of R)).inv r))
    rw [← CommRingCat.comp_apply, ← Functor.map_comp]
    exact congrFun (congrArg (fun h => ⇑(V.presheaf.map h)) (Subsingleton.elim _ _)) _
  rw [hg, Spec.map_comp, ← Category.assoc, ← Scheme.toSpecΓ_naturality, Category.assoc,
    toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]

theorem chartJ_preimage_D0 :
    chartJ π W hW ⁻¹ᵁ Proj.basicOpen 𝒜W (MvPolynomial.X 0) = ⊤ := by
  rw [chartJ, Proj.fromOfGlobalSections_preimage_basicOpen _ _ _ one_pos
      ((MvPolynomial.mem_homogeneousSubmodule 1 _).mpr (MvPolynomial.isHomogeneous_X R _)),
    chartφ_X0, Scheme.basicOpen_one]

def chartToBasicOpenZero :
    W.toScheme ⟶ (Proj.basicOpen 𝒜W (MvPolynomial.X 0)).toScheme :=
  (Scheme.topIso W.toScheme).inv ≫
    (chartJ π W hW).resLE _ ⊤ (chartJ_preimage_D0 π W hW).ge

theorem chartToBasicOpenZero_ι :
    chartToBasicOpenZero π W hW ≫ (Proj.basicOpen 𝒜W (MvPolynomial.X 0)).ι
      = chartJ π W hW := by
  rw [chartToBasicOpenZero, Category.assoc, Scheme.Hom.resLE_comp_ι]
  simp

theorem chartToBasicOpenZero_closed : IsClosedImmersion (chartToBasicOpenZero π W hW) := by
  haveI : IsAffine W.toScheme := hW
  have hX0_deg : (MvPolynomial.X 0 : MvPolynomial _ R) ∈ 𝒜W 1 :=
    (MvPolynomial.mem_homogeneousSubmodule 1 _).mpr (MvPolynomial.isHomogeneous_X R _)

  haveI hbOι_iso : IsIso (W.toScheme.basicOpen (chartφ π W hW (X 0))).ι := by
    rw [chartφ_X0 π W hW, Scheme.basicOpen_one]
    exact inferInstanceAs (IsIso (Scheme.topIso W.toScheme).hom)
  have hfac : chartToBasicOpenZero π W hW
      = inv (W.toScheme.basicOpen (chartφ π W hW (X 0))).ι
        ≫ Proj.toBasicOpenOfGlobalSections 𝒜W (chartφ π W hW) rfl one_pos
          hX0_deg := by
    rw [← cancel_mono (Proj.basicOpen 𝒜W (MvPolynomial.X 0)).ι, Category.assoc,
      chartToBasicOpenZero_ι π W hW,
      ← Proj.fromOfGlobalSections_resLE 𝒜W (chartφ π W hW)
        (chartφ_irr π W hW) one_pos hX0_deg,
      Scheme.Hom.resLE_comp_ι, ← Category.assoc, IsIso.inv_hom_id, Category.id_comp,
      chartJ]
  rw [hfac]

  haveI : IsIso W.toScheme.toSpecΓ := IsAffine.affine
  show (@IsClosedImmersion) _
  rw [MorphismProperty.cancel_left_of_respectsIso (P := @IsClosedImmersion)]
  unfold Proj.toBasicOpenOfGlobalSections
  simp only [Category.assoc]
  rw [MorphismProperty.cancel_left_of_respectsIso (P := @IsClosedImmersion),
    MorphismProperty.cancel_left_of_respectsIso (P := @IsClosedImmersion),
    MorphismProperty.cancel_left_of_respectsIso (P := @IsClosedImmersion),
    MorphismProperty.cancel_right_of_respectsIso (P := @IsClosedImmersion)]

  refine IsClosedImmersion.spec_of_surjective _ ?_

  intro z
  obtain ⟨y, hy⟩ : ∃ y, algebraMap Γ(W.toScheme, ⊤) _ y = z := by
    obtain ⟨⟨y, s⟩, hz⟩ := IsLocalization.surj (M := Submonoid.powers
      (chartφ π W hW (X 0))) z
    have hs1 : (s : Γ(W.toScheme, ⊤)) = 1 := by
      obtain ⟨n, hn⟩ := s.2
      simp only [← hn, chartφ_X0, one_pow]
    exact ⟨y, by rw [← hz, hs1, map_one, mul_one]⟩
  obtain ⟨p, rfl⟩ := chartφ_surj π W hW y
  refine ⟨∑ d ∈ Finset.range (p.totalDegree + 1),
    HomogeneousLocalization.mk ⟨d, ⟨MvPolynomial.homogeneousComponent d p,
        (MvPolynomial.mem_homogeneousSubmodule d _).mpr
          (MvPolynomial.homogeneousComponent_mem d p)⟩,
      ⟨(MvPolynomial.X 0)^d, by simpa using SetLike.pow_mem_graded d hX0_deg⟩, d, rfl⟩, ?_⟩
  rw [← hy, map_sum]
  trans ∑ d ∈ Finset.range (p.totalDegree + 1),
    algebraMap Γ(W.toScheme, ⊤) _
      (chartφ π W hW (MvPolynomial.homogeneousComponent d p))
  ·
    refine Finset.sum_congr rfl fun d _ => ?_
    show ((IsLocalization.map _ (chartφ π W hW) _).comp
        (algebraMap (HomogeneousLocalization.Away 𝒜W (X 0)) (Localization.Away (X 0))))
        (HomogeneousLocalization.mk _) = _
    rw [RingHom.comp_apply, HomogeneousLocalization.algebraMap_apply,
      HomogeneousLocalization.val_mk, Localization.mk_eq_mk', IsLocalization.map_mk']
    refine Eq.trans ?_ (IsLocalization.mk'_one
      (M := Submonoid.powers (chartφ π W hW (X 0)))
      (Localization.Away (chartφ π W hW (X 0)))
      (chartφ π W hW (MvPolynomial.homogeneousComponent d p)))
    congr 1
    exact Subtype.ext (by simp [chartφ_X0])
  · rw [← map_sum, ← map_sum, MvPolynomial.sum_homogeneousComponent]

end PerChart

section Headline

open AlgebraicGeometry.Proj

variable {R : Type u} [CommRing R] [IsNoetherianRing R]
variable {V : Scheme.{u}} (π : V ⟶ Spec (.of R)) [IsProper π] [IsIntegral V]

set_option maxHeartbeats 32000000 in

theorem chowDatum_nonempty : Nonempty (ChowDatum π) := by
  classical

  obtain ⟨K⟩ := FinAffCover.exists_of_isProper π

  let ι' : Type u := {i : K.ι // (K.U i).1.Nonempty}
  haveI : Fintype ι' := Subtype.fintype _
  let m := Fintype.card ι'
  let σ : Fin m ≃ ι' := (Fintype.equivFin ι').symm

  have hcov' : ⨆ k : Fin m, K.U (σ k).1 = ⊤ := by
    refine le_antisymm le_top (K.hcov ▸ iSup_le fun i => ?_)
    rcases (K.U i).1.eq_empty_or_nonempty with hemp | hne
    · exact fun x hx => absurd (show x ∈ (K.U i).1 from hx) (hemp ▸ Set.notMem_empty x)
    · exact (le_iSup (fun k : Fin m => K.U (σ k).1) (σ.symm ⟨i, hne⟩)).trans'
        (le_of_eq (by simp))

  let e : Fin m → ℕ := fun k => chartN π (K.U (σ k).1) (K.hU (σ k).1)

  let U : V.Opens := ⨅ k : Fin m, K.U (σ k).1
  have hU_le : ∀ k, U ≤ K.U (σ k).1 := fun k => iInf_le _ k

  have hU_ne : (U : Set V).Nonempty := by
    have hirr := isIrreducible_iff_sInter.mp (IrreducibleSpace.isIrreducible_univ (X := V))
      (Finset.univ.image (fun k : Fin m => (K.U (σ k).1 : Set V)))
      (by simp only [Finset.forall_mem_image, Finset.mem_univ, forall_const]
          exact fun k => (K.U (σ k).1).2)
      (by simp only [Finset.forall_mem_image, Finset.mem_univ, forall_const, Set.univ_inter]
          exact fun k => (σ k).2)
    simp only [Set.univ_inter, Finset.coe_image, Finset.coe_univ, Set.image_univ,
      Set.sInter_range] at hirr

    have hopen : IsOpen (⋂ k : Fin m, (K.U (σ k).1 : Set V)) :=
      isOpen_iInter_of_finite fun k => (K.U (σ k).1).2
    have hle : (⟨_, hopen⟩ : V.Opens) ≤ U :=
      le_iInf fun k => fun x hx => Set.mem_iInter.mp hx k
    exact hirr.mono hle

  have open_dense : Dense (U : Set V) := U.2.dense hU_ne

  let gU : ∀ k : Fin m, U.toScheme ⟶
      Proj (MvPolynomial.homogeneousSubmodule (Fin (e k + 1)) R) :=
    fun k => V.homOfLE (hU_le k) ≫ chartJ π (K.U (σ k).1) (K.hU (σ k).1)
  have hgU : ∀ k, gU k ≫ ProjSpace.π R (e k) = U.ι ≫ π := fun k => by
    show (V.homOfLE (hU_le k) ≫ chartJ π (K.U (σ k).1) (K.hU (σ k).1))
        ≫ ProjSpace.π R (e k) = U.ι ≫ π
    rw [Category.assoc, chartJ_over, ← Category.assoc, Scheme.homOfLE_ι]
  let jU : U.toScheme ⟶ ProjSpace.prodOver R e :=
    ProjSpace.prodLift R (U.ι ≫ π) e gU hgU
  have hjU_over : jU ≫ ProjSpace.prodOverπ R e = U.ι ≫ π :=
    ProjSpace.prodLift_comp_prodOverπ R (U.ι ≫ π) e gU hgU

  haveI : IsSeparated (ProjSpace.prodOverπ R e) :=
    (ProjSpace.isProper_prodOverπ R e).toIsSeparated
  let ψ₀ : U.toScheme ⟶ pullback (jU ≫ ProjSpace.prodOverπ R e)
      (ProjSpace.prodOverπ R e) :=
    pullback.lift (𝟙 _) jU (Category.id_comp _)
  haveI hψ₀ : IsClosedImmersion ψ₀ := inferInstance

  let θ : pullback (jU ≫ ProjSpace.prodOverπ R e) (ProjSpace.prodOverπ R e)
      ⟶ pullback π (ProjSpace.prodOverπ R e) :=
    pullback.map _ _ _ _ U.ι (𝟙 _) (𝟙 _) (by rw [hjU_over, Category.comp_id])
      (by rw [Category.comp_id, Category.id_comp])
  haveI hθ : IsOpenImmersion θ := Scheme.pullback_map_isOpenImmersion _ _ _ _ _ _ _ _ _
  have hθ_fst : θ ≫ pullback.fst _ _ = pullback.fst _ _ ≫ U.ι :=
    pullback.lift_fst _ _ _
  have hθ_snd : θ ≫ pullback.snd _ _ = pullback.snd _ _ :=
    (pullback.lift_snd _ _ _).trans (Category.comp_id _)

  let ψ : U.toScheme ⟶ pullback π (ProjSpace.prodOverπ R e) := ψ₀ ≫ θ
  have hψ_fst : ψ ≫ pullback.fst _ _ = U.ι := by
    rw [show ψ = ψ₀ ≫ θ from rfl, Category.assoc, hθ_fst, ← Category.assoc,
      show ψ₀ ≫ pullback.fst _ _ = 𝟙 _ from pullback.lift_fst _ _ _, Category.id_comp]
  have hψ_snd : ψ ≫ pullback.snd _ _ = jU := by
    rw [show ψ = ψ₀ ≫ θ from rfl, Category.assoc, hθ_snd,
      show ψ₀ ≫ pullback.snd _ _ = jU from pullback.lift_snd _ _ _]

  haveI : IsLocallyNoetherian (Spec (CommRingCat.of R)) := inferInstance
  haveI : IsLocallyNoetherian V := LocallyOfFiniteType.isLocallyNoetherian π
  haveI : CompactSpace V := QuasiCompact.compactSpace_of_compactSpace π
  haveI : IsNoetherian V := ⟨⟩
  haveI : NoetherianSpace V := inferInstance
  haveI : NoetherianSpace U.toScheme :=
    U.ι.isOpenEmbedding.isInducing.noetherianSpace
  haveI : QuasiCompact ψ := inferInstance

  let V' : Scheme := ψ.image
  let α : V' ⟶ pullback π (ProjSpace.prodOverπ R e) := ψ.imageι
  let p : V' ⟶ V := α ≫ pullback.fst _ _
  let ι : V' ⟶ ProjSpace.prodOver R e := α ≫ pullback.snd _ _
  have hover : ι ≫ ProjSpace.prodOverπ R e = p ≫ π := by
    simp only [ι, p, Category.assoc, ← pullback.condition]
  have hψ_toImage_p : ψ.toImage ≫ p = U.ι := by
    rw [show p = ψ.imageι ≫ pullback.fst _ _ from rfl, ← Category.assoc,
      Scheme.Hom.toImage_imageι, hψ_fst]
  have hψ_toImage_ι : ψ.toImage ≫ ι = jU := by
    rw [show ι = ψ.imageι ≫ pullback.snd _ _ from rfl, ← Category.assoc,
      Scheme.Hom.toImage_imageι, hψ_snd]

  haveI hfst_proper : IsProper (pullback.fst π (ProjSpace.prodOverπ R e)) := inferInstance
  haveI hp_proper : IsProper p := inferInstanceAs (IsProper (α ≫ pullback.fst _ _))

  haveI hψ_dom : IsDominant ψ.toImage := inferInstance
  have hp_surj : Function.Surjective p := by
    rw [← Set.range_eq_univ, ← (IsClosedMap.isClosed_range p.isClosedMap).closure_eq,
      ← Set.univ_subset_iff, ← open_dense.closure_eq]
    refine closure_mono ?_
    have hr : Set.range U.ι ⊆ Set.range p := by
      rw [← hψ_toImage_p]
      exact Set.range_comp_subset_range (⇑(Scheme.Hom.toImage ψ).base) (⇑p.base)
    simpa only [Scheme.Opens.range_ι] using hr

  haveI hU_red : IsReduced U.toScheme := inferInstance
  have hUV_irr : IsIrreducible (U : Set V) :=
    isIrreducible_iff_closure.mp (open_dense.closure_eq ▸ IrreducibleSpace.isIrreducible_univ _)
  haveI hU_irr : IrreducibleSpace U.toScheme := isIrreducible_iff_irreducibleSpace.mp hUV_irr
  haveI hV'_ne : Nonempty V' := ⟨(ψ.toImage).base hU_ne.to_subtype.some⟩
  haveI hV'_irr : IrreducibleSpace V' := by
    have hrange : IsIrreducible (Set.range (α : V' → _)) := by
      rw [show (α : V' ⟶ _) = ψ.imageι from rfl,
        show Set.range (ψ.imageι : V' → _) = (ψ.ker.support : Set _) from
          Scheme.IdealSheafData.range_subschemeι _,
        Scheme.Hom.support_ker]
      refine IsIrreducible.closure ?_
      rw [← Set.image_univ]
      exact IsIrreducible.image (IrreducibleSpace.isIrreducible_univ _) (⇑ψ.base)
        (Continuous.continuousOn ψ.continuous)

    refine { toNonempty := hV'_ne, isPreirreducible_univ := ?_ }
    have hind := (ψ.imageι).isClosedEmbedding.isEmbedding.isInducing
    intro u v hu hv hune hvne
    obtain ⟨u', hu', rfl⟩ := hind.isOpen_iff.mp hu
    obtain ⟨v', hv', rfl⟩ := hind.isOpen_iff.mp hv
    obtain ⟨xu, -, hxu⟩ := hune
    obtain ⟨xv, -, hxv⟩ := hvne
    have key := hrange.2 u' v' hu' hv'
      ⟨_, ⟨xu, rfl⟩, hxu⟩ ⟨_, ⟨xv, rfl⟩, hxv⟩
    obtain ⟨_, ⟨x, rfl⟩, hx_u', hx_v'⟩ := key
    exact ⟨x, trivial, hx_u', hx_v'⟩

  haveI : QuasiCompact ψ.toImage := inferInstance
  haveI : IsSchemeTheoreticallyDominant ψ.toImage := by

    refine ⟨Scheme.IdealSheafData.ext_of_iSup_eq_top
      (ι := (pullback π (ProjSpace.prodOverπ R e)).affineOpens)
      (fun W'' => ⟨ψ.imageι ⁻¹ᵁ W''.1, W''.2.preimage ψ.imageι⟩) ?_ (fun W'' => ?_)⟩
    · rw [← top_le_iff]
      intro x _
      obtain ⟨_, ⟨W₀, hW₀_aff, rfl⟩, hxW'', -⟩ :=
        (pullback π (ProjSpace.prodOverπ R e)).isBasis_affineOpens
          |>.exists_subset_of_mem_open (Set.mem_univ (ψ.imageι.base x)) isOpen_univ
      exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨W₀, hW₀_aff⟩, hxW''⟩
    · simp only [Scheme.Hom.ker_apply, Scheme.IdealSheafData.ideal_bot, Pi.bot_apply]
      exact (RingHom.injective_iff_ker_eq_bot _).mp
        (Scheme.Hom.toImage_app_injective ψ W'')
  haveI hV'_red : IsReduced V' := IsSchemeTheoreticallyDominant.isReduced ψ.toImage
  haveI hV'_int : IsIntegral V' := isIntegral_of_irreducibleSpace_of_isReduced V'

  haveI : IsLocallyNoetherian V' := LocallyOfFiniteType.isLocallyNoetherian p
  haveI : NoetherianSpace V' := by
    haveI : CompactSpace V' := QuasiCompact.compactSpace_of_compactSpace p
    haveI : IsNoetherian V' := ⟨⟩
    infer_instance

  haveI hι_proper : IsProper ι := by
    have : IsProper (ι ≫ ProjSpace.prodOverπ R e) := hover ▸ inferInstance
    exact IsProper.of_comp ι (ProjSpace.prodOverπ R e)

  have hψ_ιpr : ∀ k, ψ.toImage ≫ ι ≫ ProjSpace.prodProjection R e k
      = V.homOfLE (hU_le k) ≫ chartJ π (K.U (σ k).1) (K.hU (σ k).1) := by
    intro k
    rw [← Category.assoc, hψ_toImage_ι, ProjSpace.prodLift_comp_prodProjection]

  have hjₖ_mono : ∀ k : Fin m, Mono (chartJ π (K.U (σ k).1) (K.hU (σ k).1)) := by
    intro k
    rw [← chartToBasicOpenZero_ι]
    haveI := chartToBasicOpenZero_closed π (K.U (σ k).1) (K.hU (σ k).1)
    infer_instance

  have h5b : ∀ k : Fin m,
      pullback.fst p (K.U (σ k).1).ι ≫ ι ≫ ProjSpace.prodProjection R e k
        = pullback.snd p (K.U (σ k).1).ι
            ≫ chartJ π (K.U (σ k).1) (K.hU (σ k).1) := by
    intro k

    let βₖ : U.toScheme ⟶ pullback p (K.U (σ k).1).ι :=
      pullback.lift ψ.toImage (V.homOfLE (hU_le k))
        (by rw [hψ_toImage_p, Scheme.homOfLE_ι])

    haveI : IsOpenImmersion (pullback.fst p (K.U (σ k).1).ι) := inferInstance
    haveI : IsReduced (pullback p (K.U (σ k).1).ι) :=
      isReduced_of_isOpenImmersion (pullback.fst p (K.U (σ k).1).ι)
    have hβₖ_fst : βₖ ≫ pullback.fst _ _ = ψ.toImage := pullback.lift_fst _ _ _
    haveI : IsDominant βₖ := by
      refine ⟨?_⟩
      rw [DenseRange, dense_iff_closure_eq,
        (pullback.fst p (K.U (σ k).1).ι).isOpenEmbedding.isEmbedding.isInducing
          |>.closure_eq_preimage_closure_image,
        ← Set.range_comp,
        show ⇑(pullback.fst p (K.U (σ k).1).ι).base ∘ ⇑βₖ.base
          = ⇑(βₖ ≫ pullback.fst p (K.U (σ k).1).ι).base from rfl,
        hβₖ_fst, hψ_dom.denseRange.closure_eq, Set.preimage_univ]

    refine ext_of_isDominant_of_isSeparated (ProjSpace.π R (e k))
      ?_ βₖ ?_
    ·

      have lhs : (pullback.fst p (K.U (σ k).1).ι ≫ ι ≫ ProjSpace.prodProjection R e k)
          ≫ ProjSpace.π R (e k) = pullback.fst p (K.U (σ k).1).ι ≫ p ≫ π := by
        rw [Category.assoc, Category.assoc, ProjSpace.prodProjection_comp_π]
        exact (pullback.fst p (K.U (σ k).1).ι) ≫= hover
      have rhs : (pullback.snd p (K.U (σ k).1).ι
            ≫ chartJ π (K.U (σ k).1) (K.hU (σ k).1))
          ≫ ProjSpace.π R (e k) = pullback.snd p (K.U (σ k).1).ι ≫ (K.U (σ k).1).ι ≫ π :=
        (Category.assoc _ _ _).trans
          ((pullback.snd p (K.U (σ k).1).ι) ≫= chartJ_over π _ _)
      rw [lhs, rhs]
      exact pullback.condition_assoc π
    ·

      rw [← Category.assoc, hβₖ_fst, hψ_ιpr k, ← Category.assoc,
        show βₖ ≫ pullback.snd _ _ = V.homOfLE (hU_le k) from pullback.lift_snd _ _ _]

  let Wₖ : ∀ k, (ProjSpace.prodOver R e).Opens := fun k =>
    ProjSpace.prodProjection R e k ⁻¹ᵁ
      Proj.basicOpen _ (MvPolynomial.X (0 : Fin (e k + 1)))
  have h5c : ∀ k : Fin m, ι ⁻¹ᵁ Wₖ k = p ⁻¹ᵁ K.U (σ k).1 := by
    intro k
    refine le_antisymm ?_ ?_
    ·

      have hrange1 : Set.range ⇑(ι ≫ ProjSpace.prodProjection R e k).base
          ⊆ closure (Set.range ⇑(V.homOfLE (hU_le k)
            ≫ chartJ π (K.U (σ k).1) (K.hU (σ k).1)).base) := by
        have hc : ⇑(ι ≫ ProjSpace.prodProjection R e k).base '' Set.range ⇑ψ.toImage.base
            = Set.range ⇑(V.homOfLE (hU_le k)
              ≫ chartJ π (K.U (σ k).1) (K.hU (σ k).1)).base := by
          rw [← Set.range_comp, ← hψ_ιpr k]; rfl
        calc Set.range ⇑(ι ≫ ProjSpace.prodProjection R e k).base
            = ⇑(ι ≫ ProjSpace.prodProjection R e k).base '' Set.univ := (Set.image_univ).symm
          _ = ⇑(ι ≫ ProjSpace.prodProjection R e k).base
              '' closure (Set.range ⇑ψ.toImage.base) := by rw [hψ_dom.denseRange.closure_eq]
          _ ⊆ closure (⇑(ι ≫ ProjSpace.prodProjection R e k).base
              '' Set.range ⇑ψ.toImage.base) :=
            image_closure_subset_closure_image (ι ≫ ProjSpace.prodProjection R e k).continuous
          _ = _ := by rw [hc]

      haveI := chartToBasicOpenZero_closed π (K.U (σ k).1) (K.hU (σ k).1)
      let D₀ₖ : (Proj (MvPolynomial.homogeneousSubmodule (Fin (e k + 1)) R)).Opens :=
        Proj.basicOpen _ (MvPolynomial.X (0 : Fin (e k + 1)))
      let γₖ : (ι ⁻¹ᵁ Wₖ k).toScheme ⟶ D₀ₖ.toScheme :=
        (ι ≫ ProjSpace.prodProjection R e k).resLE D₀ₖ _
          (le_of_eq (Scheme.Hom.comp_preimage _ _ _).symm)
      have hγₖ_ι : γₖ ≫ D₀ₖ.ι = (ι ⁻¹ᵁ Wₖ k).ι ≫ ι ≫ ProjSpace.prodProjection R e k :=
        Scheme.Hom.resLE_comp_ι _ _
      have hrange_γₖ : Set.range ⇑γₖ.base
          ⊆ Set.range ⇑(chartToBasicOpenZero π (K.U (σ k).1) (K.hU (σ k).1)).base := by
        have hemb := D₀ₖ.ι.isOpenEmbedding

        have hcl : Set.range ⇑(chartToBasicOpenZero π (K.U (σ k).1) (K.hU (σ k).1)).base
            = (⇑D₀ₖ.ι.base)⁻¹' closure
              (Set.range ⇑(chartJ π (K.U (σ k).1) (K.hU (σ k).1)).base) := by
          have hjₖ_eq : Set.range ⇑(chartJ π (K.U (σ k).1) (K.hU (σ k).1)).base
              = ⇑D₀ₖ.ι.base
                '' Set.range ⇑(chartToBasicOpenZero π (K.U (σ k).1) (K.hU (σ k).1)).base := by
            rw [← Set.range_comp, ← TopCat.coe_comp, ← Scheme.Hom.comp_base,
              chartToBasicOpenZero_ι π (K.U (σ k).1) (K.hU (σ k).1)]
          rw [hjₖ_eq, ← hemb.isInducing.closure_eq_preimage_closure_image,
            (chartToBasicOpenZero π (K.U (σ k).1)
              (K.hU (σ k).1)).isClosedEmbedding.isClosed_range.closure_eq]
        rw [hcl]
        rintro z ⟨w, rfl⟩
        show D₀ₖ.ι.base (γₖ.base w) ∈ closure _
        have hw : D₀ₖ.ι.base (γₖ.base w)
            = (ι ≫ ProjSpace.prodProjection R e k).base ((ι ⁻¹ᵁ Wₖ k).ι.base w) := by
          change (γₖ ≫ D₀ₖ.ι).base w = _
          rw [hγₖ_ι]; rfl
        rw [hw]
        exact closure_mono (Set.range_comp_subset_range _ _) (hrange1 ⟨_, rfl⟩)

      haveI : IsReduced (ι ⁻¹ᵁ Wₖ k).toScheme :=
        isReduced_of_isOpenImmersion (ι ⁻¹ᵁ Wₖ k).ι
      have hψ_range : Set.range ⇑ψ.toImage.base ⊆ Set.range ⇑(ι ⁻¹ᵁ Wₖ k).ι.base := by
        rw [Scheme.Opens.range_ι]
        rintro _ ⟨u, rfl⟩
        show (ψ.toImage ≫ ι ≫ ProjSpace.prodProjection R e k).base u ∈ D₀ₖ
        rw [hψ_ιpr k]
        show (V.homOfLE (hU_le k)).base u
          ∈ chartJ π (K.U (σ k).1) (K.hU (σ k).1) ⁻¹ᵁ D₀ₖ
        rw [chartJ_preimage_D0]; trivial
      let δ : U.toScheme ⟶ (ι ⁻¹ᵁ Wₖ k).toScheme :=
        IsOpenImmersion.lift (ι ⁻¹ᵁ Wₖ k).ι ψ.toImage hψ_range
      have hδ_ι : δ ≫ (ι ⁻¹ᵁ Wₖ k).ι = ψ.toImage := IsOpenImmersion.lift_fac _ _ _
      haveI : IsDominant δ := by
        refine ⟨?_⟩
        rw [DenseRange, dense_iff_closure_eq,
          (ι ⁻¹ᵁ Wₖ k).ι.isOpenEmbedding.isInducing.closure_eq_preimage_closure_image,
          ← Set.range_comp,
          show ⇑(ι ⁻¹ᵁ Wₖ k).ι.base ∘ ⇑δ.base = ⇑(δ ≫ (ι ⁻¹ᵁ Wₖ k).ι).base from rfl,
          hδ_ι, hψ_dom.denseRange.closure_eq, Set.preimage_univ]

      have hker : (chartToBasicOpenZero π (K.U (σ k).1) (K.hU (σ k).1)).ker ≤ γₖ.ker := by
        haveI : NoetherianSpace (ι ⁻¹ᵁ Wₖ k).toScheme :=
          (ι ⁻¹ᵁ Wₖ k).ι.isOpenEmbedding.isInducing.noetherianSpace
        haveI : QuasiCompact γₖ := inferInstance

        have h1 : (chartToBasicOpenZero π (K.U (σ k).1) (K.hU (σ k).1)).ker
            ≤ γₖ.ker.radical := by
          rw [← Scheme.IdealSheafData.vanishingIdeal_support,
            ← Scheme.IdealSheafData.le_support_iff_le_vanishingIdeal]
          refine SetLike.coe_subset_coe.mp ?_
          rw [Scheme.Hom.support_ker, Scheme.Hom.support_ker]
          exact closure_mono hrange_γₖ
        refine h1.trans ?_

        intro W'
        rw [Scheme.IdealSheafData.radical_ideal, Scheme.Hom.ker_apply]
        intro s hs
        obtain ⟨n, hn⟩ := hs
        rw [RingHom.mem_ker] at hn ⊢
        exact IsReduced.eq_zero _ ⟨n, by rw [← map_pow]; exact hn⟩
      let φₖ : (ι ⁻¹ᵁ Wₖ k).toScheme ⟶ (K.U (σ k).1).toScheme :=
        IsClosedImmersion.lift (chartToBasicOpenZero π (K.U (σ k).1) (K.hU (σ k).1)) γₖ hker
      have hφₖ_fac : φₖ ≫ chartToBasicOpenZero π (K.U (σ k).1) (K.hU (σ k).1) = γₖ :=
        IsClosedImmersion.lift_fac _ _ _

      have hstep4 : φₖ ≫ (K.U (σ k).1).ι = (ι ⁻¹ᵁ Wₖ k).ι ≫ p := by
        refine ext_of_isDominant_of_isSeparated π ?_ δ ?_
        ·
          simp only [Category.assoc]
          rw [← chartJ_over π (K.U (σ k).1) (K.hU (σ k).1),
            ← chartToBasicOpenZero_ι π (K.U (σ k).1) (K.hU (σ k).1)]
          simp only [← Category.assoc]
          rw [hφₖ_fac, hγₖ_ι]
          simp only [Category.assoc]
          rw [ProjSpace.prodProjection_comp_π, hover]
        ·

          have hδφ : δ ≫ φₖ = V.homOfLE (hU_le k) := by
            haveI : Mono (chartToBasicOpenZero π (K.U (σ k).1) (K.hU (σ k).1)) := inferInstance
            rw [← cancel_mono (chartToBasicOpenZero π (K.U (σ k).1) (K.hU (σ k).1)),
              Category.assoc, hφₖ_fac, ← cancel_mono D₀ₖ.ι, Category.assoc, hγₖ_ι,
              ← Category.assoc, hδ_ι, hψ_ιpr k, Category.assoc,
              chartToBasicOpenZero_ι π (K.U (σ k).1) (K.hU (σ k).1)]
          simp only [← Category.assoc]
          rw [hδφ, Scheme.homOfLE_ι, hδ_ι, hψ_toImage_p]

      intro x hx
      show p.base x ∈ K.U (σ k).1
      have hx' : ((ι ⁻¹ᵁ Wₖ k).ι ≫ p).base ⟨x, hx⟩ = p.base x := rfl
      rw [← hx', ← hstep4]
      show (φₖ ≫ (K.U (σ k).1).ι).base ⟨x, hx⟩ ∈ (K.U (σ k).1 : Set V)
      rw [← Scheme.Opens.range_ι]
      exact ⟨φₖ.base ⟨x, hx⟩, rfl⟩
    ·

      intro x hx

      have hx' : x ∈ Set.range ⇑(pullback.fst p (K.U (σ k).1).ι).base := by
        rw [Scheme.Pullback.range_fst, Scheme.Opens.range_ι]
        exact hx
      obtain ⟨y, rfl⟩ := hx'
      show (pullback.fst p (K.U (σ k).1).ι ≫ ι ≫ ProjSpace.prodProjection R e k).base y
        ∈ Proj.basicOpen _ (MvPolynomial.X (0 : Fin (e k + 1)))
      rw [h5b k]
      show (pullback.snd p (K.U (σ k).1).ι).base y
        ∈ chartJ π (K.U (σ k).1) (K.hU (σ k).1) ⁻¹ᵁ
          Proj.basicOpen _ (MvPolynomial.X (0 : Fin (e k + 1)))
      rw [chartJ_preimage_D0]; trivial

  haveI hι_closed : IsClosedImmersion ι := by
    rw [IsClosedImmersion.iff_isProper_and_mono]
    refine ⟨hι_proper, ⟨fun {T} a b hab => ?_⟩⟩

    suffices hp_eq : a ≫ p = b ≫ p by
      have hα_eq : a ≫ α = b ≫ α := by
        refine pullback.hom_ext ?_ ?_
        · simpa only [Category.assoc] using hp_eq
        · simpa only [Category.assoc] using hab
      exact (cancel_mono α).mp hα_eq

    have hTₖ_eq : ∀ k, a ⁻¹ᵁ (p ⁻¹ᵁ K.U (σ k).1) = b ⁻¹ᵁ (p ⁻¹ᵁ K.U (σ k).1) := by
      intro k
      calc a ⁻¹ᵁ (p ⁻¹ᵁ K.U (σ k).1)
          = a ⁻¹ᵁ (ι ⁻¹ᵁ Wₖ k) := by rw [h5c k]
        _ = (a ≫ ι) ⁻¹ᵁ Wₖ k := (Scheme.Hom.comp_preimage _ _ _).symm
        _ = (b ≫ ι) ⁻¹ᵁ Wₖ k := by rw [hab]
        _ = b ⁻¹ᵁ (ι ⁻¹ᵁ Wₖ k) := Scheme.Hom.comp_preimage _ _ _
        _ = b ⁻¹ᵁ (p ⁻¹ᵁ K.U (σ k).1) := by rw [h5c k]

    have hpUcov : ⨆ k : Fin m, p ⁻¹ᵁ K.U (σ k).1 = ⊤ := by
      rw [← Scheme.Hom.preimage_iSup, hcov']; rfl
    have hTₖ_cov : ⨆ k : Fin m, a ⁻¹ᵁ (p ⁻¹ᵁ K.U (σ k).1) = ⊤ := by
      rw [← Scheme.Hom.preimage_iSup, hpUcov]; rfl

    have hlocal : ∀ k : Fin m,
        (a ⁻¹ᵁ (p ⁻¹ᵁ K.U (σ k).1)).ι ≫ a ≫ p
          = (a ⁻¹ᵁ (p ⁻¹ᵁ K.U (σ k).1)).ι ≫ b ≫ p := by
      intro k
      let Tₖ := a ⁻¹ᵁ (p ⁻¹ᵁ K.U (σ k).1)

      have hTₖa : Tₖ ≤ (a ≫ p) ⁻¹ᵁ K.U (σ k).1 := le_of_eq (Scheme.Hom.comp_preimage _ _ _).symm
      have hTₖb : Tₖ ≤ (b ≫ p) ⁻¹ᵁ K.U (σ k).1 :=
        (hTₖ_eq k).le.trans (le_of_eq (Scheme.Hom.comp_preimage _ _ _).symm)
      let a' : Tₖ.toScheme ⟶ (K.U (σ k).1).toScheme := (a ≫ p).resLE _ Tₖ hTₖa
      let b' : Tₖ.toScheme ⟶ (K.U (σ k).1).toScheme := (b ≫ p).resLE _ Tₖ hTₖb
      have ha'_ι : a' ≫ (K.U (σ k).1).ι = Tₖ.ι ≫ a ≫ p := Scheme.Hom.resLE_comp_ι _ _
      have hb'_ι : b' ≫ (K.U (σ k).1).ι = Tₖ.ι ≫ b ≫ p := Scheme.Hom.resLE_comp_ι _ _

      have ha'_j : a' ≫ chartJ π (K.U (σ k).1) (K.hU (σ k).1)
          = Tₖ.ι ≫ a ≫ ι ≫ ProjSpace.prodProjection R e k := by
        have key := (pullback.lift (Tₖ.ι ≫ a) a'
          (by rw [Category.assoc, ha'_ι])) ≫= h5b k
        rw [pullback.lift_snd_assoc, pullback.lift_fst_assoc, Category.assoc,
          Category.assoc] at key
        exact key.symm
      have hb'_j : b' ≫ chartJ π (K.U (σ k).1) (K.hU (σ k).1)
          = Tₖ.ι ≫ b ≫ ι ≫ ProjSpace.prodProjection R e k := by
        have key := (pullback.lift (Tₖ.ι ≫ b) b'
          (by rw [Category.assoc, hb'_ι])) ≫= h5b k
        rw [pullback.lift_snd_assoc, pullback.lift_fst_assoc, Category.assoc,
          Category.assoc] at key
        exact key.symm

      have ha'b' : a' = b' := by
        haveI := hjₖ_mono k
        rw [← cancel_mono (chartJ π (K.U (σ k).1) (K.hU (σ k).1)),
          ha'_j, hb'_j]
        exact Tₖ.ι ≫= (hab =≫ ProjSpace.prodProjection R e k)
      rw [← ha'_ι, ← hb'_ι, ha'b']

    refine (T.openCoverOfIsOpenCover (fun k => a ⁻¹ᵁ (p ⁻¹ᵁ K.U (σ k).1)) hTₖ_cov).hom_ext
      _ _ (fun k => ?_)
    exact hlocal k

  haveI hp_isoU : IsIso (pullback.snd p U.ι) := by
    haveI : IsSeparated p := hp_proper.toIsSeparated

    let β₀ : U.toScheme ⟶ pullback (ψ.toImage ≫ p) p :=
      pullback.lift (𝟙 _) ψ.toImage (Category.id_comp _)
    haveI : IsClosedImmersion β₀ := inferInstance
    let β : U.toScheme ⟶ pullback p U.ι :=
      β₀ ≫ (pullback.congrHom hψ_toImage_p rfl).hom ≫ (pullbackSymmetry _ _).hom
    haveI hβ_closed : IsClosedImmersion β :=
      MorphismProperty.comp_mem _ _ _ inferInstance inferInstance
    have hβ_fst : β ≫ pullback.fst p U.ι = ψ.toImage := by
      simp only [β, β₀, Category.assoc, pullbackSymmetry_hom_comp_fst,
        pullback.congrHom_hom, pullback.lift_snd, Category.comp_id]
    have hβ_snd : β ≫ pullback.snd p U.ι = 𝟙 _ := by
      simp only [β, β₀, Category.assoc, pullbackSymmetry_hom_comp_snd,
        pullback.congrHom_hom, pullback.lift_fst, Category.comp_id]

    haveI : IsOpenImmersion (pullback.fst p U.ι) := inferInstance

    have hβ_surj : Function.Surjective β := by
      rw [← Set.range_eq_univ, ← β.isClosedEmbedding.isClosed_range.closure_eq,
        ← Set.univ_subset_iff]
      intro x _

      have hfst_emb := (pullback.fst p U.ι).isOpenEmbedding
      have hdense' : closure (⇑(pullback.fst p U.ι).base '' Set.range ⇑β.base)
          = Set.univ := by
        rw [← Set.range_comp,
          show ⇑(pullback.fst p U.ι).base ∘ ⇑β.base = ⇑(β ≫ pullback.fst p U.ι).base from rfl,
          hβ_fst]
        exact hψ_dom.denseRange.closure_eq
      rw [hfst_emb.isEmbedding.isInducing.closure_eq_preimage_closure_image, hdense']
      exact Set.mem_preimage.mpr trivial
    haveI : Surjective β := ⟨hβ_surj⟩

    haveI : IsReduced (pullback p U.ι) := isReduced_of_isOpenImmersion (pullback.fst p U.ι)
    haveI : IsIso β := isIso_of_isClosedImmersion_of_surjective β
    rw [show pullback.snd p U.ι = inv β from (IsIso.inv_eq_of_hom_inv_id hβ_snd).symm]
    infer_instance

  exact ⟨{
    m := m, e := e, V' := V', p := p, ι := ι,
    hp_proper := hp_proper, hι_closed := hι_closed, hover := hover,
    U := U, open_dense := open_dense, hp_isoU := hp_isoU }⟩

end Headline

end ChowLemma
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_ChowDatum_nonempty.AlgebraicGeometry.ChowLemma"

end AlgebraicGeometry
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_ChowDatum_nonempty.AlgebraicGeometry.ChowLemma FermatProofs.S_AlgebraicGeometry_ChowDatum_nonempty.AlgebraicGeometry"

theorem solution {R : Type u} [CommRing R] [IsNoetherianRing R] {V : AlgebraicGeometry.Scheme.{u}}
    (π : V ⟶ AlgebraicGeometry.Spec (.of R)) [AlgebraicGeometry.IsProper π] [AlgebraicGeometry.IsIntegral V] :
    Nonempty (AlgebraicGeometry.ChowDatum π) :=
  AlgebraicGeometry.ChowLemma.chowDatum_nonempty π

end
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_ChowDatum_nonempty.AlgebraicGeometry.ChowLemma FermatProofs.S_AlgebraicGeometry_ChowDatum_nonempty.AlgebraicGeometry"
end S_AlgebraicGeometry_ChowDatum_nonempty
end FermatProofs
end
section

open CategoryTheory AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

universe u
theorem AlgebraicGeometry.ChowDatum.nonempty {R : Type u} [CommRing R] [IsNoetherianRing R] {V : Scheme.{u}}
    (π : V ⟶ Spec (.of R)) [IsProper π] [IsIntegral V] : Nonempty (ChowDatum π) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_ChowDatum_nonempty.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_ChowDatumProj_nonempty_of

set_option autoImplicit false
set_option maxHeartbeats 6400000
set_option synthInstance.maxHeartbeats 1600000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits TopologicalSpace MvPolynomial
open HomogeneousLocalization TensorProduct

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "Spec.map_comp IsOpenImmersion.lift Surjective Proj.pullbackAwayιIso_hom_SpecMap_awayMap_right Proj.opensRange_awayι IsClosedImmersion.of_comp Scheme.Hom Scheme.Pullback.range_map Proj.pullbackAwayιIso_hom_SpecMap_awayMap_left IsZariskiLocalAtTarget Spec Spec.map Scheme.ΓSpecIso_inv_naturality Scheme Proj.awayι Scheme.Pullback.openCoverOfLeftRight pullbackSpecIso Proj.fromOfGlobalSections_toSpecZero IsOpenImmersion Proj Scheme.Cover.pullbackHom IsClosedImmersion.spec_of_surjective Proj.pullbackAwayιIso IsClosedImmersion IsSeparated Proj.awayι_preimage_basicOpen ext_to_Spec IsOpenImmersion.isoOfRangeEq toSpecΓ_SpecMap_ΓSpecIso_inv Proj.basicOpen Proj.pullbackAwayιIso_inv_fst IsZariskiLocalAtTarget.of_openCover pullbackSpecIso_hom_fst Scheme.Pullback.openCoverOfLeftRight_f Scheme.Hom.opensRange_pullbackFst Scheme.Cover.ι_glueMorphisms Proj.SpecMap_awayMap_awayι Scheme.Hom.comp_preimage Proj.fromOfGlobalSections pullbackSpecIso_hom_snd IsOpenImmersion.lift_fac Scheme.Hom.comp_apply Scheme.Cover IsOpenImmersion.isoOfRangeEq_hom_fac Scheme.ΓSpecIso pullbackSpecIso_hom_fst_assoc ProjSpace.grad0Equiv ProjSpace.π ProjSpace.isProper_π ProjSpace.X_mem_one ProjSpace.awayι_comp_π ProjSpace.ratio ProjSpace.ratio_self ProjSpace.val_algebraMap ProjSpace.affineOpenCover ProjSpace.affineOpenCover_f ProjSpace.adjoin_range_ratio ProjSpace.prodOver ProjSpace.prodOverπ ChowDatum ChowDatumProj"
p2m_open "AlgebraicGeometry"

attribute [local instance] MvPolynomial.gradedAlgebra

namespace ProjSpace
p2m_export "AlgebraicGeometry.ProjSpace" "grad0Equiv π isProper_π X_mem_one awayι_comp_π ratio ratio_self val_algebraMap affineOpenCover affineOpenCover_f adjoin_range_ratio prodOver prodOverπ map"
namespace Segre
p2m_open "AlgebraicGeometry.ProjSpace"

section ChartHom

variable (R : Type u) [CommRing R] (n p : ℕ)

abbrev bigN : ℕ := (n + 1) * (p + 1) - 1

theorem bigN_succ :
    (n + 1) * (p + 1) = bigN n p + 1 := by
  have h : 0 < (n + 1) * (p + 1) := Nat.mul_pos (Nat.succ_pos n) (Nat.succ_pos p)
  unfold bigN; omega

def idx : Fin (n + 1) × Fin (p + 1) ≃ Fin (bigN n p + 1) :=
  finProdFinEquiv.trans (finCongr (bigN_succ n p))

variable (i : Fin (n + 1)) (j : Fin (p + 1))

local notation "N" => bigN n p
local notation "𝒜ˣ" => MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R
local notation "𝒜ʸ" => MvPolynomial.homogeneousSubmodule (Fin (p + 1)) R
local notation "𝒜ᶻ" => MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R

abbrev Tij : Type u :=
  (Away 𝒜ˣ (MvPolynomial.X i)) ⊗[R] (Away 𝒜ʸ (MvPolynomial.X j))

local notation "Aˣ" => Away 𝒜ˣ (MvPolynomial.X i)
local notation "Aʸ" => Away 𝒜ʸ (MvPolynomial.X j)

def preSegre : MvPolynomial (Fin (N + 1)) R →ₐ[R] (Aˣ ⊗[R] Aʸ) :=
  MvPolynomial.aeval
    (fun α => ((ProjSpace.ratio R n i ((idx n p).symm α).1)
      ⊗ₜ[R] (ProjSpace.ratio R p j ((idx n p).symm α).2) : Aˣ ⊗[R] Aʸ))

theorem preSegre_apply (k : Fin (n + 1)) (l : Fin (p + 1)) :
    preSegre R n p i j (MvPolynomial.X (idx n p (k, l)))
      = ((ProjSpace.ratio R n i k) ⊗ₜ[R] (ProjSpace.ratio R p j l) :
          Aˣ ⊗[R] Aʸ) := by
  unfold preSegre
  rw [MvPolynomial.aeval_X, Equiv.symm_apply_apply]

theorem preSegre_unit :
    (preSegre R n p i j).toRingHom
        (MvPolynomial.X (idx n p (i, j))) = 1 := by
  show preSegre R n p i j (MvPolynomial.X (idx n p (i, j))) = 1
  rw [preSegre_apply, ProjSpace.ratio_self, ProjSpace.ratio_self,
    Algebra.TensorProduct.one_def]

theorem preSegre_mulone :
    (preSegre R n p i j).toRingHom
        (X (idx n p (i, j))) * 1 = 1 := by
  rw [preSegre_unit, mul_one]

def segreLift :
    Localization.Away (X (idx n p (i, j)) :
      MvPolynomial (Fin (N + 1)) R) →+* Tij R n p i j :=
  Localization.awayLift (preSegre R n p i j).toRingHom
    (MvPolynomial.X (idx n p (i, j)))
    ⟨⟨(preSegre R n p i j).toRingHom (X (idx n p (i, j))),
      1, preSegre_mulone R n p i j,
      (one_mul _).trans (preSegre_unit R n p i j)⟩, rfl⟩

def segreChart :
    Away 𝒜ᶻ (MvPolynomial.X (idx n p (i, j)))
      →+* Tij R n p i j :=
  (segreLift R n p i j).comp
    (algebraMap (Away 𝒜ᶻ (MvPolynomial.X (idx n p (i, j))))
      (Localization.Away (MvPolynomial.X (idx n p (i, j)))))

theorem segreChart_ratio (k : Fin (n + 1)) (l : Fin (p + 1)) :
    segreChart R n p i j
        (ProjSpace.ratio R N (idx n p (i, j))
          (idx n p (k, l)))
      = ((ProjSpace.ratio R n i k) ⊗ₜ[R] (ProjSpace.ratio R p j l) :
          Tij R n p i j) := by
  unfold segreChart segreLift Localization.awayLift
  rw [RingHom.comp_apply, HomogeneousLocalization.algebraMap_apply,
    ProjSpace.ratio, Away.val_mk, Localization.mk_eq_mk', IsLocalization.Away.lift,
    IsLocalization.lift_mk'_spec, map_pow, pow_one, preSegre_unit, one_mul]
  exact preSegre_apply R n p i j k l

theorem segreChart_algebraMap (r : R) :
    segreChart R n p i j
        (algebraMap R (Away 𝒜ᶻ (X (idx n p (i, j)))) r)
      = ((1 : Aˣ) ⊗ₜ[R] algebraMap R Aʸ r : Aˣ ⊗[R] Aʸ) := by
  unfold segreChart segreLift
  rw [RingHom.comp_apply, HomogeneousLocalization.algebraMap_apply,
    ProjSpace.val_algebraMap]
  erw [IsLocalization.lift_eq]
  have := (preSegre R n p i j).commutes r
  rw [Algebra.TensorProduct.algebraMap_apply'] at this
  exact this

theorem segreChart_surjective :
    Function.Surjective (segreChart R n p i j) := by
  intro z
  suffices h : z ∈ (segreChart R n p i j).range from h
  have hswap : ∀ r, ((1:Aˣ) ⊗ₜ[R] algebraMap R Aʸ r : Aˣ ⊗[R] Aʸ)
      = (algebraMap R Aˣ r) ⊗ₜ[R] (1:Aʸ) := fun r => by
    rw [Algebra.algebraMap_eq_smul_one (A := Aʸ), Algebra.algebraMap_eq_smul_one (A := Aˣ)]
    exact (TensorProduct.smul_tmul r (1:Aˣ) (1:Aʸ)).symm
  have hR : ∀ r, ((algebraMap R Aˣ r) ⊗ₜ[R] (1 : Aʸ) : Aˣ ⊗[R] Aʸ)
      ∈ (segreChart R n p i j).range :=
    fun r => ⟨algebraMap R _ r,
      (segreChart_algebraMap R n p i j r).trans (hswap r)⟩
  have hx : ∀ k, (ProjSpace.ratio R n i k ⊗ₜ[R] (1 : Aʸ) : Aˣ ⊗[R] Aʸ)
      ∈ (segreChart R n p i j).range := fun k => by
    rw [show (1 : Aʸ) = ProjSpace.ratio R p j j from (ProjSpace.ratio_self R p j).symm]
    exact ⟨_, segreChart_ratio R n p i j k j⟩
  have hy : ∀ l, ((1 : Aˣ) ⊗ₜ[R] ProjSpace.ratio R p j l : Aˣ ⊗[R] Aʸ)
      ∈ (segreChart R n p i j).range := fun l => by
    rw [show (1 : Aˣ) = ProjSpace.ratio R n i i from (ProjSpace.ratio_self R n i).symm]
    exact ⟨_, segreChart_ratio R n p i j i l⟩
  induction z using TensorProduct.induction_on with
  | zero => exact Subring.zero_mem _
  | add a b ha hb => exact Subring.add_mem _ ha hb
  | tmul a b =>
    rw [show (a ⊗ₜ[R] b : Aˣ ⊗[R] Aʸ) = (a ⊗ₜ[R] (1:Aʸ)) * ((1:Aˣ) ⊗ₜ[R] b) by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]]
    refine Subring.mul_mem _ ?_ ?_
    · have ha : a ∈ Algebra.adjoin R (Set.range (ProjSpace.ratio R n i)) := by
        rw [ProjSpace.adjoin_range_ratio]; exact Algebra.mem_top
      refine Algebra.adjoin_induction
        (fun c ⟨k, hk⟩ => hk ▸ hx k)
        (fun r => ?_)
        (fun a b _ _ ha hb => by rw [TensorProduct.add_tmul]; exact Subring.add_mem _ ha hb)
        (fun a b _ _ ha hb => by
          rw [show ((a * b) ⊗ₜ[R] (1:Aʸ) : Aˣ ⊗[R] Aʸ) = (a ⊗ₜ 1) * (b ⊗ₜ 1) by
            rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]]
          exact Subring.mul_mem _ ha hb)
        ha
      exact hR r
    · have hb : b ∈ Algebra.adjoin R (Set.range (ProjSpace.ratio R p j)) := by
        rw [ProjSpace.adjoin_range_ratio]; exact Algebra.mem_top
      refine Algebra.adjoin_induction
        (fun c ⟨l, hl⟩ => hl ▸ hy l)
        (fun r => ?_)
        (fun a b _ _ ha hb => by rw [TensorProduct.tmul_add]; exact Subring.add_mem _ ha hb)
        (fun a b _ _ ha hb => by
          rw [show ((1:Aˣ) ⊗ₜ[R] (a * b) : Aˣ ⊗[R] Aʸ) = (1 ⊗ₜ a) * (1 ⊗ₜ b) by
            rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]]
          exact Subring.mul_mem _ ha hb)
        hb
      rw [hswap r]; exact hR r

end ChartHom

section ProductCover

variable (R : Type u) [CommRing R] (n p : ℕ)

local notation "N" => bigN n p
local notation "𝒜ˣ" => MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R
local notation "𝒜ʸ" => MvPolynomial.homogeneousSubmodule (Fin (p + 1)) R
local notation "𝒜ᶻ" => MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R

def prodCover :
    (pullback (ProjSpace.π R n) (ProjSpace.π R p)).OpenCover :=
  Scheme.Pullback.openCoverOfLeftRight
    (ProjSpace.affineOpenCover R n).openCover (ProjSpace.affineOpenCover R p).openCover _ _

def chartIso (i : Fin (n + 1)) (j : Fin (p + 1)) :
    (prodCover R n p).X (i, j)
      ≅ Spec (.of <| (Away 𝒜ˣ (X i)) ⊗[R] (Away 𝒜ʸ (X j))) :=
  pullback.congrHom (ProjSpace.awayι_comp_π R n i) (ProjSpace.awayι_comp_π R p j)
    ≪≫ pullbackSpecIso R (Away 𝒜ˣ (X i)) (Away 𝒜ʸ (X j))

def chartMap (i : Fin (n + 1)) (j : Fin (p + 1)) :
    (prodCover R n p).X (i, j) ⟶ Proj 𝒜ᶻ :=
  (chartIso R n p i j).hom
    ≫ Spec.map (CommRingCat.ofHom (segreChart R n p i j))
    ≫ Proj.awayι 𝒜ᶻ (MvPolynomial.X (idx n p (i, j)))
        (ProjSpace.X_mem_one R N (idx n p (i, j))) one_pos

theorem chartMap_over (ij : Fin (n + 1) × Fin (p + 1)) :
    chartMap R n p ij.1 ij.2 ≫ ProjSpace.π R N
      = (prodCover R n p).f ij
          ≫ pullback.fst _ _ ≫ ProjSpace.π R n := by
  obtain ⟨i, j⟩ := ij
  change Fin (n + 1) at i; change Fin (p + 1) at j

  show chartMap R n p i j ≫ ProjSpace.π R N
    = (prodCover R n p).f (i, j) ≫ pullback.fst _ _ ≫ ProjSpace.π R n

  rw [chartMap, Category.assoc, Category.assoc, ProjSpace.awayι_comp_π,
    chartIso, Iso.trans_hom, Category.assoc]
  conv_rhs =>
    dsimp only [prodCover, Scheme.Pullback.openCoverOfLeftRight_f]
    rw [← Category.assoc]
    erw [pullback.lift_fst]
    erw [Category.assoc]

    enter [2]
    rw [show (ProjSpace.affineOpenCover R n).openCover.f i ≫ ProjSpace.π R n
        = Spec.map (CommRingCat.ofHom (algebraMap R (Away 𝒜ˣ (X i))))
      from ProjSpace.awayι_comp_π R n i]

  have hcong : (pullback.fst _ _
          : pullback ((ProjSpace.affineOpenCover R n).openCover.f i ≫ ProjSpace.π R n)
              ((ProjSpace.affineOpenCover R p).openCover.f j ≫ ProjSpace.π R p) ⟶ _)
        ≫ Spec.map (CommRingCat.ofHom (algebraMap R (Away 𝒜ˣ (X i))))
      = (pullback.congrHom (ProjSpace.awayι_comp_π R n i)
          (ProjSpace.awayι_comp_π R p j)).hom
        ≫ pullback.fst _ _
        ≫ Spec.map (CommRingCat.ofHom (algebraMap R (Away 𝒜ˣ (X i)))) := by
    rw [pullback.congrHom_hom, ← Category.assoc, pullback.lift_fst, Category.comp_id]; rfl
  erw [hcong]

  suffices h : (pullbackSpecIso R (Away 𝒜ˣ (X i)) (Away 𝒜ʸ (X j))).hom
        ≫ Spec.map (CommRingCat.ofHom (segreChart R n p i j))
        ≫ Spec.map (CommRingCat.ofHom
            (algebraMap R (Away 𝒜ᶻ (X (idx n p (i, j))))))
      = pullback.fst _ _
        ≫ Spec.map (CommRingCat.ofHom (algebraMap R (Away 𝒜ˣ (X i)))) by rw [h]; rfl
  erw [← pullbackSpecIso_hom_fst_assoc R (Away 𝒜ˣ (X i)) (Away 𝒜ʸ (X j))]
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 2
  refine CommRingCat.hom_ext (RingHom.ext fun r => ?_)
  show segreChart R n p i j (algebraMap R _ r)
    = Algebra.TensorProduct.includeLeftRingHom (algebraMap R (Away 𝒜ˣ (X i)) r)
  rw [segreChart_algebraMap, Algebra.TensorProduct.includeLeftRingHom_apply,
    Algebra.algebraMap_eq_smul_one (R := R) (A := Away 𝒜ʸ (X j)),
    Algebra.algebraMap_eq_smul_one (R := R) (A := Away 𝒜ˣ (X i))]
  exact (TensorProduct.smul_tmul r (1 : Away 𝒜ˣ (X i)) (1 : Away 𝒜ʸ (X j))).symm

@[reassoc]
theorem prodCover_fst (ij : Fin (n + 1) × Fin (p + 1)) :
    (prodCover R n p).f ij ≫ pullback.fst _ _
      = (pullback.fst _ _ : (prodCover R n p).X ij ⟶ _)
        ≫ Proj.awayι 𝒜ˣ (X ij.1) (ProjSpace.X_mem_one R n ij.1) one_pos := by
  dsimp only [prodCover, Scheme.Pullback.openCoverOfLeftRight_f]
  erw [pullback.lift_fst]; rfl

@[reassoc]
theorem prodCover_snd (ij : Fin (n + 1) × Fin (p + 1)) :
    (prodCover R n p).f ij ≫ pullback.snd _ _
      = (pullback.snd _ _ : (prodCover R n p).X ij ⟶ _)
        ≫ Proj.awayι 𝒜ʸ (X ij.2) (ProjSpace.X_mem_one R p ij.2) one_pos := by
  dsimp only [prodCover, Scheme.Pullback.openCoverOfLeftRight_f]
  erw [pullback.lift_snd]; rfl

@[reassoc]
theorem chartIso_incL (i : Fin (n + 1)) (j : Fin (p + 1)) :
    (chartIso R n p i j).hom
        ≫ Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom
            (A := Away 𝒜ˣ (X i)) (B := Away 𝒜ʸ (X j))))
      = pullback.fst _ _ := by
  rw [chartIso, Iso.trans_hom, Category.assoc]
  erw [pullbackSpecIso_hom_fst R (Away 𝒜ˣ (X i)) (Away 𝒜ʸ (X j))]
  rw [pullback.congrHom_hom]
  exact (pullback.lift_fst _ _ _).trans (Category.comp_id _)

@[reassoc]
theorem chartIso_incR (i : Fin (n + 1)) (j : Fin (p + 1)) :
    (chartIso R n p i j).hom
        ≫ Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight
            (R := R) (A := Away 𝒜ˣ (X i)) (B := Away 𝒜ʸ (X j))).toRingHom)
      = pullback.snd _ _ := by
  rw [chartIso, Iso.trans_hom, Category.assoc]
  erw [pullbackSpecIso_hom_snd R (Away 𝒜ˣ (X i)) (Away 𝒜ʸ (X j))]
  rw [pullback.congrHom_hom]
  exact (pullback.lift_snd _ _ _).trans (Category.comp_id _)

theorem isLocElem_ratio (i k : Fin (n + 1)) :
    HomogeneousLocalization.Away.isLocalizationElem
        (ProjSpace.X_mem_one R n i) (ProjSpace.X_mem_one R n k)
      = ProjSpace.ratio R n i k := by
  apply HomogeneousLocalization.val_injective
  simp only [HomogeneousLocalization.Away.isLocalizationElem,
    HomogeneousLocalization.Away.val_mk, ProjSpace.ratio, pow_one]

theorem range_SpecMap_awayMap (i k : Fin (n + 1)) :
    Set.range (Spec.map (CommRingCat.ofHom (HomogeneousLocalization.awayMap 𝒜ˣ
        (ProjSpace.X_mem_one R n k)
        (rfl : (X i * X k : MvPolynomial (Fin (n+1)) R) = X i * X k)))).base
      = (PrimeSpectrum.basicOpen (ProjSpace.ratio R n i k)
          : Set (PrimeSpectrum (Away 𝒜ˣ (X i)))) := by
  letI := (HomogeneousLocalization.awayMap 𝒜ˣ (ProjSpace.X_mem_one R n k)
    (rfl : (X i * X k : MvPolynomial (Fin (n+1)) R) = X i * X k)).toAlgebra
  letI := HomogeneousLocalization.Away.isLocalization_mul
    (ProjSpace.X_mem_one R n i) (ProjSpace.X_mem_one R n k) rfl one_ne_zero
  rw [← isLocElem_ratio R n i k]
  exact PrimeSpectrum.localization_away_comap_range _ _

theorem opensRange_prodCover_f (α : Fin (n + 1) × Fin (p + 1)) :
    ((prodCover R n p).f α).opensRange
      = pullback.fst (ProjSpace.π R n) (ProjSpace.π R p)
          ⁻¹ᵁ (Proj.awayι 𝒜ˣ (X α.1) (ProjSpace.X_mem_one R n α.1) one_pos).opensRange
        ⊓ pullback.snd (ProjSpace.π R n) (ProjSpace.π R p)
          ⁻¹ᵁ (Proj.awayι 𝒜ʸ (X α.2) (ProjSpace.X_mem_one R p α.2) one_pos).opensRange := by
  have key : Set.range ((prodCover R n p).f α).base
      = (pullback.fst (ProjSpace.π R n) (ProjSpace.π R p)).base ⁻¹' Set.range
          ((ProjSpace.affineOpenCover R n).openCover.f α.1).base
        ∩ (pullback.snd (ProjSpace.π R n) (ProjSpace.π R p)).base ⁻¹' Set.range
          ((ProjSpace.affineOpenCover R p).openCover.f α.2).base := by
    dsimp only [prodCover, Scheme.Pullback.openCoverOfLeftRight_f]
    exact Scheme.Pullback.range_map _ _ (ProjSpace.π R n) (ProjSpace.π R p)
      ((ProjSpace.affineOpenCover R n).openCover.f α.1)
      ((ProjSpace.affineOpenCover R p).openCover.f α.2) (𝟙 _)
      (Category.comp_id _) (Category.comp_id _)
  exact TopologicalSpace.Opens.ext key

theorem awayMap_ratio_transition (i k a : Fin (n + 1)) :
    (HomogeneousLocalization.awayMap 𝒜ˣ (ProjSpace.X_mem_one R n i)
        (mul_comm (X i) (X k) : (X i * X k : MvPolynomial (Fin (n+1)) R) = X k * X i))
      (ProjSpace.ratio R n k a)
    * (HomogeneousLocalization.awayMap 𝒜ˣ (ProjSpace.X_mem_one R n k)
        (rfl : (X i * X k : MvPolynomial (Fin (n+1)) R) = X i * X k))
      (ProjSpace.ratio R n i k)
    = (HomogeneousLocalization.awayMap 𝒜ˣ (ProjSpace.X_mem_one R n k)
        (rfl : (X i * X k : MvPolynomial (Fin (n+1)) R) = X i * X k))
      (ProjSpace.ratio R n i a) := by
  apply HomogeneousLocalization.val_injective
  simp only [HomogeneousLocalization.val_mul, ProjSpace.ratio,
    HomogeneousLocalization.awayMap_mk, HomogeneousLocalization.Away.val_mk,
    pow_one, Localization.mk_mul]
  rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  exact ⟨1, by push_cast; ring⟩

theorem overlap_fst_condition (ij kl : Fin (n + 1) × Fin (p + 1)) :
    (pullback.fst ((prodCover R n p).f ij)
          ((prodCover R n p).f kl)
        ≫ (chartIso R n p ij.1 ij.2).hom
        ≫ Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom))
      ≫ Proj.awayι 𝒜ˣ (X ij.1) (ProjSpace.X_mem_one R n ij.1) one_pos
    = (pullback.snd _ _
        ≫ (chartIso R n p kl.1 kl.2).hom
        ≫ Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom))
      ≫ Proj.awayι 𝒜ˣ (X kl.1) (ProjSpace.X_mem_one R n kl.1) one_pos := by
  simp only [Category.assoc]
  erw [chartIso_incL_assoc R n p ij.1 ij.2,
    chartIso_incL_assoc R n p kl.1 kl.2]
  erw [← prodCover_fst R n p ij, ← prodCover_fst R n p kl]
  rw [← Category.assoc, pullback.condition, Category.assoc]; rfl

theorem overlap_snd_condition (ij kl : Fin (n + 1) × Fin (p + 1)) :
    (pullback.fst ((prodCover R n p).f ij)
          ((prodCover R n p).f kl)
        ≫ (chartIso R n p ij.1 ij.2).hom
        ≫ Spec.map (CommRingCat.ofHom
            (Algebra.TensorProduct.includeRight (R := R)).toRingHom))
      ≫ Proj.awayι 𝒜ʸ (X ij.2) (ProjSpace.X_mem_one R p ij.2) one_pos
    = (pullback.snd _ _
        ≫ (chartIso R n p kl.1 kl.2).hom
        ≫ Spec.map (CommRingCat.ofHom
            (Algebra.TensorProduct.includeRight (R := R)).toRingHom))
      ≫ Proj.awayι 𝒜ʸ (X kl.2) (ProjSpace.X_mem_one R p kl.2) one_pos := by
  simp only [Category.assoc]
  erw [chartIso_incR_assoc R n p ij.1 ij.2,
    chartIso_incR_assoc R n p kl.1 kl.2]
  erw [← prodCover_snd R n p ij, ← prodCover_snd R n p kl]
  rw [← Category.assoc, pullback.condition, Category.assoc]; rfl

theorem chartMap_compatible_on_overlap (ij kl : Fin (n + 1) × Fin (p + 1)) :
    pullback.fst ((prodCover R n p).f ij)
        ((prodCover R n p).f kl)
      ≫ chartMap R n p ij.1 ij.2
    = pullback.snd _ _ ≫ chartMap R n p kl.1 kl.2 := by
  obtain ⟨i, j⟩ := ij; obtain ⟨k, l⟩ := kl
  change Fin (n + 1) at i; change Fin (n + 1) at k
  change Fin (p + 1) at j; change Fin (p + 1) at l

  simp only [chartMap, ← Category.assoc]

  set fstW := pullback.fst ((prodCover R n p).f (i, j))
    ((prodCover R n p).f (k, l)) with hfstW
  set sndW := pullback.snd ((prodCover R n p).f (i, j))
    ((prodCover R n p).f (k, l)) with hsndW
  set φ_ij := (fstW ≫ (chartIso R n p i j).hom)
    ≫ Spec.map (CommRingCat.ofHom (segreChart R n p i j)) with hφij
  set φ_kl := (sndW ≫ (chartIso R n p k l).hom)
    ≫ Spec.map (CommRingCat.ofHom (segreChart R n p k l)) with hφkl
  show φ_ij ≫ Proj.awayι 𝒜ᶻ (X (idx n p (i, j)))
      (ProjSpace.X_mem_one R N _) one_pos
    = φ_kl ≫ Proj.awayι 𝒜ᶻ (X (idx n p (k, l)))
      (ProjSpace.X_mem_one R N _) one_pos

  let ηx := pullback.lift
    (fstW ≫ (chartIso R n p i j).hom
      ≫ Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom))
    (sndW ≫ (chartIso R n p k l).hom
      ≫ Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom))
    (overlap_fst_condition R n p (i, j) (k, l))
  let ηx' := ηx ≫ (Proj.pullbackAwayιIso 𝒜ˣ (ProjSpace.X_mem_one R n i) one_pos
    (ProjSpace.X_mem_one R n k) one_pos
    (rfl : (X i * X k : MvPolynomial (Fin (n+1)) R) = X i * X k)).hom

  have hηx_fst : ηx' ≫ Spec.map (CommRingCat.ofHom (HomogeneousLocalization.awayMap 𝒜ˣ
      (ProjSpace.X_mem_one R n k) rfl))
      = fstW ≫ (chartIso R n p i j).hom
        ≫ Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom) := by
    rw [Category.assoc, Proj.pullbackAwayιIso_hom_SpecMap_awayMap_left, pullback.lift_fst]
  have hηx_snd : ηx' ≫ Spec.map (CommRingCat.ofHom (HomogeneousLocalization.awayMap 𝒜ˣ
      (ProjSpace.X_mem_one R n i) (mul_comm _ _)))
      = sndW ≫ (chartIso R n p k l).hom
        ≫ Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom) := by
    rw [show (mul_comm (X i) (X k) : (X i * X k : MvPolynomial (Fin (n+1)) R) = X k * X i)
      = (rfl : (_ : MvPolynomial (Fin (n+1)) R) = X i * X k).trans (mul_comm _ _) from rfl]
    rw [Category.assoc, Proj.pullbackAwayιIso_hom_SpecMap_awayMap_right, pullback.lift_snd]

  let ηy := pullback.lift
    (fstW ≫ (chartIso R n p i j).hom
      ≫ Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := R)).toRingHom))
    (sndW ≫ (chartIso R n p k l).hom
      ≫ Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := R)).toRingHom))
    (overlap_snd_condition R n p (i, j) (k, l))
  let ηy' := ηy ≫ (Proj.pullbackAwayιIso 𝒜ʸ (ProjSpace.X_mem_one R p j) one_pos
    (ProjSpace.X_mem_one R p l) one_pos
    (rfl : (X j * X l : MvPolynomial (Fin (p+1)) R) = X j * X l)).hom
  have hηy_fst : ηy' ≫ Spec.map (CommRingCat.ofHom (HomogeneousLocalization.awayMap 𝒜ʸ
      (ProjSpace.X_mem_one R p l) rfl))
      = fstW ≫ (chartIso R n p i j).hom
        ≫ Spec.map (CommRingCat.ofHom
          (Algebra.TensorProduct.includeRight (R := R)).toRingHom) := by
    rw [Category.assoc, Proj.pullbackAwayιIso_hom_SpecMap_awayMap_left, pullback.lift_fst]
  have hηy_snd : ηy' ≫ Spec.map (CommRingCat.ofHom (HomogeneousLocalization.awayMap 𝒜ʸ
      (ProjSpace.X_mem_one R p j) (mul_comm _ _)))
      = sndW ≫ (chartIso R n p k l).hom
        ≫ Spec.map (CommRingCat.ofHom
          (Algebra.TensorProduct.includeRight (R := R)).toRingHom) := by
    rw [show (mul_comm (X j) (X l) : (X j * X l : MvPolynomial (Fin (p+1)) R) = X l * X j)
      = (rfl : (_ : MvPolynomial (Fin (p+1)) R) = X j * X l).trans (mul_comm _ _) from rfl]
    rw [Category.assoc, Proj.pullbackAwayιIso_hom_SpecMap_awayMap_right, pullback.lift_snd]

  haveI hoi : IsOpenImmersion (Spec.map (CommRingCat.ofHom (HomogeneousLocalization.awayMap 𝒜ᶻ
      (ProjSpace.X_mem_one R N (idx n p (k, l)))
      (rfl : (X (idx n p (i, j)) * X (idx n p (k, l))
        : MvPolynomial (Fin (N+1)) R) = _)))) := by
    rw [← Proj.pullbackAwayιIso_inv_fst 𝒜ᶻ (ProjSpace.X_mem_one R N _) one_pos
      (ProjSpace.X_mem_one R N _) one_pos rfl]
    infer_instance
  have hrange : Set.range (φ_ij).base ⊆ Set.range
      (Spec.map (CommRingCat.ofHom (HomogeneousLocalization.awayMap 𝒜ᶻ
        (ProjSpace.X_mem_one R N (idx n p (k, l)))
        (rfl : (X (idx n p (i, j)) * X (idx n p (k, l))
          : MvPolynomial (Fin (N+1)) R) = _)))).base := by

    rw [range_SpecMap_awayMap R N
      (idx n p (i, j)) (idx n p (k, l))]
    rintro _ ⟨w, rfl⟩
    show ProjSpace.ratio R N _ _ ∉ (φ_ij.base w).asIdeal
    intro habs

    have hψ : segreChart R n p i j (ProjSpace.ratio R N
        (idx n p (i, j)) (idx n p (k, l)))
        ∈ ((fstW ≫ (chartIso R n p i j).hom).base w).asIdeal := habs
    rw [segreChart_ratio,
      show (ProjSpace.ratio R n i k ⊗ₜ[R] ProjSpace.ratio R p j l
        : Tij R n p i j)
      = (ProjSpace.ratio R n i k ⊗ₜ[R] 1) * (1 ⊗ₜ[R] ProjSpace.ratio R p j l) from by
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]] at hψ
    rcases ((fstW ≫ (chartIso R n p i j).hom).base w).isPrime.mem_or_mem hψ
      with hψ' | hψ'
    ·

      refine absurd ?_
        (show ProjSpace.ratio R n i k ∉ ((fstW ≫ (chartIso R n p i j).hom
          ≫ Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom)).base w).asIdeal
          from by
            rw [← hηx_fst, Scheme.Hom.comp_apply]
            exact (range_SpecMap_awayMap R n i k).le ⟨_, rfl⟩)
      exact hψ'
    · refine absurd ?_
        (show ProjSpace.ratio R p j l ∉ ((fstW ≫ (chartIso R n p i j).hom
          ≫ Spec.map (CommRingCat.ofHom
            (Algebra.TensorProduct.includeRight (R := R)).toRingHom)).base w).asIdeal
          from by
            rw [← hηy_fst, Scheme.Hom.comp_apply]
            exact (range_SpecMap_awayMap R p j l).le ⟨_, rfl⟩)
      exact hψ'

  let ηz' := IsOpenImmersion.lift _ _ hrange
  have hstar1 : ηz' ≫ Spec.map (CommRingCat.ofHom (HomogeneousLocalization.awayMap 𝒜ᶻ
      (ProjSpace.X_mem_one R N (idx n p (k, l))) rfl)) = φ_ij :=
    IsOpenImmersion.lift_fac _ _ hrange

  let W := pullback ((prodCover R n p).f (i, j))
    ((prodCover R n p).f (k, l))
  let adj : ∀ {A : Type u} [CommRing A], (W ⟶ Spec (.of A)) → (A →+* Γ(W, ⊤)) :=
    fun {A} _ h => ((Scheme.ΓSpecIso (.of A)).inv ≫ h.appTop).hom

  have adj_comp : ∀ {A B : Type u} [CommRing A] [CommRing B] (φ : A →+* B)
      (h : W ⟶ Spec (.of B)),
      adj (h ≫ Spec.map (CommRingCat.ofHom φ)) = (adj h).comp φ := fun {A B} _ _ φ h => by
    change ((Scheme.ΓSpecIso (.of A)).inv
      ≫ (Spec.map (CommRingCat.ofHom φ)).appTop ≫ h.appTop).hom = _
    rw [← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality]
    rfl
  let τ := adj (fstW ≫ (chartIso R n p i j).hom)
  let ρ₁ := adj (sndW ≫ (chartIso R n p k l).hom)

  have hX : ∀ a, ρ₁ (ProjSpace.ratio R n k a ⊗ₜ[R] (1 : Away 𝒜ʸ (X l)))
      * τ (ProjSpace.ratio R n i k ⊗ₜ[R] (1 : Away 𝒜ʸ (X j)))
      = τ (ProjSpace.ratio R n i a ⊗ₜ[R] (1 : Away 𝒜ʸ (X j))) := fun a => by
    have := congrArg (adj ηx') (awayMap_ratio_transition R n i k a)
    rw [map_mul] at this
    have h1 : ∀ r, adj ηx' (HomogeneousLocalization.awayMap 𝒜ˣ
        (ProjSpace.X_mem_one R n k) rfl r) = τ (r ⊗ₜ[R] 1) := fun r =>
      (RingHom.congr_fun ((adj_comp _ ηx').symm.trans (congrArg adj hηx_fst)) r).trans
        (by rw [← Category.assoc, adj_comp]; rfl)
    have h2 : ∀ r, adj ηx' (HomogeneousLocalization.awayMap 𝒜ˣ
        (ProjSpace.X_mem_one R n i) (mul_comm _ _) r) = ρ₁ (r ⊗ₜ[R] 1) := fun r =>
      (RingHom.congr_fun ((adj_comp _ ηx').symm.trans (congrArg adj hηx_snd)) r).trans
        (by rw [← Category.assoc, adj_comp]; rfl)
    rw [h2, h1, h1] at this; exact this

  have hY : ∀ b, ρ₁ ((1 : Away 𝒜ˣ (X k)) ⊗ₜ[R] ProjSpace.ratio R p l b)
      * τ ((1 : Away 𝒜ˣ (X i)) ⊗ₜ[R] ProjSpace.ratio R p j l)
      = τ ((1 : Away 𝒜ˣ (X i)) ⊗ₜ[R] ProjSpace.ratio R p j b) := fun b => by
    have := congrArg (adj ηy') (awayMap_ratio_transition R p j l b)
    rw [map_mul] at this
    have h1 : ∀ r, adj ηy' (HomogeneousLocalization.awayMap 𝒜ʸ
        (ProjSpace.X_mem_one R p l) rfl r) = τ ((1 : Away 𝒜ˣ (X i)) ⊗ₜ[R] r) := fun r =>
      (RingHom.congr_fun ((adj_comp _ ηy').symm.trans (congrArg adj hηy_fst)) r).trans
        (by rw [← Category.assoc, adj_comp]; rfl)
    have h2 : ∀ r, adj ηy' (HomogeneousLocalization.awayMap 𝒜ʸ
        (ProjSpace.X_mem_one R p j) (mul_comm _ _) r) = ρ₁ ((1 : Away 𝒜ˣ (X k)) ⊗ₜ[R] r) :=
      fun r =>
        (RingHom.congr_fun ((adj_comp _ ηy').symm.trans (congrArg adj hηy_snd)) r).trans
          (by rw [← Category.assoc, adj_comp]; rfl)
    rw [h2, h1, h1] at this; exact this

  have hξ : ∀ r, adj ηz' (HomogeneousLocalization.awayMap 𝒜ᶻ
      (ProjSpace.X_mem_one R N (idx n p (k, l))) rfl r)
      = τ (segreChart R n p i j r) := fun r =>
    (RingHom.congr_fun ((adj_comp _ ηz').symm.trans (congrArg adj hstar1)) r).trans
      (RingHom.congr_fun (adj_comp _ _) r)
  have hstar2 : ηz' ≫ Spec.map (CommRingCat.ofHom (HomogeneousLocalization.awayMap 𝒜ᶻ
      (ProjSpace.X_mem_one R N (idx n p (i, j)))
      (mul_comm _ _))) = φ_kl := by
    refine ext_to_Spec ?_
    refine CommRingCat.hom_ext (RingHom.ext fun z => ?_)
    show adj (ηz' ≫ Spec.map _) z = adj φ_kl z
    rw [adj_comp, hφkl, adj_comp]
    show adj ηz' (HomogeneousLocalization.awayMap 𝒜ᶻ _ (mul_comm _ _) z)
      = ρ₁ (segreChart R n p k l z)

    have hz : z ∈ Algebra.adjoin R (Set.range (ProjSpace.ratio R N
        (idx n p (k, l)))) := by
      rw [ProjSpace.adjoin_range_ratio]; exact Algebra.mem_top
    induction hz using Algebra.adjoin_induction with
    | add a b _ _ ha hb => simp only [map_add, ha, hb]
    | mul a b _ _ ha hb => simp only [map_mul, ha, hb]
    | algebraMap r =>

        rw [segreChart_algebraMap,
          show ((1 : Away 𝒜ˣ (X k)) ⊗ₜ[R] algebraMap R (Away 𝒜ʸ (X l)) r : Away 𝒜ˣ (X k) ⊗[R] _)
            = (Algebra.TensorProduct.includeRight (R := R)).toRingHom (algebraMap R _ r) from rfl,
          show ρ₁ ((Algebra.TensorProduct.includeRight (R := R)).toRingHom
              (algebraMap R (Away 𝒜ʸ (X l)) r))
            = adj ηy' (HomogeneousLocalization.awayMap 𝒜ʸ
              (ProjSpace.X_mem_one R p j) (mul_comm _ _) (algebraMap R _ r)) from
            ((RingHom.congr_fun ((adj_comp _ ηy').symm.trans (congrArg adj hηy_snd)) _).trans
              (by rw [← Category.assoc, adj_comp]; rfl)).symm]

        rw [show HomogeneousLocalization.awayMap 𝒜ᶻ (ProjSpace.X_mem_one R N _)
              (mul_comm _ _) (algebraMap R _ r)
            = HomogeneousLocalization.awayMap 𝒜ᶻ (ProjSpace.X_mem_one R N
              (idx n p (k, l))) rfl (algebraMap R _ r) from by
          show HomogeneousLocalization.awayMap 𝒜ᶻ _ _
              (HomogeneousLocalization.fromZeroRingHom _ _ (ProjSpace.grad0Equiv R N r)) = _
          rw [HomogeneousLocalization.awayMap_fromZeroRingHom,
            ← HomogeneousLocalization.awayMap_fromZeroRingHom _
              (ProjSpace.X_mem_one R N (idx n p (k, l))) rfl]
          rfl,
          hξ, segreChart_algebraMap,
          show ((1 : Away 𝒜ˣ (X i)) ⊗ₜ[R] algebraMap R (Away 𝒜ʸ (X j)) r : Away 𝒜ˣ (X i) ⊗[R] _)
            = (Algebra.TensorProduct.includeRight (R := R)).toRingHom (algebraMap R _ r) from rfl,
          show τ ((Algebra.TensorProduct.includeRight (R := R)).toRingHom
              (algebraMap R (Away 𝒜ʸ (X j)) r))
            = adj ηy' (HomogeneousLocalization.awayMap 𝒜ʸ
              (ProjSpace.X_mem_one R p l) rfl (algebraMap R _ r)) from
            ((RingHom.congr_fun ((adj_comp _ ηy').symm.trans (congrArg adj hηy_fst)) _).trans
              (by rw [← Category.assoc, adj_comp]; rfl)).symm]
        congr 1
        show HomogeneousLocalization.awayMap 𝒜ʸ _ _
            (HomogeneousLocalization.fromZeroRingHom _ _ (ProjSpace.grad0Equiv R p r)) = _
        rw [HomogeneousLocalization.awayMap_fromZeroRingHom,
          ← HomogeneousLocalization.awayMap_fromZeroRingHom _
            (ProjSpace.X_mem_one R p j) (mul_comm _ _)]
        rfl
    | mem z hzm =>
        obtain ⟨β, rfl⟩ := hzm
        obtain ⟨⟨a, b⟩, rfl⟩ := (idx n p).surjective β

        have hT := congrArg (adj ηz') (awayMap_ratio_transition R N
          (idx n p (i, j)) (idx n p (k, l))
          (idx n p (a, b)))
        rw [map_mul, hξ, hξ, segreChart_ratio,
          segreChart_ratio] at hT
        rw [segreChart_ratio]

        have hXY : ρ₁ (ProjSpace.ratio R n k a ⊗ₜ[R] ProjSpace.ratio R p l b)
            * τ (ProjSpace.ratio R n i k ⊗ₜ[R] ProjSpace.ratio R p j l)
            = τ (ProjSpace.ratio R n i a ⊗ₜ[R] ProjSpace.ratio R p j b) := by
          have := mul_mul_mul_comm
            (ρ₁ (ProjSpace.ratio R n k a ⊗ₜ[R] (1 : Away 𝒜ʸ (X l))))
            (ρ₁ ((1 : Away 𝒜ˣ (X k)) ⊗ₜ[R] ProjSpace.ratio R p l b))
            (τ (ProjSpace.ratio R n i k ⊗ₜ[R] (1 : Away 𝒜ʸ (X j))))
            (τ ((1 : Away 𝒜ˣ (X i)) ⊗ₜ[R] ProjSpace.ratio R p j l))
          rw [hX a, hY b, ← map_mul, ← map_mul, ← map_mul,
            Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
            Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, mul_one,
            one_mul, mul_one, one_mul] at this
          exact this

        have hunit : IsUnit (τ (ProjSpace.ratio R n i k
            ⊗ₜ[R] ProjSpace.ratio R p j l)) := by
          have hux := hX i
          rw [ProjSpace.ratio_self, ← Algebra.TensorProduct.one_def, map_one] at hux
          have huy := hY j
          rw [ProjSpace.ratio_self, ← Algebra.TensorProduct.one_def, map_one] at huy
          have : τ (ProjSpace.ratio R n i k ⊗ₜ[R] ProjSpace.ratio R p j l)
              = τ (ProjSpace.ratio R n i k ⊗ₜ[R] (1 : Away 𝒜ʸ (X j)))
              * τ ((1 : Away 𝒜ˣ (X i)) ⊗ₜ[R] ProjSpace.ratio R p j l) := by
            rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
          rw [this]
          exact (IsUnit.of_mul_eq_one _ ((mul_comm _ _).trans hux)).mul
            (IsUnit.of_mul_eq_one _ ((mul_comm _ _).trans huy))

        exact hunit.mul_right_cancel (hT.trans hXY.symm)

  rw [← hstar1, ← hstar2, Category.assoc, Category.assoc]
  erw [Proj.SpecMap_awayMap_awayι, Proj.SpecMap_awayMap_awayι]

def segre2 :
    pullback (ProjSpace.π R n) (ProjSpace.π R p) ⟶ Proj 𝒜ᶻ :=
  (prodCover R n p).glueMorphisms
    (fun ij => chartMap R n p ij.1 ij.2)
    (chartMap_compatible_on_overlap R n p)

theorem segre2_over :
    segre2 R n p ≫ ProjSpace.π R N
      = pullback.fst _ _ ≫ ProjSpace.π R n := by
  refine (prodCover R n p).hom_ext _ _ (fun ij => ?_)
  rw [segre2, ← Category.assoc, Scheme.Cover.ι_glueMorphisms]
  exact chartMap_over R n p ij

set_option maxHeartbeats 16000000 in

theorem segre2_preimage (i : Fin (n + 1)) (j : Fin (p + 1)) :
    segre2 R n p
        ⁻¹ᵁ (Proj.awayι 𝒜ᶻ (X (idx n p (i, j)))
          (ProjSpace.X_mem_one R N _) one_pos).opensRange
      = ((prodCover R n p).f (i, j)).opensRange := by

  rw [Proj.opensRange_awayι, opensRange_prodCover_f,
    Proj.opensRange_awayι, Proj.opensRange_awayι]

  have comp_eq_chart : ∀ (k : Fin (n + 1)) (l : Fin (p + 1)),
      (prodCover R n p).f (k, l)
        ⁻¹ᵁ (segre2 R n p
          ⁻¹ᵁ Proj.basicOpen 𝒜ᶻ (X (idx n p (i, j))))
      = (prodCover R n p).f (k, l)
        ⁻¹ᵁ (pullback.fst (ProjSpace.π R n) (ProjSpace.π R p)
            ⁻¹ᵁ Proj.basicOpen 𝒜ˣ (X i)
          ⊓ pullback.snd (ProjSpace.π R n) (ProjSpace.π R p)
            ⁻¹ᵁ Proj.basicOpen 𝒜ʸ (X j)) := fun k l => by

    rw [segre2,
      ← Scheme.Hom.comp_preimage ((prodCover R n p).f (k, l))
        ((prodCover R n p).glueMorphisms _ _),
      (prodCover R n p).ι_glueMorphisms _ _ (k, l)]
    change chartMap R n p k l ⁻¹ᵁ _ = _
    rw [chartMap, Scheme.Hom.comp_preimage, Scheme.Hom.comp_preimage,
      Proj.awayι_preimage_basicOpen 𝒜ᶻ (ProjSpace.X_mem_one R N _) one_pos
        (ProjSpace.X_mem_one R N (idx n p (i, j))) one_pos,
      isLocElem_ratio]

    have hpf : (prodCover R n p).f (k, l)
          ⁻¹ᵁ (pullback.fst (ProjSpace.π R n) (ProjSpace.π R p)
            ⁻¹ᵁ Proj.basicOpen 𝒜ˣ (X i))
        = ((chartIso R n p k l).hom
            ≫ Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom))
          ⁻¹ᵁ PrimeSpectrum.basicOpen (ProjSpace.ratio R n k i) := by
      rw [chartIso_incL, ← isLocElem_ratio R n k i,
        ← Proj.awayι_preimage_basicOpen 𝒜ˣ (ProjSpace.X_mem_one R n k) one_pos
          (ProjSpace.X_mem_one R n i) one_pos,
        ← Scheme.Hom.comp_preimage]
      exact congrArg (· ⁻¹ᵁ _) (prodCover_fst R n p (k, l))
    have hps : (prodCover R n p).f (k, l)
          ⁻¹ᵁ (pullback.snd (ProjSpace.π R n) (ProjSpace.π R p)
            ⁻¹ᵁ Proj.basicOpen 𝒜ʸ (X j))
        = ((chartIso R n p k l).hom
            ≫ Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight
              (R := R)).toRingHom))
          ⁻¹ᵁ PrimeSpectrum.basicOpen (ProjSpace.ratio R p l j) := by
      rw [chartIso_incR, ← isLocElem_ratio R p l j,
        ← Proj.awayι_preimage_basicOpen 𝒜ʸ (ProjSpace.X_mem_one R p l) one_pos
          (ProjSpace.X_mem_one R p j) one_pos,
        ← Scheme.Hom.comp_preimage]
      exact congrArg (· ⁻¹ᵁ _) (prodCover_snd R n p (k, l))
    rw [show (prodCover R n p).f (k, l) ⁻¹ᵁ (_ ⊓ _)
        = (prodCover R n p).f (k, l) ⁻¹ᵁ _
          ⊓ (prodCover R n p).f (k, l) ⁻¹ᵁ _ from rfl, hpf, hps,
      Scheme.Hom.comp_preimage, Scheme.Hom.comp_preimage]

    rw [show (_ ⁻¹ᵁ _ ⊓ _ ⁻¹ᵁ _ : ((prodCover R n p).X (k, l)).Opens)
        = (chartIso R n p k l).hom ⁻¹ᵁ (_ ⊓ _) from rfl]
    congr 1
    erw [← PrimeSpectrum.basicOpen_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
      ← segreChart_ratio R n p k l i j]
    rfl

  have hcov := (prodCover R n p).iSup_opensRange
  refine le_antisymm (fun q hq => ?_) (fun q hq => ?_)
  all_goals
    obtain ⟨⟨k, l⟩, q', rfl⟩ := TopologicalSpace.Opens.mem_iSup.mp
      (show q ∈ ⨆ α, ((prodCover R n p).f α).opensRange from hcov.ge trivial)
  · exact (comp_eq_chart k l).le hq
  · exact (comp_eq_chart k l).ge hq

set_option maxHeartbeats 25600000 in

theorem segre2_closedImmersion :
    IsClosedImmersion (segre2 R n p) := by
  refine IsZariskiLocalAtTarget.of_openCover (P := @IsClosedImmersion)
    (𝒰 := (ProjSpace.affineOpenCover R N).openCover) (fun β => ?_)
  dsimp only [Scheme.Cover.pullbackHom]

  obtain ⟨⟨i, j⟩, hβ⟩ := (idx n p).surjective β
  subst hβ

  have hrange : Set.range ((prodCover R n p).f (i, j)).base
      = Set.range (pullback.fst (segre2 R n p)
        ((ProjSpace.affineOpenCover R N).openCover.f (idx n p (i, j)))).base := by
    have := segre2_preimage R n p i j
    rw [← Scheme.Hom.opensRange_pullbackFst] at this
    exact congrArg SetLike.coe this.symm

  let e := IsOpenImmersion.isoOfRangeEq ((prodCover R n p).f (i, j))
    (pullback.fst _ _) hrange
  have hθcond : (prodCover R n p).f (i, j) ≫ segre2 R n p
      = ((chartIso R n p i j).hom
          ≫ Spec.map (CommRingCat.ofHom (segreChart R n p i j)))
        ≫ (ProjSpace.affineOpenCover R N).openCover.f (idx n p (i, j)) := by
    rw [segre2, (prodCover R n p).ι_glueMorphisms _ _ (i, j),
      Category.assoc, ProjSpace.affineOpenCover_f]
    rfl
  let θ := pullback.lift ((prodCover R n p).f (i, j))
    ((chartIso R n p i j).hom
      ≫ Spec.map (CommRingCat.ofHom (segreChart R n p i j))) hθcond
  have hsnd : e.hom ≫ pullback.snd (segre2 R n p)
        ((ProjSpace.affineOpenCover R N).openCover.f (idx n p (i, j)))
      = (chartIso R n p i j).hom
        ≫ Spec.map (CommRingCat.ofHom (segreChart R n p i j)) := by
    rw [show e.hom = θ from (cancel_mono (pullback.fst _ _)).mp
      ((IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _).trans (pullback.lift_fst _ _ _).symm)]
    exact pullback.lift_snd _ _ _

  have hci : IsClosedImmersion (e.hom ≫ pullback.snd (segre2 R n p)
      ((ProjSpace.affineOpenCover R N).openCover.f (idx n p (i, j)))) := by
    rw [hsnd]
    exact (MorphismProperty.cancel_left_of_respectsIso (P := @IsClosedImmersion)
      (chartIso R n p i j).hom _).mpr
      (IsClosedImmersion.spec_of_surjective _ (segreChart_surjective R n p i j))
  exact (MorphismProperty.cancel_left_of_respectsIso (P := @IsClosedImmersion) e.hom _).mp hci

end ProductCover

section Recursive

variable (R : Type u) [CommRing R]

structure SegreDatum {m : ℕ} (e : Fin m → ℕ) where

  Nd : ℕ

  segσ : ProjSpace.prodOver R e
    ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (Nd + 1)) R)

  hσ_closed : IsClosedImmersion segσ

  hσ_over : segσ ≫ ProjSpace.π R Nd = ProjSpace.prodOverπ R e

attribute [scoped instance] SegreDatum.hσ_closed

def eval0 : MvPolynomial (Fin (0 + 1)) R →+* Γ(Spec (.of R), ⊤) :=
  (Scheme.ΓSpecIso (.of R)).inv.hom.comp
    ((MvPolynomial.aeval (R := R) (fun _ => (1 : R))).toRingHom)

theorem eval0_irrelevant :
    (HomogeneousIdeal.irrelevant
      (homogeneousSubmodule (Fin (0 + 1)) R)).toIdeal.map (eval0 R) = ⊤ := by
  rw [Ideal.eq_top_iff_one]
  have hX0 : eval0 R (X 0) = 1 := by
    unfold eval0
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      MvPolynomial.aeval_X]
    exact map_one _
  rw [← hX0]
  refine Ideal.mem_map_of_mem _ ?_
  exact (HomogeneousIdeal.mem_irrelevant_iff _ _).mpr
    (DirectSum.decompose_of_mem_ne _ (ProjSpace.X_mem_one R 0 0) one_ne_zero)

theorem eval0_grad0 :
    ((eval0 R).comp
        (algebraMap ((homogeneousSubmodule (Fin (0 + 1)) R) 0)
          (MvPolynomial (Fin (0 + 1)) R))).comp
      (ProjSpace.grad0Equiv R 0).toRingHom
      = (Scheme.ΓSpecIso (.of R)).inv.hom := by
  ext r
  show (eval0 R) (algebraMap _ _ ((ProjSpace.grad0Equiv R 0) r)) = _
  have hval : (algebraMap ((homogeneousSubmodule (Fin (0 + 1)) R) 0)
      (MvPolynomial (Fin (0 + 1)) R)) ((ProjSpace.grad0Equiv R 0) r) = MvPolynomial.C r := rfl
  rw [hval, eval0, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, MvPolynomial.aeval_C]
  rfl

theorem segreAux0_section :
    Proj.fromOfGlobalSections (homogeneousSubmodule (Fin (0 + 1)) R)
        (eval0 R) (eval0_irrelevant R)
      ≫ ProjSpace.π R 0 = 𝟙 (Spec (.of R)) := by
  rw [ProjSpace.π, ← Category.assoc, Proj.fromOfGlobalSections_toSpecZero,
    Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    eval0_grad0, CommRingCat.ofHom_hom]
  exact toSpecΓ_SpecMap_ΓSpecIso_inv (.of R)

def segreAux0 : SegreDatum R (Fin.elim0 : Fin 0 → ℕ) where
  Nd := 0
  segσ := Proj.fromOfGlobalSections (homogeneousSubmodule (Fin (0 + 1)) R)
    (eval0 R) (eval0_irrelevant R)
  hσ_closed := by

    haveI hsep : IsSeparated (ProjSpace.π R 0) :=
      (ProjSpace.isProper_π R 0).toIsSeparated
    haveI hcomp : IsClosedImmersion (Proj.fromOfGlobalSections (homogeneousSubmodule (Fin (0 + 1)) R)
        (eval0 R) (eval0_irrelevant R)
        ≫ ProjSpace.π R 0) := by
      rw [segreAux0_section R]; infer_instance
    exact @IsClosedImmersion.of_comp _ _ _ _ (ProjSpace.π R 0) hcomp hsep
  hσ_over := by
    show _ = 𝟙 (Spec (.of R))
    exact segreAux0_section R

def segreAuxSucc {m : ℕ} (e : Fin (m + 1) → ℕ)
    (ih : SegreDatum R (e ∘ Fin.succ)) : SegreDatum R e where
  Nd := bigN (e 0) ih.Nd
  segσ :=

    pullback.map _ _ _ _ (𝟙 _) ih.segσ (𝟙 _) (by simp) (by simp [ih.hσ_over])

    ≫ segre2 R (e 0) ih.Nd
  hσ_closed := by
    haveI : IsClosedImmersion (pullback.map (ProjSpace.π R (e 0))
        (ProjSpace.prodOverπ R (e ∘ Fin.succ)) (ProjSpace.π R (e 0))
        (ProjSpace.π R ih.Nd) (𝟙 _) ih.segσ (𝟙 _) (by simp)
        (by simp [ih.hσ_over])) := by

      refine MorphismProperty.IsStableUnderBaseChange.of_isPullback
        (P := @IsClosedImmersion)
        (f := pullback.snd (ProjSpace.π R (e 0)) (ProjSpace.π R ih.Nd))
        (f' := pullback.snd _ _) ?_ ih.hσ_closed

      refine (IsPullback.of_right ?_ (pullback.lift_snd _ _ _)
        (IsPullback.of_hasPullback (ProjSpace.π R (e 0)) (ProjSpace.π R ih.Nd))).flip
      rw [pullback.lift_fst, Category.comp_id, ih.hσ_over]
      exact IsPullback.of_hasPullback _ _
    exact MorphismProperty.IsStableUnderComposition.comp_mem _ _ this
      (segre2_closedImmersion R (e 0) ih.Nd)
  hσ_over := by
    rw [Category.assoc, segre2_over]
    show pullback.map _ _ _ _ _ _ _ _ _ ≫ pullback.fst _ _ ≫ _
      = pullback.fst _ _ ≫ ProjSpace.π R (e 0)
    rw [← Category.assoc, pullback.lift_fst, Category.comp_id]

def segreAux : ∀ {m : ℕ} (e : Fin m → ℕ), SegreDatum R e
  | 0, e => (funext (fun k => k.elim0) : e = Fin.elim0) ▸ segreAux0 R
  | m + 1, e => segreAuxSucc R e (segreAux (e ∘ Fin.succ))

end Recursive

end ProjSpace.Segre
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_ChowDatumProj_nonempty_of.AlgebraicGeometry.ProjSpace FermatProofs.S_AlgebraicGeometry_ChowDatumProj_nonempty_of.AlgebraicGeometry.ProjSpace.Segre"
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_ChowDatumProj_nonempty_of.AlgebraicGeometry.ProjSpace"

section Converter

open ProjSpace.Segre

variable {R : Type u} [CommRing R] {V : Scheme.{u}} (π : V ⟶ Spec (.of R))

namespace ChowDatum p2m_export "AlgebraicGeometry.ChowDatum" "open_dense hι_closed hp_isoU p m U hp_proper hover V' e ι" end ChowDatum
namespace ChowDatum
p2m_open_scoped "AlgebraicGeometry.ChowDatum" in

private def _root_.AlgebraicGeometry.ChowDatum.toChowDatumProj (D : ChowDatum π) : ChowDatumProj π where
  Nd := (segreAux R D.e).Nd
  V' := D.V'
  p := D.p
  ιN := D.ι ≫ (segreAux R D.e).segσ
  hp_proper := D.hp_proper
  hιN_closed := by
    haveI := D.hι_closed
    haveI := (segreAux R D.e).hσ_closed
    exact MorphismProperty.IsStableUnderComposition.comp_mem _ _ inferInstance inferInstance
  hoverN := by
    rw [Category.assoc, (segreAux R D.e).hσ_over, D.hover]
  U := D.U
  open_dense := D.open_dense
  hp_isoU := D.hp_isoU

end ChowDatum
p2m_export "AlgebraicGeometry" "ChowDatum.toChowDatumProj"
p2m_open_scoped "AlgebraicGeometry.ChowDatum" in

theorem ChowDatum.nonempty_chowDatumProj_of :
    Nonempty (ChowDatum π) → Nonempty (ChowDatumProj π) :=
  fun ⟨D⟩ => ⟨D.toChowDatumProj π⟩

end Converter
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_ChowDatumProj_nonempty_of.AlgebraicGeometry.ProjSpace FermatProofs.S_AlgebraicGeometry_ChowDatumProj_nonempty_of.AlgebraicGeometry.ProjSpace.Segre"

end AlgebraicGeometry
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_ChowDatumProj_nonempty_of.AlgebraicGeometry.ProjSpace FermatProofs.S_AlgebraicGeometry_ChowDatumProj_nonempty_of.AlgebraicGeometry.ProjSpace.Segre FermatProofs.S_AlgebraicGeometry_ChowDatumProj_nonempty_of.AlgebraicGeometry"

theorem solution {R : Type u} [CommRing R] {V : AlgebraicGeometry.Scheme.{u}}
    (π : V ⟶ AlgebraicGeometry.Spec (.of R)) :
    Nonempty (AlgebraicGeometry.ChowDatum π) → Nonempty (AlgebraicGeometry.ChowDatumProj π) :=
  AlgebraicGeometry.ChowDatum.nonempty_chowDatumProj_of π

end
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_ChowDatumProj_nonempty_of.AlgebraicGeometry.ProjSpace FermatProofs.S_AlgebraicGeometry_ChowDatumProj_nonempty_of.AlgebraicGeometry.ProjSpace.Segre FermatProofs.S_AlgebraicGeometry_ChowDatumProj_nonempty_of.AlgebraicGeometry"
end S_AlgebraicGeometry_ChowDatumProj_nonempty_of
end FermatProofs
end
section

open CategoryTheory AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

universe u
theorem AlgebraicGeometry.ChowDatumProj.nonempty_of {R : Type u} [CommRing R] {V : Scheme.{u}}
    (π : V ⟶ Spec (.of R)) : Nonempty (ChowDatum π) → Nonempty (ChowDatumProj π) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_ChowDatumProj_nonempty_of.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_OModulePresheaf_Leray_nonempty_HTot_equiv

set_option autoImplicit false

universe u

p2m_open "CategoryTheory AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_OModulePresheaf_Leray_nonempty_HTot_equiv.AlgebraicGeometry TopologicalSpace Opposite"

noncomputable section

set_option autoImplicit false

section

p2m_open "CategoryTheory AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_OModulePresheaf_Leray_nonempty_HTot_equiv.AlgebraicGeometry TopologicalSpace Opposite"

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "Spec Scheme IsSeparated OModulePresheaf.Leray.LerayDoubleComplex Scheme.OrderedAffineCover OModulePresheaf OModulePresheaf.unit"
namespace OModulePresheaf
p2m_export "AlgebraicGeometry.OModulePresheaf" "Leray.LerayDoubleComplex cochain d H0 HSucc unit mk mk.injEq"
namespace Leray
p2m_export "AlgebraicGeometry.OModulePresheaf.Leray" "LerayDoubleComplex biAug dH dV rows_exact leray_dV_comp_biAug"
namespace Stair
p2m_open "AlgebraicGeometry.OModulePresheaf.Leray AlgebraicGeometry.OModulePresheaf AlgebraicGeometry"

section Generic

variable {R : Type u} [CommRing R] {D : DoubleComplex.Bounded R}

theorem dTot_single_apply_succ {n pp q : ℕ} (h : pp + 1 + q = n + 1)
    (j : DoubleComplex.Diag n) (x : D.C j.1.1 j.1.2) (hne : pp + 1 ≠ j.1.1) :
    DoubleComplex.dTot D n
        (Pi.single (M := fun i : DoubleComplex.Diag n => D.C i.1.1 i.1.2) j x)
        ⟨(pp + 1, q), h⟩
      = D.dH pp q (Pi.single (M := fun i : DoubleComplex.Diag n => D.C i.1.1 i.1.2)
          j x ⟨(pp, q), by omega⟩) := by
  match q, h with
  | 0, h => exact DoubleComplex.dTot_apply_succ_zero h _
  | q' + 1, h =>
    rw [DoubleComplex.dTot_apply_succ_succ]
    refine add_eq_left.mpr ?_
    rw [Pi.single_eq_of_ne (fun heq => hne (congrArg (fun i => i.1.1) heq)), map_zero, smul_zero]

end Generic

section Edge

variable {R : Type u} [CommRing R] {V' Z : Scheme.{u}}
variable (p : V' ⟶ Z) (πZ : Z ⟶ Spec (CommRingCat.of R))
variable (K : Scheme.OrderedAffineCover Z) (K' : Scheme.OrderedAffineCover V')

local notation "DL" => LerayDoubleComplex p πZ K K'

def eK' (n : ℕ) :
    (OModulePresheaf.unit (p ≫ πZ)).cochain K' n →ₗ[R] DoubleComplex.Tot (DL) n :=
  (LinearMap.single R (fun i : DoubleComplex.Diag n => (DL).C i.1.1 i.1.2)
    ⟨(0, n), Nat.zero_add n⟩).comp (biAug p πZ K K' n)

theorem eK'_apply_zero {n : ℕ} (h : 0 + n = n) (y : (OModulePresheaf.unit (p ≫ πZ)).cochain K' n) :
    eK' p πZ K K' n y ⟨(0, n), h⟩ = biAug p πZ K K' n y :=
  Pi.single_eq_same (M := fun i : DoubleComplex.Diag n => (DL).C i.1.1 i.1.2) _ _

theorem eK'_apply_pos {n p' q : ℕ} (h : p' + 1 + q = n)
    (y : (OModulePresheaf.unit (p ≫ πZ)).cochain K' n) :
    eK' p πZ K K' n y ⟨(p' + 1, q), h⟩ = 0 := by
  show Pi.single (M := fun i : DoubleComplex.Diag n => (DL).C i.1.1 i.1.2)
    ⟨(0, n), Nat.zero_add n⟩ (biAug p πZ K K' n y) ⟨(p' + 1, q), h⟩ = 0
  exact Pi.single_eq_of_ne
    (fun heq => by simp only [Subtype.mk.injEq, Prod.mk.injEq] at heq; omega) _

end Edge

section Main

variable {R : Type u} [CommRing R] {V' Z : Scheme.{u}}
variable (p : V' ⟶ Z) (πZ : Z ⟶ Spec (CommRingCat.of R)) [IsSeparated πZ] [IsSeparated (p ≫ πZ)]
variable (K : Scheme.OrderedAffineCover Z) (K' : Scheme.OrderedAffineCover V')

local notation "DL" => LerayDoubleComplex p πZ K K'

theorem dH_biAug_eq_zero (b : ℕ) (y : (OModulePresheaf.unit (p ≫ πZ)).cochain K' b) :
    (DL).dH 0 b (biAug p πZ K K' b y) = 0 :=
  LinearMap.mem_ker.mp (((rows_exact p πZ K K').2.1 b).ge ⟨y, rfl⟩)

theorem eK'_chain (n : ℕ) :
    DoubleComplex.dTot (DL) n ∘ₗ eK' p πZ K K' n
      = eK' p πZ K K' (n + 1) ∘ₗ (OModulePresheaf.unit (p ≫ πZ)).d K' n := by
  refine LinearMap.ext fun y => funext fun ⟨⟨pp, q⟩, h⟩ => ?_
  show DoubleComplex.dTot (DL) n (eK' p πZ K K' n y) ⟨(pp, q), h⟩
    = eK' p πZ K K' (n + 1) ((OModulePresheaf.unit (p ≫ πZ)).d K' n y) ⟨(pp, q), h⟩
  match pp, q, h with
  | 0, q' + 1, h =>
    obtain rfl : q' = n := by omega
    rw [DoubleComplex.dTot_apply_zero_succ, eK'_apply_zero, eK'_apply_zero]
    exact LinearMap.congr_fun (leray_dV_comp_biAug p πZ K K' q') y
  | p' + 1, 0, h =>
    obtain rfl : p' = n := by omega
    rw [DoubleComplex.dTot_apply_succ_zero, eK'_apply_pos]
    rcases p' with _ | p''
    · rw [eK'_apply_zero]
      exact dH_biAug_eq_zero p πZ K K' 0 y
    · rw [eK'_apply_pos, map_zero]
  | p' + 1, q' + 1, h =>
    rw [DoubleComplex.dTot_apply_succ_succ, eK'_apply_pos, eK'_apply_pos, map_zero, smul_zero, add_zero]
    rcases p' with _ | p''
    · obtain rfl : q' + 1 = n := by omega
      rw [eK'_apply_zero]
      exact dH_biAug_eq_zero p πZ K K' (q' + 1) y
    · rw [eK'_apply_pos, map_zero]

theorem stair_surj (n : ℕ)
    (c : DoubleComplex.Tot (DL) (n + 1)) (hc : DoubleComplex.dTot (DL) (n + 1) c = 0) :
    ∃ (y : (OModulePresheaf.unit (p ≫ πZ)).cochain K' (n + 1)) (bb : DoubleComplex.Tot (DL) n),
      (OModulePresheaf.unit (p ≫ πZ)).d K' (n + 1) y = 0 ∧
      c = eK' p πZ K K' (n + 1) y + DoubleComplex.dTot (DL) n bb := by
  suffices H : ∀ P, ∀ c : DoubleComplex.Tot (DL) (n + 1),
      DoubleComplex.dTot (DL) (n + 1) c = 0 →
      (∀ pp q h, P < pp → c ⟨(pp, q), h⟩ = 0) →
      ∃ y bb, (OModulePresheaf.unit (p ≫ πZ)).d K' (n + 1) y = 0 ∧
        c = eK' p πZ K K' (n + 1) y + DoubleComplex.dTot (DL) n bb from
    H (n + 1) c hc fun pp q hpq hp => absurd hpq (by omega)
  intro P
  induction P with
  | zero =>
    intro c hc htop
    have hdH : (DL).dH 0 (n + 1) (c ⟨(0, n + 1), by omega⟩) = 0 := by
      have h1 := congrFun hc ⟨(1, n + 1), by omega⟩
      rwa [Pi.zero_apply, DoubleComplex.dTot_apply_succ_succ,
        htop 1 n (by omega) one_pos, map_zero, smul_zero, add_zero] at h1
    obtain ⟨y, hy⟩ := ((rows_exact p πZ K K').2.1 (n + 1)).le (LinearMap.mem_ker.mpr hdH)
    have hdy : (OModulePresheaf.unit (p ≫ πZ)).d K' (n + 1) y = 0 := by
      have hcomm : (DL).dV 0 (n + 1) (biAug p πZ K K' (n + 1) y)
          = biAug p πZ K K' (n + 2) ((OModulePresheaf.unit (p ≫ πZ)).d K' (n + 1) y) :=
        LinearMap.congr_fun (leray_dV_comp_biAug p πZ K K' (n + 1)) y
      refine (rows_exact p πZ K K').2.2 (n + 2) ?_
      rw [map_zero, ← hcomm, hy]
      have h0 := congrFun hc ⟨(0, n + 2), by omega⟩
      rwa [Pi.zero_apply, DoubleComplex.dTot_apply_zero_succ] at h0
    refine ⟨y, 0, hdy, funext fun ⟨⟨pp, q⟩, hpq⟩ => ?_⟩
    simp only [Pi.add_apply, map_zero, Pi.zero_apply, add_zero]
    match pp, hpq with
    | 0, hpq =>
      obtain rfl : q = n + 1 := by omega
      rw [eK'_apply_zero, hy]
    | p' + 1, hpq =>
      rw [htop (p' + 1) q hpq (Nat.succ_pos _), eK'_apply_pos]
  | succ P ih =>
    intro c hc htop
    by_cases hPn : P + 1 ≤ n + 1
    · have hdH : ∀ Q (hQ : P + 1 + Q = n + 1),
          (DL).dH (P + 1) Q (c ⟨(P + 1, Q), hQ⟩) = 0 :=
        fun Q hQ => by
          have h1 : DoubleComplex.dTot (DL) (n + 1) c ⟨(P + 2, Q), by omega⟩ = 0 := congrFun hc _
          match Q, hQ, h1 with
          | 0, hQ, h1 => rwa [DoubleComplex.dTot_apply_succ_zero] at h1
          | m + 1, hQ, h1 =>
            rwa [DoubleComplex.dTot_apply_succ_succ,
              htop (P + 2) m (by omega) (by omega), map_zero, smul_zero, add_zero] at h1
      obtain ⟨bτ, hbτ⟩ := (rows_exact p πZ K K').1 P (n - P)
        (LinearMap.mem_ker.mpr (hdH (n - P) (by omega)))
      set b' : DoubleComplex.Tot (DL) n :=
        Pi.single ⟨(P, n - P), by omega⟩ bτ
      have hb'ne : ∀ pp q h, (pp, q) ≠ (P, n - P) → b' ⟨(pp, q), h⟩ = 0 := fun pp q h hne =>
        Pi.single_eq_of_ne (fun heq => hne (by simp only [Subtype.mk.injEq] at heq; exact heq)) _
      have hdHb' : ∀ Q (hQ : P + 1 + Q = n + 1),
          DoubleComplex.dTot (DL) n b' ⟨(P + 1, Q), hQ⟩ = c ⟨(P + 1, Q), hQ⟩ := fun Q hQ => by
        obtain rfl : Q = n - P := by omega
        rw [show b' = _ from rfl,
          dTot_single_apply_succ hQ _ _ (by simp), Pi.single_eq_same]
        exact hbτ
      set c' := c - DoubleComplex.dTot (DL) n b'
      have hc' : DoubleComplex.dTot (DL) (n + 1) c' = 0 := by
        simp only [c', map_sub, hc, zero_sub, neg_eq_zero]
        exact LinearMap.congr_fun (DoubleComplex.dTot_comp_dTot (DL) n) b'
      have htop' : ∀ pp q h, P < pp → c' ⟨(pp, q), h⟩ = 0 := by
        intro pp q hpq hp
        simp only [c', Pi.sub_apply, sub_eq_zero]
        rcases (Nat.lt_iff_add_one_le.mp hp).eq_or_lt with heq | hlt
        · exact heq ▸ (hdHb' q (heq ▸ hpq)).symm
        · rw [htop pp q hpq (by omega)]
          match pp, q, hpq with
          | p' + 1, 0, _ =>
            rw [DoubleComplex.dTot_apply_succ_zero,
              hb'ne p' 0 (by omega) (by intro heq; injection heq; omega), map_zero]
          | p' + 1, q' + 1, _ =>
            rw [DoubleComplex.dTot_apply_succ_succ,
              hb'ne p' (q'+1) (by omega) (by intro heq; injection heq; omega),
              hb'ne (p'+1) q' (by omega) (by intro heq; injection heq; omega),
              map_zero, map_zero, smul_zero, add_zero]
      obtain ⟨y, b₀, hdy, hceq'⟩ := ih c' hc' htop'
      exact ⟨y, b₀ + b', hdy, by rw [map_add, ← add_assoc, ← hceq']; simp only [c', sub_add_cancel]⟩
    · exact ih c hc fun pp q hpq hp => htop pp q hpq (lt_of_le_of_lt (by omega) hp)

theorem stair_inj (n : ℕ) (y : (OModulePresheaf.unit (p ≫ πZ)).cochain K' (n + 1))
    (bb : DoubleComplex.Tot (DL) n)
    (hb : eK' p πZ K K' (n + 1) y = DoubleComplex.dTot (DL) n bb) :
    ∃ y', y = (OModulePresheaf.unit (p ≫ πZ)).d K' n y' := by
  suffices H : ∀ P, ∀ bb : DoubleComplex.Tot (DL) n,
      eK' p πZ K K' (n + 1) y = DoubleComplex.dTot (DL) n bb →
      (∀ pp q h, P < pp → bb ⟨(pp, q), h⟩ = 0) →
      ∃ y', y = (OModulePresheaf.unit (p ≫ πZ)).d K' n y' from
    H n bb hb fun pp q hpq hp => absurd hpq (by omega)
  intro P
  induction P with
  | zero =>
    intro bb hb htop
    have hdH : (DL).dH 0 n (bb ⟨(0, n), by omega⟩) = 0 := by
      have h1 := congrFun hb ⟨(1, n), by omega⟩
      rcases n with _ | n'
      · rwa [eK'_apply_pos, DoubleComplex.dTot_apply_succ_zero, eq_comm] at h1
      · rwa [eK'_apply_pos, DoubleComplex.dTot_apply_succ_succ,
          htop 1 n' (by omega) one_pos, map_zero, smul_zero, add_zero, eq_comm] at h1
    obtain ⟨w, hw⟩ := ((rows_exact p πZ K K').2.1 n).le (LinearMap.mem_ker.mpr hdH)
    refine ⟨w, (rows_exact p πZ K K').2.2 (n + 1) ?_⟩
    have h0 := congrFun hb ⟨(0, n + 1), by omega⟩
    rw [eK'_apply_zero, DoubleComplex.dTot_apply_zero_succ] at h0
    have hcomm : (DL).dV 0 n (biAug p πZ K K' n w)
        = biAug p πZ K K' (n + 1) ((OModulePresheaf.unit (p ≫ πZ)).d K' n w) :=
      LinearMap.congr_fun (leray_dV_comp_biAug p πZ K K' n) w
    rw [← hcomm, hw]
    exact h0
  | succ P ih =>
    intro bb hb htop
    by_cases hPn : P + 1 ≤ n
    · rcases n with _ | n'
      · omega
      have hdH : ∀ Q (hQ : P + 1 + Q = n' + 1),
          (DL).dH (P + 1) Q (bb ⟨(P + 1, Q), hQ⟩) = 0 := fun Q hQ => by
        have h1 : DoubleComplex.dTot (DL) (n' + 1) bb ⟨(P + 2, Q), by omega⟩ = 0 := by
          rw [← congrFun hb _, eK'_apply_pos]
        match Q, hQ, h1 with
        | 0, hQ, h1 => rwa [DoubleComplex.dTot_apply_succ_zero] at h1
        | m + 1, hQ, h1 =>
          rwa [DoubleComplex.dTot_apply_succ_succ,
            htop (P + 2) m (by omega) (by omega), map_zero, smul_zero, add_zero] at h1
      obtain ⟨bτ, hbτ⟩ := (rows_exact p πZ K K').1 P (n' - P)
        (LinearMap.mem_ker.mpr (hdH (n' - P) (by omega)))
      set b'' : DoubleComplex.Tot (DL) n' :=
        Pi.single ⟨(P, n' - P), by omega⟩ bτ
      have hb''ne : ∀ pp q h, (pp, q) ≠ (P, n' - P) → b'' ⟨(pp, q), h⟩ = 0 := fun pp q h hne =>
        Pi.single_eq_of_ne (fun heq => hne (by simp only [Subtype.mk.injEq] at heq; exact heq)) _
      have hdHb'' : ∀ Q (hQ : P + 1 + Q = n' + 1),
          DoubleComplex.dTot (DL) n' b'' ⟨(P + 1, Q), hQ⟩ = bb ⟨(P + 1, Q), hQ⟩ := fun Q hQ => by
        obtain rfl : Q = n' - P := by omega
        rw [show b'' = _ from rfl,
          dTot_single_apply_succ hQ _ _ (by simp), Pi.single_eq_same]
        exact hbτ
      refine ih (bb - DoubleComplex.dTot (DL) n' b'') ?_ ?_
      · rw [map_sub, ← LinearMap.comp_apply, DoubleComplex.dTot_comp_dTot,
          LinearMap.zero_apply, sub_zero, hb]
      · intro pp q hpq hp
        simp only [Pi.sub_apply, sub_eq_zero]
        rcases (Nat.lt_iff_add_one_le.mp hp).eq_or_lt with heq | hlt
        · exact heq ▸ (hdHb'' q (heq ▸ hpq)).symm
        · rw [htop pp q hpq (by omega)]
          match pp, q, hpq with
          | p' + 1, 0, _ =>
            rw [DoubleComplex.dTot_apply_succ_zero,
              hb''ne p' 0 (by omega) (by intro heq; injection heq; omega), map_zero]
          | p' + 1, q' + 1, _ =>
            rw [DoubleComplex.dTot_apply_succ_succ,
              hb''ne p' (q'+1) (by omega) (by intro heq; injection heq; omega),
              hb''ne (p'+1) q' (by omega) (by intro heq; injection heq; omega),
              map_zero, map_zero, smul_zero, add_zero]
    · exact ih bb hb fun pp q hpq hp => htop pp q hpq (lt_of_le_of_lt (by omega) hp)

def CechToTotalCohomologySucc (n : ℕ) :
    (OModulePresheaf.unit (p ≫ πZ)).HSucc K' n →ₗ[R] DoubleComplex.TotalComplexCohomology (DL) (n + 1) :=
  Submodule.mapQ _ _
    ((eK' p πZ K K' (n + 1)).restrict fun y hy => LinearMap.mem_ker.mpr <| by
      have hy' : (OModulePresheaf.unit (p ≫ πZ)).d K' (n + 1) y = 0 := LinearMap.mem_ker.mp hy
      have hch := LinearMap.congr_fun (eK'_chain p πZ K K' (n + 1)) y
      rw [LinearMap.comp_apply, LinearMap.comp_apply, hy', map_zero] at hch
      exact hch)
    (by
      rintro x ⟨y', hy'⟩
      refine ⟨eK' p πZ K K' n y', ?_⟩
      have hch := LinearMap.congr_fun (eK'_chain p πZ K K' n) y'
      rw [LinearMap.comp_apply, LinearMap.comp_apply] at hch
      exact hch.trans (congrArg _ hy'))

def HTotSuccEquiv (n : ℕ) :
    DoubleComplex.TotalComplexCohomology (DL) (n + 1) ≃ₗ[R] (OModulePresheaf.unit (p ≫ πZ)).HSucc K' n :=
  (LinearEquiv.ofBijective (CechToTotalCohomologySucc p πZ K K' n)
    ⟨by
      rw [injective_iff_map_eq_zero]
      intro x hmap
      obtain ⟨⟨y, hy⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      simp only [CechToTotalCohomologySucc, Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero] at hmap
      obtain ⟨bb, hbb⟩ := hmap
      obtain ⟨y', hy'⟩ := stair_inj p πZ K K' n y bb hbb.symm
      exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨y', hy'.symm⟩,
     fun x => by
      obtain ⟨⟨c, hc⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      obtain ⟨y, bb, hdy, hceq⟩ := stair_surj p πZ K K' n c (LinearMap.mem_ker.mp hc)
      refine ⟨Submodule.Quotient.mk ⟨y, LinearMap.mem_ker.mpr hdy⟩, ?_⟩
      simp only [CechToTotalCohomologySucc, Submodule.mapQ_apply, Submodule.Quotient.eq]
      exact ⟨-bb, by
        show DoubleComplex.dTot (DL) n (-bb) = eK' p πZ K K' (n + 1) y - c
        rw [map_neg, hceq, sub_add_eq_sub_sub, sub_self, zero_sub]⟩⟩).symm

def HTotZeroEquiv :
    DoubleComplex.TotalComplexCohomology (DL) 0 ≃ₗ[R] (OModulePresheaf.unit (p ≫ πZ)).H0 K' :=
  (Submodule.quotEquivOfEqBot _ rfl).trans
    (LinearEquiv.ofBijective
      (((eK' p πZ K K' 0).comp
        (LinearMap.ker ((OModulePresheaf.unit (p ≫ πZ)).d K' 0)).subtype).codRestrict
        (LinearMap.ker (DoubleComplex.dTot (DL) 0))
        fun y => LinearMap.mem_ker.mpr <| by
          have hch := LinearMap.congr_fun (eK'_chain p πZ K K' 0) y.1
          rw [LinearMap.comp_apply, LinearMap.comp_apply] at hch
          exact hch.trans ((congrArg _ (LinearMap.mem_ker.mp y.2)).trans (map_zero _)))
      ⟨fun y₁ y₂ hy => Subtype.ext ((rows_exact p πZ K K').2.2 0
          ((eK'_apply_zero p πZ K K' (Nat.zero_add 0) y₁.1).symm.trans
            ((congrFun (Subtype.ext_iff.mp hy) ⟨(0,0), Nat.zero_add 0⟩).trans
              (eK'_apply_zero p πZ K K' (Nat.zero_add 0) y₂.1)))),
       fun ⟨c, hc⟩ => by
          have hdH : (DL).dH 0 0 (c ⟨(0,0), Nat.zero_add 0⟩) = 0 := by
            have h1 := congrFun (LinearMap.mem_ker.mp hc) ⟨(1, 0), rfl⟩
            rwa [Pi.zero_apply, DoubleComplex.dTot_apply_succ_zero] at h1
          obtain ⟨y, hy⟩ := ((rows_exact p πZ K K').2.1 0).le (LinearMap.mem_ker.mpr hdH)
          have hdy : (OModulePresheaf.unit (p ≫ πZ)).d K' 0 y = 0 := by
            have hcomm : (DL).dV 0 0 (biAug p πZ K K' 0 y)
                = biAug p πZ K K' 1 ((OModulePresheaf.unit (p ≫ πZ)).d K' 0 y) :=
              LinearMap.congr_fun (leray_dV_comp_biAug p πZ K K' 0) y
            refine (rows_exact p πZ K K').2.2 1 ?_
            rw [map_zero, ← hcomm, hy]
            have h0 := congrFun (LinearMap.mem_ker.mp hc) ⟨(0, 1), rfl⟩
            rwa [Pi.zero_apply, DoubleComplex.dTot_apply_zero_succ] at h0
          refine ⟨⟨y, LinearMap.mem_ker.mpr hdy⟩, Subtype.ext (funext fun ⟨⟨pp,q⟩,hpq⟩ => ?_)⟩
          obtain ⟨rfl, rfl⟩ : pp = 0 ∧ q = 0 := by omega
          exact (eK'_apply_zero p πZ K K' (Nat.zero_add 0) y).trans hy⟩).symm

end Main

end AlgebraicGeometry.OModulePresheaf.Leray.Stair

end

end

open _root_.AlgebraicGeometry.OModulePresheaf.Leray _root_.FermatProofs.S_AlgebraicGeometry_OModulePresheaf_Leray_nonempty_HTot_equiv.AlgebraicGeometry.OModulePresheaf.Leray in

theorem solution
    {R : Type u} [CommRing R] {V' Z : Scheme.{u}} (p : V' ⟶ Z) (πZ : Z ⟶ Spec (.of R))
    [IsSeparated πZ] [IsSeparated (p ≫ πZ)] (K : Z.OrderedAffineCover) (K' : V'.OrderedAffineCover) :
    Nonempty (DoubleComplex.TotalComplexCohomology (OModulePresheaf.Leray.LerayDoubleComplex p πZ K K') 0
        ≃ₗ[R] (OModulePresheaf.unit (p ≫ πZ)).H0 K') ∧
      ∀ n : ℕ, Nonempty (DoubleComplex.TotalComplexCohomology (OModulePresheaf.Leray.LerayDoubleComplex p πZ K K') (n + 1)
        ≃ₗ[R] (OModulePresheaf.unit (p ≫ πZ)).HSucc K' n) :=
  ⟨⟨Stair.HTotZeroEquiv p πZ K K'⟩, fun n => ⟨Stair.HTotSuccEquiv p πZ K K' n⟩⟩
end S_AlgebraicGeometry_OModulePresheaf_Leray_nonempty_HTot_equiv
end FermatProofs
end
section

universe u

open CategoryTheory AlgebraicGeometry

theorem AlgebraicGeometry.OModulePresheaf.Leray.nonempty_HTot_lerayDoubleComplex_equiv
    {R : Type u} [CommRing R] {V' Z : Scheme.{u}} (p : V' ⟶ Z) (πZ : Z ⟶ Spec (.of R))
    [IsSeparated πZ] [IsSeparated (p ≫ πZ)] (K : Z.OrderedAffineCover) (K' : V'.OrderedAffineCover) :
    Nonempty (DoubleComplex.TotalComplexCohomology (OModulePresheaf.Leray.LerayDoubleComplex p πZ K K') 0
        ≃ₗ[R] (OModulePresheaf.unit (p ≫ πZ)).H0 K') ∧
      ∀ n : ℕ, Nonempty (DoubleComplex.TotalComplexCohomology (OModulePresheaf.Leray.LerayDoubleComplex p πZ K K') (n + 1)
        ≃ₗ[R] (OModulePresheaf.unit (p ≫ πZ)).HSucc K' n) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_OModulePresheaf_Leray_nonempty_HTot_equiv.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_OModulePresheaf_Leray_nonempty_E2I_equiv

set_option autoImplicit false

universe u

p2m_open "CategoryTheory AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_OModulePresheaf_Leray_nonempty_E2I_equiv.AlgebraicGeometry TopologicalSpace Opposite"

noncomputable section

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "Spec Scheme OModulePresheaf.Leray.LerayDoubleComplex OModulePresheaf.Leray.relHPresheaf Scheme.OrderedAffineCover OModulePresheaf OModulePresheaf.d_apply Scheme.OrderedAffineCoverOf Scheme.OrderedAffineCoverOf.moduleSections"
namespace OModulePresheaf
p2m_export "AlgebraicGeometry.OModulePresheaf" "Leray.LerayDoubleComplex Leray.relHPresheaf cochain d d_apply H0 HSucc mk moduleSections"
namespace Leray
p2m_export "AlgebraicGeometry.OModulePresheaf.Leray" "LerayDoubleComplex dV horizontalDiff_apply_face relAltCechDifferential relAltCechCoboundaries relAltH relResKer relHPresheaf bicomplexTermUncurry verticalDiff_uncurry"
p2m_open "AlgebraicGeometry.OModulePresheaf.Leray AlgebraicGeometry.OModulePresheaf AlgebraicGeometry"

variable {R : Type u} [CommRing R] {V' Z : Scheme.{u}}
variable (p : V' ⟶ Z) (πZ : Z ⟶ Spec (CommRingCat.of R))
variable (K : Scheme.OrderedAffineCover Z) (K' : Scheme.OrderedAffineCover V')

local notation "D" => LerayDoubleComplex p πZ K K'

def kerVerticalDiffEquiv (a b : ℕ) :
    letI := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ)
    LinearMap.ker ((D).dV a b) ≃ₗ[R] ∀ σ : K.Idx a, LinearMap.ker (relAltCechDifferential p πZ K' (K.inter σ) b) :=
  letI := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ)
  { toFun := fun x σ => ⟨bicomplexTermUncurry p πZ K K' a b x.1 σ, by
      rw [LinearMap.mem_ker, ← verticalDiff_uncurry p πZ K K' a b x.1 σ]
      have hx : (D).dV a b x.1 = 0 := LinearMap.mem_ker.mp x.2
      exact congrFun (congrArg (bicomplexTermUncurry p πZ K K' a (b + 1)) hx) σ ▸
        congrFun (map_zero (bicomplexTermUncurry p πZ K K' a (b + 1))) σ⟩
    invFun := fun y => ⟨(bicomplexTermUncurry p πZ K K' a b).symm (fun σ => (y σ).1), by
      refine LinearMap.mem_ker.mpr ((bicomplexTermUncurry p πZ K K' a (b + 1)).injective (funext fun σ => ?_))
      have h := verticalDiff_uncurry p πZ K K' a b ((bicomplexTermUncurry p πZ K K' a b).symm (fun σ' => (y σ').1)) σ
      rw [(bicomplexTermUncurry p πZ K K' a b).apply_symm_apply] at h
      exact (h.trans (LinearMap.mem_ker.mp (y σ).2)).trans
        (congrFun (map_zero (bicomplexTermUncurry p πZ K K' a (b + 1))) σ).symm⟩
    map_add' := fun x y => by funext σ; rfl
    map_smul' := fun r x => by funext σ; rfl
    left_inv := fun x => Subtype.ext ((bicomplexTermUncurry p πZ K K' a b).symm_apply_apply x.1)
    right_inv := fun y => funext fun σ => Subtype.ext (congrFun ((bicomplexTermUncurry p πZ K K' a b).apply_symm_apply _) σ) }

theorem kerVerticalDiffEquiv_apply_coe (a b : ℕ) (z : LinearMap.ker ((D).dV a b)) (σ : K.Idx a) :
    letI := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ)
    (kerVerticalDiffEquiv p πZ K K' a b z σ).1 = bicomplexTermUncurry p πZ K K' a b z.1 σ := rfl

theorem colB_eq_pi (a b : ℕ) :
    letI := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ)
    (DoubleComplex.colB (D) a b).map (kerVerticalDiffEquiv p πZ K K' a b).toLinearMap
      = Submodule.pi Set.univ (fun σ => relAltCechCoboundaries p πZ K' (K.inter σ) b) := by
  letI := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ)
  rcases b with _ | b'
  · refine (Submodule.map_bot _).trans (Eq.symm ((Submodule.eq_bot_iff _).mpr fun y hy => ?_))
    exact funext fun σ => (Submodule.mem_bot R).mp (hy σ (Set.mem_univ σ))
  · ext y
    simp only [Submodule.mem_map, DoubleComplex.colB, Submodule.mem_comap, Submodule.coe_subtype,
      LinearMap.mem_range, Submodule.mem_pi, Set.mem_univ, true_implies, relAltCechCoboundaries, LinearEquiv.coe_toLinearMap]
    have hptw : ∀ (z : LinearMap.ker ((D).dV a (b' + 1))), kerVerticalDiffEquiv p πZ K K' a (b' + 1) z = y →
        ∀ σ, bicomplexTermUncurry p πZ K K' a (b' + 1) z.1 σ = (y σ).1 :=
      fun z hzy σ => (kerVerticalDiffEquiv_apply_coe p πZ K K' a (b' + 1) z σ).symm.trans (congrArg (fun f => (f σ).1) hzy)
    constructor
    · rintro ⟨z, ⟨w, hw⟩, hzy⟩ σ
      refine ⟨bicomplexTermUncurry p πZ K K' a b' w σ, ?_⟩
      have h := verticalDiff_uncurry p πZ K K' a b' w σ
      exact h.symm.trans (hw ▸ hptw z hzy σ)
    · intro hy
      refine ⟨(kerVerticalDiffEquiv p πZ K K' a (b' + 1)).symm y, ?_, (kerVerticalDiffEquiv p πZ K K' a (b' + 1)).apply_symm_apply y⟩
      choose v hv using hy
      refine ⟨(bicomplexTermUncurry p πZ K K' a b').symm v,
        (bicomplexTermUncurry p πZ K K' a (b' + 1)).injective (funext fun σ => ?_)⟩
      have h := verticalDiff_uncurry p πZ K K' a b' ((bicomplexTermUncurry p πZ K K' a b').symm v) σ
      rw [(bicomplexTermUncurry p πZ K K' a b').apply_symm_apply] at h
      exact (h.trans (hv σ)).trans (hptw _ ((kerVerticalDiffEquiv p πZ K K' a (b' + 1)).apply_symm_apply y) σ).symm

def columnCohomologyEquivCochain (a b : ℕ) :
    DoubleComplex.colH (D) a b ≃ₗ[R] (relHPresheaf p πZ K' b).cochain K a :=
  letI := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ)
  (Submodule.Quotient.equiv _ _ (kerVerticalDiffEquiv p πZ K K' a b) (colB_eq_pi p πZ K K' a b)).trans
    (Submodule.quotientPi (fun σ => relAltCechCoboundaries p πZ K' (K.inter σ) b))

theorem columnCohomologyEquivCochain_mk (a b : ℕ) (x : LinearMap.ker ((D).dV a b)) (σ : K.Idx a) :
    letI := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ)
    columnCohomologyEquivCochain p πZ K K' a b (Submodule.Quotient.mk x) σ = Submodule.Quotient.mk (kerVerticalDiffEquiv p πZ K K' a b x σ) :=
  rfl

theorem columnCohomologyEquivCochain_comp_diff (a b : ℕ) :
    (columnCohomologyEquivCochain p πZ K K' (a + 1) b).toLinearMap ∘ₗ DoubleComplex.columnCohomologyDiff (D) a b
      = (relHPresheaf p πZ K' b).d K a ∘ₗ (columnCohomologyEquivCochain p πZ K K' a b).toLinearMap := by
  letI := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ)
  refine LinearMap.ext fun z => z.inductionOn' fun x => funext fun σ => ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, OModulePresheaf.d_apply]
  refine (congrArg (Submodule.mkQ (relAltCechCoboundaries p πZ K' (K.inter σ) b))
      (Subtype.ext (a2 := (∑ j : Fin (a + 2), ((-1 : ℤ) ^ (j : ℕ)) •
        relResKer p πZ K' (K.inter_le_inter_face σ j) b (kerVerticalDiffEquiv p πZ K K' a b x (K.face σ j))))
        (funext fun τ => ?_))).trans ?_
  · simp only [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
    exact (horizontalDiff_apply_face p πZ K K' a b x.1 (σ, τ)).trans (Finset.sum_congr rfl fun j _ => rfl)
  · exact (map_sum (Submodule.mkQ _) _ Finset.univ).trans
      (Finset.sum_congr rfl fun j _ => map_zsmul (Submodule.mkQ _) _ _)

def kerColumnHomologyEquiv (a b : ℕ) :
    LinearMap.ker (DoubleComplex.columnCohomologyDiff (D) a b) ≃ₗ[R] LinearMap.ker ((relHPresheaf p πZ K' b).d K a) :=
  have hI : ∀ x, columnCohomologyEquivCochain p πZ K K' (a + 1) b (DoubleComplex.columnCohomologyDiff (D) a b x)
      = (relHPresheaf p πZ K' b).d K a (columnCohomologyEquivCochain p πZ K K' a b x) :=
    fun x => LinearMap.congr_fun (columnCohomologyEquivCochain_comp_diff p πZ K K' a b) x
  LinearEquiv.ofLinear
    ((columnCohomologyEquivCochain p πZ K K' a b).toLinearMap.restrict fun x hx =>
      LinearMap.mem_ker.mpr <| (hI x).symm.trans <| (congrArg _ (LinearMap.mem_ker.mp hx)).trans ((columnCohomologyEquivCochain p πZ K K' (a + 1) b).map_zero))
    ((columnCohomologyEquivCochain p πZ K K' a b).symm.toLinearMap.restrict fun y hy =>
      LinearMap.mem_ker.mpr <| (columnCohomologyEquivCochain p πZ K K' (a + 1) b).injective <|
        (hI ((columnCohomologyEquivCochain p πZ K K' a b).symm y)).trans <|
          (congrArg _ (LinearEquiv.apply_symm_apply _ y)).trans ((LinearMap.mem_ker.mp hy).trans (columnCohomologyEquivCochain p πZ K K' (a + 1) b).map_zero.symm))
    (LinearMap.ext fun y => Subtype.ext ((columnCohomologyEquivCochain p πZ K K' a b).apply_symm_apply y.1))
    (LinearMap.ext fun x => Subtype.ext ((columnCohomologyEquivCochain p πZ K K' a b).symm_apply_apply x.1))

theorem kerColumnHomologyEquiv_apply_coe (a b : ℕ) (x : LinearMap.ker (DoubleComplex.columnCohomologyDiff (D) a b)) :
    (kerColumnHomologyEquiv p πZ K K' a b x).1 = columnCohomologyEquivCochain p πZ K K' a b x.1 := rfl

def SecondPageZeroEquivH0 (b : ℕ) : DoubleComplex.E₂I (D) 0 b ≃ₗ[R] (relHPresheaf p πZ K' b).H0 K :=
  (Submodule.quotEquivOfEqBot _ rfl).trans (kerColumnHomologyEquiv p πZ K K' 0 b)

theorem secondPage_boundaries_map_eq (a b : ℕ) :
    (DoubleComplex.FirstE2Boundaries (D) (a + 1) b).map (kerColumnHomologyEquiv p πZ K K' (a + 1) b).toLinearMap
      = (LinearMap.range ((relHPresheaf p πZ K' b).d K a)).comap
          (LinearMap.ker ((relHPresheaf p πZ K' b).d K (a + 1))).subtype := by
  have hI : ∀ a' x, columnCohomologyEquivCochain p πZ K K' (a' + 1) b (DoubleComplex.columnCohomologyDiff (D) a' b x)
      = (relHPresheaf p πZ K' b).d K a' (columnCohomologyEquivCochain p πZ K K' a' b x) :=
    fun a' x => LinearMap.congr_fun (columnCohomologyEquivCochain_comp_diff p πZ K K' a' b) x
  ext g
  simp only [Submodule.mem_map, DoubleComplex.FirstE2Boundaries, Submodule.mem_comap, Submodule.coe_subtype, LinearMap.mem_range,
    LinearEquiv.coe_toLinearMap]
  constructor
  · rintro ⟨z, ⟨y, hy⟩, rfl⟩
    refine ⟨columnCohomologyEquivCochain p πZ K K' a b y, ?_⟩
    rw [kerColumnHomologyEquiv_apply_coe, ← hI a y, hy]
  · rintro ⟨c, hc⟩
    refine ⟨⟨DoubleComplex.columnCohomologyDiff (D) a b ((columnCohomologyEquivCochain p πZ K K' a b).symm c), LinearMap.mem_ker.mpr ?_⟩, ?_, ?_⟩
    · apply (columnCohomologyEquivCochain p πZ K K' (a + 2) b).injective
      rw [hI (a + 1), hI a, LinearEquiv.apply_symm_apply, LinearEquiv.map_zero, hc]
      exact LinearMap.mem_ker.mp g.2
    · exact ⟨(columnCohomologyEquivCochain p πZ K K' a b).symm c, rfl⟩
    · apply Subtype.ext
      rw [kerColumnHomologyEquiv_apply_coe]
      show columnCohomologyEquivCochain p πZ K K' (a + 1) b (DoubleComplex.columnCohomologyDiff (D) a b ((columnCohomologyEquivCochain p πZ K K' a b).symm c)) = g.1
      rw [hI a, LinearEquiv.apply_symm_apply, hc]

def SecondPageSuccEquivHSucc (a b : ℕ) : DoubleComplex.E₂I (D) (a + 1) b ≃ₗ[R] (relHPresheaf p πZ K' b).HSucc K a :=
  Submodule.Quotient.equiv _ _ (kerColumnHomologyEquiv p πZ K K' (a + 1) b) (secondPage_boundaries_map_eq p πZ K K' a b)

end AlgebraicGeometry.OModulePresheaf.Leray

end

open _root_.AlgebraicGeometry.OModulePresheaf.Leray _root_.FermatProofs.S_AlgebraicGeometry_OModulePresheaf_Leray_nonempty_E2I_equiv.AlgebraicGeometry.OModulePresheaf.Leray in

theorem solution
    {R : Type u} [CommRing R] {V' Z : Scheme.{u}} (p : V' ⟶ Z) (πZ : Z ⟶ Spec (.of R))
    (K : Z.OrderedAffineCover) (K' : V'.OrderedAffineCover) :
    (∀ b : ℕ, Nonempty (DoubleComplex.E₂I (OModulePresheaf.Leray.LerayDoubleComplex p πZ K K') 0 b
        ≃ₗ[R] (OModulePresheaf.Leray.relHPresheaf p πZ K' b).H0 K)) ∧
      ∀ a b : ℕ, Nonempty (DoubleComplex.E₂I (OModulePresheaf.Leray.LerayDoubleComplex p πZ K K') (a + 1) b
        ≃ₗ[R] (OModulePresheaf.Leray.relHPresheaf p πZ K' b).HSucc K a) :=
  ⟨fun b => ⟨SecondPageZeroEquivH0 p πZ K K' b⟩, fun a b => ⟨SecondPageSuccEquivHSucc p πZ K K' a b⟩⟩
end S_AlgebraicGeometry_OModulePresheaf_Leray_nonempty_E2I_equiv
end FermatProofs
end
section

universe u

open CategoryTheory AlgebraicGeometry

theorem AlgebraicGeometry.OModulePresheaf.Leray.nonempty_secondPage_leray_equiv_relHPresheaf
    {R : Type u} [CommRing R] {V' Z : Scheme.{u}} (p : V' ⟶ Z) (πZ : Z ⟶ Spec (.of R))
    (K : Z.OrderedAffineCover) (K' : V'.OrderedAffineCover) :
    (∀ b : ℕ, Nonempty (DoubleComplex.E₂I (OModulePresheaf.Leray.LerayDoubleComplex p πZ K K') 0 b
        ≃ₗ[R] (OModulePresheaf.Leray.relHPresheaf p πZ K' b).H0 K)) ∧
      ∀ a b : ℕ, Nonempty (DoubleComplex.E₂I (OModulePresheaf.Leray.LerayDoubleComplex p πZ K K') (a + 1) b
        ≃ₗ[R] (OModulePresheaf.Leray.relHPresheaf p πZ K' b).HSucc K a) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_OModulePresheaf_Leray_nonempty_E2I_equiv.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_OModulePresheaf_cechFinite_unit_of_isIntegral_of_ih
attribute [-instance] ProjSpaceCech.GradedModule.H.module ProjSpaceCech.GradedModule.H.addCommGroup ProjSpaceCech.GradedModule.sec.instAdd ProjSpaceCech.GradedModule.sec.instNeg ProjSpaceCech.GradedModule.addCommGroup₂ ProjSpaceCech.GradedModule.Frac.setoid ProjSpaceCech.GradedModule.modR ProjSpaceCech.GradedModule.sec.instModule ProjSpaceCech.GradedModule.sec.instAddCommGroup ProjSpaceCech.GradedModule.sec.instZero ProjSpaceCech.GradedModule.Presentation.fJ ProjSpaceCech.GradedModule.sec.instSMul ProjSpaceCech.Twist.H.module ProjSpaceCech.Idx.instFintype ProjSpaceCech.Twist.H.addCommGroup ProjSpaceCech.Idx.instDecidableEq ProjSpaceCech.Twist.Mon.instDecidableEq ProjSpaceCech.Twist.cochain.instAddCommGroup ProjSpaceCech.Twist.cochain.instModule AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero
attribute [-simp] ProjSpaceCech.GradedModule.mk.injEq ProjSpaceCech.GradedModule.mk.sizeOf_spec ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec ProjSpaceCech.GradedModule.Presentation.mk.injEq ProjSpaceCech.GradedModule.Frac.mk.injEq ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.shift_toLinearMap ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.prod_obj AlgebraicGeometry.OModulePresheaf.restrOpen_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq AlgebraicGeometry.OModulePresheaf.pushforward_obj AlgebraicGeometry.OModulePresheaf.im_obj AlgebraicGeometry.OModulePresheaf.pow_obj AlgebraicGeometry.OModulePresheaf.fstHom_app AlgebraicGeometry.OModulePresheaf.ker_obj AlgebraicGeometry.OModulePresheaf.coker_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U AlgebraicGeometry.OModulePresheaf.sndHom_app

set_option autoImplicit false

universe u

p2m_open "CategoryTheory AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_OModulePresheaf_cechFinite_unit_of_isIntegral_of_ih.AlgebraicGeometry TopologicalSpace Opposite"

attribute [local instance] MvPolynomial.gradedAlgebra

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "IsProper Spec IsIntegral Scheme IsSeparated Scheme.OrderedAffineCover OModulePresheaf OModulePresheaf.cechFinite_iff OModulePresheaf.unit ProjSpace.stdCoverPullback ChowDatum ChowDatumProj ChowDatum.nonempty ChowDatumProj.nonempty_of OModulePresheaf.cechFinite_of_affSES_left"
namespace OModulePresheaf
p2m_export "AlgebraicGeometry.OModulePresheaf" "CechFinite cechFinite_iff IsCoherent IsQuasicoherent SupportedIn unit cechFinite_unit_of_isClosedImmersion_proj cechFinite_of_affSES_left"
namespace Leray
p2m_export "AlgebraicGeometry.OModulePresheaf.Leray" "LerayDoubleComplex relHPresheaf nonempty_HTot_lerayDoubleComplex_equiv nonempty_secondPage_leray_equiv_relHPresheaf isCoherent_relHPresheaf_chow isQuasicoherent_relHPresheaf_chow supportedIn_relHPresheaf_chow exists_chowSES"
p2m_open "AlgebraicGeometry.OModulePresheaf.Leray AlgebraicGeometry.OModulePresheaf AlgebraicGeometry"

variable {R : Type u} [CommRing R] [IsNoetherianRing R] {Z : Scheme.{u}}
variable (πZ : Z ⟶ Spec (.of R)) [IsProper πZ] [IsIntegral Z]

theorem chowCompl_lt_top (D : ChowDatumProj πZ) :
    (⟨(D.U : Set Z)ᶜ, D.U.isOpen.isClosed_compl⟩ : Closeds Z) < ⊤ := by
  rw [lt_top_iff_ne_top]
  intro h
  have hU : (D.U : Set Z) = ∅ := by
    have := congrArg (fun C : Closeds Z => (C : Set Z)) h
    simp only [Closeds.coe_top] at this
    exact Set.compl_univ_iff.mp this
  obtain ⟨x, hx⟩ := D.open_dense.nonempty
  rw [hU] at hx
  exact hx

theorem cechFinite_relHPresheaf_zero_chow (K : Z.OrderedAffineCover) (D : ChowDatumProj πZ)
    (ih : ∀ F : OModulePresheaf πZ, F.IsCoherent → F.IsQuasicoherent →
      ∀ Y' < (⊤ : Closeds Z), F.SupportedIn Y' → F.CechFinite K) :
    (relHPresheaf D.p πZ (ProjSpace.stdCoverPullback D.ιN) 0).CechFinite K := by
  haveI : IsSeparated (D.p ≫ πZ) := inferInstance
  set K' : Scheme.OrderedAffineCover D.V' := ProjSpace.stdCoverPullback D.ιN with hK'
  set LD := LerayDoubleComplex D.p πZ K K' with hLD
  obtain ⟨conv⟩ := DoubleComplex.boundedSpectralSequence R LD

  have hiva : (OModulePresheaf.unit (D.p ≫ πZ)).CechFinite K' := by
    rw [← D.hoverN]; exact cechFinite_unit_of_isClosedImmersion_proj D.ιN
  rw [OModulePresheaf.cechFinite_iff] at hiva
  have hH : ∀ n, Module.Finite R (DoubleComplex.TotalComplexCohomology LD n) := by
    obtain ⟨⟨e0⟩, es⟩ := nonempty_HTot_lerayDoubleComplex_equiv D.p πZ K K'
    rintro (_ | n)
    · haveI := hiva.1; exact Module.Finite.equiv e0.symm
    · obtain ⟨e⟩ := es n
      haveI := hiva.2 n; exact Module.Finite.equiv e.symm

  obtain ⟨e2z, e2s⟩ := nonempty_secondPage_leray_equiv_relHPresheaf D.p πZ K K'
  have hE₂ : ∀ a b, 1 ≤ b → Module.Finite R (DoubleComplex.E₂I LD a b) := by
    intro a b hb
    have haf : (relHPresheaf D.p πZ K' b).CechFinite K :=
      ih _ (isCoherent_relHPresheaf_chow πZ D b) (isQuasicoherent_relHPresheaf_chow πZ D b) _
        (chowCompl_lt_top πZ D) (supportedIn_relHPresheaf_chow πZ D b hb)
    rw [OModulePresheaf.cechFinite_iff] at haf
    rcases a with _ | a'
    · obtain ⟨e⟩ := e2z b
      haveI := haf.1; exact Module.Finite.equiv e.symm
    · obtain ⟨e⟩ := e2s a' b
      haveI := haf.2 a'; exact Module.Finite.equiv e.symm

  have hE₂0 : ∀ a, Module.Finite R (DoubleComplex.E₂I LD a 0) := by
    intro a
    rcases le_or_gt a LD.N with hle | hgt
    · exact DoubleComplex.Convergence.finite_E2_q0 conv hH hE₂ a hle
    · haveI : Subsingleton (LD.C a 0) := LD.hBound a 0 (Or.inl hgt.le)
      haveI : Subsingleton (DoubleComplex.E₂I LD a 0) := inferInstance
      infer_instance
  rw [OModulePresheaf.cechFinite_iff]
  refine ⟨?_, fun a => ?_⟩
  · obtain ⟨e⟩ := e2z 0
    exact @Module.Finite.equiv _ _ _ _ _ _ _ _ (hE₂0 0) e
  · obtain ⟨e⟩ := e2s a 0
    exact @Module.Finite.equiv _ _ _ _ _ _ _ _ (hE₂0 (a + 1)) e

theorem cechFinite_unit_of_isIntegral_of_ih' (K : Z.OrderedAffineCover)
    (ih : ∀ F : OModulePresheaf πZ, F.IsCoherent → F.IsQuasicoherent →
      ∀ Y' < (⊤ : Closeds Z), F.SupportedIn Y' → F.CechFinite K) :
    (OModulePresheaf.unit πZ).CechFinite K := by
  obtain ⟨D⟩ := ChowDatumProj.nonempty_of πZ (ChowDatum.nonempty πZ)
  have h8 := cechFinite_relHPresheaf_zero_chow πZ K D ih
  obtain ⟨Q, S, hQc, hQq, hQs⟩ := exists_chowSES πZ D
  have hQ : Q.CechFinite K := ih Q hQc hQq _ (chowCompl_lt_top πZ D) hQs
  exact OModulePresheaf.cechFinite_of_affSES_left S.toAffSES K h8 hQ

end AlgebraicGeometry.OModulePresheaf.Leray

theorem solution
    {R : Type u} [CommRing R] [IsNoetherianRing R] {Z : Scheme.{u}} (πZ : Z ⟶ Spec (.of R)) [IsProper πZ]
    [IsIntegral Z] (K : Z.OrderedAffineCover)
    (ih : ∀ F : OModulePresheaf πZ, F.IsCoherent → F.IsQuasicoherent →
      ∀ Y' < (⊤ : TopologicalSpace.Closeds Z), F.SupportedIn Y' → F.CechFinite K) :
    (OModulePresheaf.unit πZ).CechFinite K :=
  AlgebraicGeometry.OModulePresheaf.Leray.cechFinite_unit_of_isIntegral_of_ih' πZ K ih
end S_AlgebraicGeometry_OModulePresheaf_cechFinite_unit_of_isIntegral_of_ih
end FermatProofs
end
section
attribute [-instance] AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I AlgebraicGeometry.ChowDatum.hι_closed AlgebraicGeometry.ChowDatumProj.hιN_closed AlgebraicGeometry.ChowDatumProj.hp_proper AlgebraicGeometry.ChowDatum.hp_isoU AlgebraicGeometry.ChowDatum.hp_proper AlgebraicGeometry.ProjSpace.algebraAway AlgebraicGeometry.ProjSpace.instIsProperProdOverπ AlgebraicGeometry.ChowDatumProj.hp_isoU AlgebraicGeometry.ProjSpace.isProper_π AlgebraicGeometry.ProjSpace.finiteType_mvPolynomial ProjSpaceCech.GradedModule.H.module ProjSpaceCech.GradedModule.H.addCommGroup ProjSpaceCech.GradedModule.sec.instAdd ProjSpaceCech.GradedModule.sec.instNeg ProjSpaceCech.GradedModule.addCommGroup₂ ProjSpaceCech.GradedModule.Frac.setoid ProjSpaceCech.GradedModule.modR ProjSpaceCech.GradedModule.sec.instModule ProjSpaceCech.GradedModule.sec.instAddCommGroup ProjSpaceCech.GradedModule.sec.instZero ProjSpaceCech.GradedModule.Presentation.fJ
attribute [-instance] ProjSpaceCech.GradedModule.sec.instSMul ProjSpaceCech.Twist.H.module ProjSpaceCech.Idx.instFintype ProjSpaceCech.Twist.H.addCommGroup ProjSpaceCech.Idx.instDecidableEq ProjSpaceCech.Twist.Mon.instDecidableEq ProjSpaceCech.Twist.cochain.instAddCommGroup ProjSpaceCech.Twist.cochain.instModule AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero
attribute [-simp] AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq AlgebraicGeometry.ChowDatumProj.mk.sizeOf_spec AlgebraicGeometry.ChowDatum.mk.sizeOf_spec AlgebraicGeometry.ChowDatumProj.mk.injEq AlgebraicGeometry.ChowDatum.mk.injEq ProjSpaceCech.GradedModule.mk.injEq ProjSpaceCech.GradedModule.mk.sizeOf_spec ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec ProjSpaceCech.GradedModule.Presentation.mk.injEq ProjSpaceCech.GradedModule.Frac.mk.injEq ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.shift_toLinearMap ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.mk.injEq
attribute [-simp] AlgebraicGeometry.OModulePresheaf.prod_obj AlgebraicGeometry.OModulePresheaf.restrOpen_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq AlgebraicGeometry.OModulePresheaf.pushforward_obj AlgebraicGeometry.OModulePresheaf.im_obj AlgebraicGeometry.OModulePresheaf.pow_obj AlgebraicGeometry.OModulePresheaf.fstHom_app AlgebraicGeometry.OModulePresheaf.ker_obj AlgebraicGeometry.OModulePresheaf.coker_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U AlgebraicGeometry.OModulePresheaf.sndHom_app

universe u

open CategoryTheory AlgebraicGeometry

theorem AlgebraicGeometry.OModulePresheaf.cechFinite_unit_of_isIntegral_of_ih
    {R : Type u} [CommRing R] [IsNoetherianRing R] {Z : Scheme.{u}} (πZ : Z ⟶ Spec (.of R)) [IsProper πZ]
    [IsIntegral Z] (K : Z.OrderedAffineCover)
    (ih : ∀ F : OModulePresheaf πZ, F.IsCoherent → F.IsQuasicoherent →
      ∀ Y' < (⊤ : TopologicalSpace.Closeds Z), F.SupportedIn Y' → F.CechFinite K) :
    (OModulePresheaf.unit πZ).CechFinite K := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_OModulePresheaf_cechFinite_unit_of_isIntegral_of_ih.solution
end
