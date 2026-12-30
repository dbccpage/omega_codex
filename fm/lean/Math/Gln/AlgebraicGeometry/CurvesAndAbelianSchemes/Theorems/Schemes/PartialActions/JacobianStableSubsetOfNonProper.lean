import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ProjectiveSpace.Basic
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjectiveSpace.ChartAlgHom
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Normalization.FiniteNormalization
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.DimensionTheory.KrullHeightDimensionFormula
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.Dimension.KrullDimensionTranscendenceDegree
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Birational.KrullProperModelOfValuation
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.KrullDimension.AffineOpenIntegral
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AbelianSchemes.RelativeGroupLaw
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.NeronModels.EndomorphismExtension
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.GoodReductionJacobian.PartialAction
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Dimension.KrullStalkClosureDimensionFormula
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Dimension.KrullFlatPullbackStalkDimension
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.GeometricProperties.IrreducibleOverAlgClosed
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.AlgebraicGroupStructure.JacobianIdentityComponentFiniteIndex
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Morphisms.JacobsonOfFiniteType
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Morphisms.GeometricPointOverClosedPoint
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.PartialActions.JacobianKrullCodimensionOneImageClosure
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.PartialActions.JacobianMaximalActionAssociative
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Smooth.StalkNormal
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.SmoothRelativeDimension.KrullDimensionLowerBound
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.SmoothRelativeDimension.KrullDimensionUpperBound
section
namespace FermatProofs.S_AlgebraicGeometry_exists_isProper_surjective_isOpenImmersion_isIntegral_isIso_morphismRestrict_of_isIntegral

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Topology HomogeneousLocalization

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

noncomputable section

namespace SolCHint

abbrev grading (A : Type u) [CommRing A] (n : ℕ) := MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A

abbrev PP (A : Type u) [CommRing A] (n : ℕ) : Scheme.{u} := Proj (grading A n)

abbrev W (A : Type u) [CommRing A] (n : ℕ) : (PP A n).Opens :=
  Proj.basicOpen (grading A n) (MvPolynomial.X 0)

abbrev awayι₀ (A : Type u) [CommRing A] (n : ℕ) :
    Spec (.of (Away (grading A n) (MvPolynomial.X (0 : Fin (n + 1))))) ⟶ PP A n :=
  Proj.awayι (grading A n) (MvPolynomial.X 0) (ProjSpace.X_mem_one A n 0) one_pos

section Chart

variable {A : Type u} [CommRing A] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of A))

lemma ι_comp_eq_isoSpec_hom (U : X.Opens) (hU : IsAffineOpen U) :
    U.ι ≫ f = hU.isoSpec.hom ≫ Spec.map (f.appLE ⊤ U le_top) ≫
      Spec.map (Scheme.ΓSpecIso (CommRingCat.of A)).inv := by
  rw [← IsAffineOpen.toSpecΓ_fromSpec hU, Category.assoc,
    ← IsAffineOpen.SpecMap_appLE_fromSpec f (isAffineOpen_top _) hU le_top,
    IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, IsAffineOpen.isoSpec_hom]

theorem exists_chart [LocallyOfFiniteType f] (U : X.Opens) (hU : IsAffineOpen U) :
    ∃ (n : ℕ) (c : (U : Scheme.{u}) ⟶
        Spec (.of (Away (grading A n) (MvPolynomial.X (0 : Fin (n + 1)))))),
      IsClosedImmersion c ∧ c ≫ awayι₀ A n ≫ ProjSpace.π A n = U.ι ≫ f := by

  let φ₀ : A →+* Γ(X, U) :=
    ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ f.appLE ⊤ U le_top).hom
  letI : Algebra A Γ(X, U) := φ₀.toAlgebra
  have hft : Algebra.FiniteType A Γ(X, U) := by
    have h1 : (f.appLE ⊤ U le_top).hom.FiniteType :=
      f.finiteType_appLE (isAffineOpen_top _) hU le_top
    have h2 : φ₀.FiniteType := by
      show ((f.appLE ⊤ U le_top).hom.comp (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom).FiniteType
      exact h1.comp (RingHom.FiniteType.of_surjective _
        (Scheme.ΓSpecIso (CommRingCat.of A)).symm.commRingCatIsoToRingEquiv.surjective)
    exact h2
  obtain ⟨n, φ, hφ⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp hft

  let b : Fin (n + 1) → Γ(X, U) := Fin.cases 1 fun i => φ (MvPolynomial.X i)
  obtain ⟨θ, hθ⟩ := ProjSpace.exists_algHom_away_apply_ratio_eq A n 0 b rfl
  have hθsurj : Function.Surjective θ := by
    have hrange : φ.range ≤ θ.range := by
      have : φ.range = (Algebra.adjoin A (Set.range
          (MvPolynomial.X : Fin n → MvPolynomial (Fin n) A))).map φ := by
        rw [MvPolynomial.adjoin_range_X, Algebra.map_top]
      rw [this, AlgHom.map_adjoin, Algebra.adjoin_le_iff]
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨ProjSpace.ratio A n 0 i.succ, by simpa [b] using hθ i.succ⟩
    intro c
    obtain ⟨p, rfl⟩ := hφ c
    exact hrange ⟨p, rfl⟩
  refine ⟨n, hU.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom θ.toRingHom), ?_, ?_⟩
  · haveI : IsClosedImmersion (Spec.map (CommRingCat.ofHom θ.toRingHom)) :=
      IsClosedImmersion.spec_of_surjective _ hθsurj
    infer_instance
  · rw [ι_comp_eq_isoSpec_hom f U hU, Category.assoc, ProjSpace.awayι_comp_π,
      ← Spec.map_comp, ← Spec.map_comp]
    congr 2
    rw [← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_hom
      ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ f.appLE ⊤ U le_top)]
    congr 1
    exact θ.comp_algebraMap

end Chart

section Setup

variable {A : Type u} [CommRing A] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of A))

structure ChartData where

  m : ℕ

  U : Fin m → X.Opens
  hne : ∀ k, ((U k : X.Opens) : Set X).Nonempty
  hcov : ⨆ k, U k = ⊤

  e : Fin m → ℕ

  c : ∀ k, ((U k : X.Opens) : Scheme.{u}) ⟶
    Spec (.of (Away (grading A (e k)) (MvPolynomial.X (0 : Fin (e k + 1)))))
  hc : ∀ k, IsClosedImmersion (c k)
  hover : ∀ k, c k ≫ awayι₀ A (e k) ≫ ProjSpace.π A (e k) = (U k).ι ≫ f

attribute [scoped instance] ChartData.hc

theorem nonempty_chartData [LocallyOfFiniteType f] [CompactSpace X] : Nonempty (ChartData f) := by
  let 𝒰 := X.affineCover.finiteSubcover
  let ε := Fintype.equivFin 𝒰.I₀
  let U : Fin (Fintype.card 𝒰.I₀) → X.Opens := fun k => (𝒰.f (ε.symm k)).opensRange
  have hU : ∀ k, IsAffineOpen (U k) := fun k => isAffineOpen_opensRange _
  choose e c hc hover using fun k => exists_chart f (U k) (hU k)
  have hne : ∀ k, ((U k : X.Opens) : Set X).Nonempty := fun k =>
    ⟨(ε.symm k).1, X.affineCover.covers (ε.symm k).1⟩
  have hcov : ⨆ k, U k = ⊤ := by
    rw [← 𝒰.iSup_opensRange]
    exact (Equiv.iSup_comp (g := fun i => (𝒰.f i).opensRange) ε.symm)
  exact ⟨⟨_, U, hne, hcov, e, c, hc, hover⟩⟩

namespace ChartData

variable {f} (D : ChartData f)

def ι (k : Fin D.m) : ((D.U k : X.Opens) : Scheme.{u}) ⟶ PP A (D.e k) := D.c k ≫ awayι₀ A (D.e k)

scoped instance (k : Fin D.m) : IsImmersion (D.ι k) := by unfold ι; infer_instance

lemma ι_comp_π (k : Fin D.m) : D.ι k ≫ ProjSpace.π A (D.e k) = (D.U k).ι ≫ f := by
  rw [ι, Category.assoc, D.hover]

lemma range_ι_subset (k : Fin D.m) : Set.range (D.ι k) ⊆ (W A (D.e k) : Set (PP A (D.e k))) := by
  rw [ι, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp]
  refine (Set.image_subset_range _ _).trans ?_
  rw [← Scheme.Hom.coe_opensRange, Proj.opensRange_awayι]

abbrev PiS : Scheme.{u} := ProjSpace.prodOver A D.e

abbrev prπ : D.PiS ⟶ Spec (CommRingCat.of A) := ProjSpace.prodOverπ A D.e

abbrev pr (k : Fin D.m) : D.PiS ⟶ PP A (D.e k) := ProjSpace.prodProjection A D.e k

def Ω (k : Fin D.m) : D.PiS.Opens := D.pr k ⁻¹ᵁ W A (D.e k)

def Uo : X.Opens := Finset.univ.inf D.U

lemma commonOpen_le (k : Fin D.m) : D.Uo ≤ D.U k := Finset.inf_le (Finset.mem_univ k)

lemma mem_auxiliaryOpen {x : X} : x ∈ D.Uo ↔ ∀ k, x ∈ D.U k := by
  rw [Uo, ← SetLike.mem_coe, Opens.coe_finset_inf, Finset.inf_set_eq_iInter]
  simp

def g : (D.Uo : Scheme.{u}) ⟶ D.PiS :=
  ProjSpace.prodLift A (D.Uo.ι ≫ f) D.e (fun k => X.homOfLE (D.commonOpen_le k) ≫ D.ι k)
    (fun k => by rw [Category.assoc, D.ι_comp_π, ← Category.assoc, Scheme.homOfLE_ι])

lemma g_comp_prπ : D.g ≫ D.prπ = D.Uo.ι ≫ f := ProjSpace.prodLift_comp_prodOverπ ..

lemma productMap_comp_projection (k : Fin D.m) : D.g ≫ D.pr k = X.homOfLE (D.commonOpen_le k) ≫ D.ι k :=
  ProjSpace.prodLift_comp_prodProjection ..

abbrev XP : Scheme.{u} := pullback f D.prπ

def ψ : (D.Uo : Scheme.{u}) ⟶ D.XP := pullback.lift D.Uo.ι D.g D.g_comp_prπ.symm

@[scoped simp] lemma ψ_fst : D.ψ ≫ pullback.fst f D.prπ = D.Uo.ι := pullback.lift_fst ..
@[scoped simp] lemma ψ_snd : D.ψ ≫ pullback.snd f D.prπ = D.g := pullback.lift_snd ..

scoped instance : IsImmersion D.ψ := by
  have : IsImmersion (D.ψ ≫ pullback.fst f D.prπ) := by rw [ψ_fst]; infer_instance
  exact IsImmersion.of_comp _ (pullback.fst f D.prπ)

abbrev X' : Scheme.{u} := D.ψ.image

abbrev α : D.X' ⟶ D.XP := D.ψ.imageι

abbrev ψ' : (D.Uo : Scheme.{u}) ⟶ D.X' := D.ψ.toImage

lemma ψ'_α : D.ψ' ≫ D.α = D.ψ := D.ψ.toImage_imageι

def π : D.X' ⟶ X := D.α ≫ pullback.fst f D.prπ

def ιι : D.X' ⟶ D.PiS := D.α ≫ pullback.snd f D.prπ

scoped instance : IsProper D.π := by unfold π; infer_instance
scoped instance [IsSeparated f] : IsSeparated D.ιι := by unfold ιι; infer_instance

lemma π_comp_f : D.π ≫ f = D.ιι ≫ D.prπ := by
  simp only [π, ιι, Category.assoc, pullback.condition]

@[scoped simp] lemma ψ'_π : D.ψ' ≫ D.π = D.Uo.ι := by rw [π, ← Category.assoc, ψ'_α, ψ_fst]
@[scoped simp] lemma ψ'_ιι : D.ψ' ≫ D.ιι = D.g := by rw [ιι, ← Category.assoc, ψ'_α, ψ_snd]

def V (k : Fin D.m) : D.X'.Opens := D.π ⁻¹ᵁ D.U k

end ChartData
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_exists_isProper_surjective_isOpenImmersion_isIntegral_isIso_morphismRestrict_of_isIntegral.SolCHint.ChartData"

end Setup
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_exists_isProper_surjective_isOpenImmersion_isIntegral_isIso_morphismRestrict_of_isIntegral.SolCHint.ChartData"

section Instances

variable {A : Type u} [CommRing A] [IsNoetherianRing A] {X : Scheme.{u}} [IsIntegral X]
  {f : X ⟶ Spec (CommRingCat.of A)} [LocallyOfFiniteType f] [QuasiCompact f]
  (D : ChartData f)

namespace ChartData

lemma isNoetherian_X (D : ChartData f) : IsNoetherian X :=
  haveI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  haveI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  {}

scoped instance noetherianSpace_commonOpen : NoetherianSpace (D.Uo : Scheme.{u}) := by
  haveI := D.isNoetherian_X
  show NoetherianSpace D.Uo
  exact (inferInstance : NoetherianSpace X).set _

scoped instance compactSpace_ambientProduct : CompactSpace D.XP := by
  haveI := D.isNoetherian_X
  infer_instance

lemma commonOpen_set_nonempty : ((D.Uo : X.Opens) : Set X).Nonempty := by
  classical
  have hirr : IsIrreducible (Set.univ : Set X) := IrreducibleSpace.isIrreducible_univ X
  have := (isIrreducible_iff_sInter.mp hirr) (Finset.univ.image fun k => ((D.U k : X.Opens) : Set X))
    (by simp only [Finset.mem_image, Finset.mem_univ, true_and, forall_exists_index,
          forall_apply_eq_imp_iff]
        exact fun k => (D.U k).isOpen)
    (by simp only [Finset.mem_image, Finset.mem_univ, true_and, forall_exists_index,
          forall_apply_eq_imp_iff, Set.univ_inter]
        exact fun k => D.hne k)
  simp only [Set.univ_inter, Finset.coe_image, Finset.coe_univ, Set.image_univ,
    Set.sInter_range] at this
  obtain ⟨x, hx⟩ := this
  exact ⟨x, D.mem_auxiliaryOpen.mpr (by simpa using hx)⟩

scoped instance nonempty_commonOpen : Nonempty (D.Uo : Scheme.{u}) := by
  obtain ⟨x, hx⟩ := D.commonOpen_set_nonempty
  exact ⟨⟨x, hx⟩⟩

scoped instance isIntegral_commonOpen : IsIntegral (D.Uo : Scheme.{u}) :=
  isIntegral_of_isOpenImmersion D.Uo.ι

scoped instance quasiCompact_ψ : QuasiCompact D.ψ := inferInstance
scoped instance : IsOpenImmersion D.ψ' := inferInstance
scoped instance : IsDominant D.ψ' := inferInstance

scoped instance isReduced_X' : IsReduced D.X' := by

  haveI : ∀ U' : D.XP.affineOpens,
      _root_.IsReduced ((Γ(D.XP, (U' : D.XP.Opens)) : Type u) ⧸ D.ψ.ker.ideal U') := fun U' => by
    rw [← Ideal.isRadical_iff_quotient_reduced, Scheme.Hom.ker_apply]
    intro x ⟨n, hn⟩
    rw [RingHom.mem_ker, map_pow] at hn
    exact RingHom.mem_ker.mpr (IsReduced.eq_zero _ ⟨n, hn⟩)
  haveI : ∀ U' : D.XP.affineOpens, IsReduced (D.ψ.ker.subschemeCover.openCover.X U') :=
    fun U' => by
    show IsReduced (Spec (.of ((Γ(D.XP, (U' : D.XP.Opens)) : Type u) ⧸ D.ψ.ker.ideal U')))
    infer_instance
  exact IsReduced.of_openCover _ D.ψ.ker.subschemeCover.openCover

scoped instance irreducibleSpace_X' : IrreducibleSpace D.X' := by
  have h : IsIrreducible (D.ψ.ker.support : Set D.XP) := by
    rw [Scheme.Hom.support_ker, ← Set.image_univ]
    exact ((IrreducibleSpace.isIrreducible_univ _).image _ D.ψ.continuous.continuousOn).closure
  exact Subtype.irreducibleSpace h

scoped instance isIntegral_X' : IsIntegral D.X' := isIntegral_of_irreducibleSpace_of_isReduced _

scoped instance compactSpace_X' : CompactSpace D.X' :=
  QuasiCompact.compactSpace_of_compactSpace D.ψ.imageι

end ChartData
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_exists_isProper_surjective_isOpenImmersion_isIntegral_isIso_morphismRestrict_of_isIntegral.SolCHint.ChartData"

end Instances
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_exists_isProper_surjective_isOpenImmersion_isIntegral_isIso_morphismRestrict_of_isIntegral.SolCHint.ChartData"

section Step1

variable {A : Type u} [CommRing A] [IsNoetherianRing A] {X : Scheme.{u}} [IsIntegral X]
  {f : X ⟶ Spec (CommRingCat.of A)} [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f]
  (D : ChartData f)

namespace ChartData

def πk (k : Fin D.m) : (D.V k : Scheme.{u}) ⟶ (D.U k : X.Opens) := D.π.resLE (D.U k) (D.V k) le_rfl

lemma πk_ι (k : Fin D.m) : D.πk k ≫ (D.U k).ι = (D.V k).ι ≫ D.π := Scheme.Hom.resLE_comp_ι ..

def ak (k : Fin D.m) : (D.V k : Scheme.{u}) ⟶ PP A (D.e k) := D.πk k ≫ D.ι k

def bk (k : Fin D.m) : (D.V k : Scheme.{u}) ⟶ PP A (D.e k) := (D.V k).ι ≫ D.ιι ≫ D.pr k

lemma range_ψ'_subset_V (k : Fin D.m) : Set.range D.ψ' ⊆ Set.range (D.V k).ι := by
  rintro _ ⟨u, rfl⟩
  rw [Scheme.Opens.range_ι]
  show D.π (D.ψ' u) ∈ D.U k
  rw [← Scheme.Hom.comp_apply, ψ'_π]
  exact D.commonOpen_le k u.2

def ψk (k : Fin D.m) : (D.Uo : Scheme.{u}) ⟶ (D.V k : Scheme.{u}) :=
  IsOpenImmersion.lift (D.V k).ι D.ψ' (D.range_ψ'_subset_V k)

@[scoped simp] lemma ψk_ι (k : Fin D.m) : D.ψk k ≫ (D.V k).ι = D.ψ' := IsOpenImmersion.lift_fac ..

scoped instance (k : Fin D.m) : IsDominant (D.ψk k) := by
  constructor
  have h : Set.range (D.ψk k) = (D.V k).ι ⁻¹' Set.range D.ψ' := by
    rw [← D.ψk_ι k, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
      Set.preimage_image_eq _ (D.V k).ι.isOpenEmbedding.injective]
  rw [DenseRange, h]
  exact D.ψ'.denseRange.preimage (D.V k).ι.isOpenEmbedding.isOpenMap

lemma ψk_πk (k : Fin D.m) : D.ψk k ≫ D.πk k = X.homOfLE (D.commonOpen_le k) := by
  rw [← cancel_mono (D.U k).ι, Category.assoc, πk_ι, ← Category.assoc, ψk_ι, ψ'_π,
    Scheme.homOfLE_ι]

theorem chartMaps_eq (k : Fin D.m) : D.ak k = D.bk k := by
  refine ext_of_isDominant_of_isSeparated (ProjSpace.π A (D.e k)) ?_ (D.ψk k) ?_
  · rw [ak, bk, Category.assoc, ι_comp_π, ← Category.assoc, πk_ι, Category.assoc, Category.assoc,
      Category.assoc, ProjSpace.prodProjection_comp_π, π_comp_f]
  · rw [ak, bk, ← Category.assoc, ψk_πk, ← Category.assoc, ψk_ι, ← Category.assoc, ψ'_ιι, productMap_comp_projection]

lemma projection_embedding_apply (k : Fin D.m) (x : D.X') (hx : x ∈ D.V k) :
    D.pr k (D.ιι x) = D.ι k (D.πk k ⟨x, hx⟩) := by
  have := congrArg (fun h => h ⟨x, hx⟩) (D.chartMaps_eq k)
  simp only [ak, bk, Scheme.Hom.comp_base, TopCat.coe_comp, Function.comp_apply,
    Scheme.Opens.ι_apply] at this
  exact this.symm

lemma V_le_preimage_Ω (k : Fin D.m) : D.V k ≤ D.ιι ⁻¹ᵁ D.Ω k := by
  intro x hx
  show D.pr k (D.ιι x) ∈ W A (D.e k)
  rw [D.projection_embedding_apply k x hx]
  exact D.range_ι_subset k ⟨_, rfl⟩

end ChartData
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_exists_isProper_surjective_isOpenImmersion_isIntegral_isIso_morphismRestrict_of_isIntegral.SolCHint.ChartData"

end Step1
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_exists_isProper_surjective_isOpenImmersion_isIntegral_isIso_morphismRestrict_of_isIntegral.SolCHint.ChartData"

section Step3

variable {A : Type u} [CommRing A] [IsNoetherianRing A] {X : Scheme.{u}} [IsIntegral X]
  {f : X ⟶ Spec (CommRingCat.of A)} [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f]
  (D : ChartData f)

namespace ChartData

def ιΩ (k : Fin D.m) : (D.V k : Scheme.{u}) ⟶ (D.Ω k : Scheme.{u}) :=
  D.ιι.resLE (D.Ω k) (D.V k) (D.V_le_preimage_Ω k)

lemma ιΩ_ι (k : Fin D.m) : D.ιΩ k ≫ (D.Ω k).ι = (D.V k).ι ≫ D.ιι := Scheme.Hom.resLE_comp_ι ..

abbrev T (k : Fin D.m) : Scheme.{u} := pullback ((D.U k).ι ≫ f) ((D.Ω k).ι ≫ D.prπ)

def mT (k : Fin D.m) : D.T k ⟶ D.XP :=
  pullback.map _ _ _ _ (D.U k).ι (D.Ω k).ι (𝟙 _) (by simp) (by simp)

scoped instance (k : Fin D.m) : IsOpenImmersion (D.mT k) := by unfold mT; infer_instance

@[scoped simp] lemma chartPullbackMap_fst (k : Fin D.m) : D.mT k ≫ pullback.fst f D.prπ = pullback.fst _ _ ≫ (D.U k).ι :=
  pullback.lift_fst ..
@[scoped simp] lemma chartPullbackMap_snd (k : Fin D.m) : D.mT k ≫ pullback.snd f D.prπ = pullback.snd _ _ ≫ (D.Ω k).ι :=
  pullback.lift_snd ..

lemma range_chartPullbackMap (k : Fin D.m) : Set.range (D.mT k) =
    pullback.fst f D.prπ ⁻¹' (D.U k : Set X) ∩ pullback.snd f D.prπ ⁻¹' (D.Ω k : Set D.PiS) := by
  rw [mT, Scheme.Pullback.range_map, Scheme.Opens.range_ι, Scheme.Opens.range_ι]

def tk (k : Fin D.m) : (D.V k : Scheme.{u}) ⟶ D.T k :=
  pullback.lift (D.πk k) (D.ιΩ k) (by
    rw [← Category.assoc, πk_ι, ← Category.assoc, ιΩ_ι, Category.assoc, Category.assoc, π_comp_f])

lemma chartLift_comp_chartPullbackMap (k : Fin D.m) : D.tk k ≫ D.mT k = (D.V k).ι ≫ D.α := by
  apply pullback.hom_ext
  · rw [Category.assoc, chartPullbackMap_fst, ← Category.assoc, tk, pullback.lift_fst, πk_ι, Category.assoc]; rfl
  · rw [Category.assoc, chartPullbackMap_snd, ← Category.assoc, tk, pullback.lift_snd, ιΩ_ι, Category.assoc]; rfl

scoped instance (k : Fin D.m) : IsClosedImmersion (D.tk k) := by
  haveI : IsImmersion (D.tk k ≫ D.mT k) := by rw [chartLift_comp_chartPullbackMap]; infer_instance
  haveI : IsImmersion (D.tk k) := IsImmersion.of_comp _ (D.mT k)
  refine IsClosedImmersion.of_isPreimmersion _ ?_

  have hrange : Set.range (D.tk k) = D.mT k ⁻¹' Set.range D.α := by
    apply Set.eq_of_subset_of_subset
    · rintro _ ⟨v, rfl⟩
      refine ⟨(D.V k).ι v, ?_⟩
      rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, chartLift_comp_chartPullbackMap]
    · rintro w ⟨x, hx⟩
      have hxV : x ∈ D.V k := by
        show D.π x ∈ D.U k
        have : (D.mT k ≫ pullback.fst f D.prπ) w ∈ (D.U k : Set X) := by
          rw [chartPullbackMap_fst]
          exact ((pullback.fst ((D.U k).ι ≫ f) ((D.Ω k).ι ≫ D.prπ)) w).2
        rw [Scheme.Hom.comp_apply, ← hx] at this
        exact this
      refine ⟨⟨x, hxV⟩, (D.mT k).isOpenEmbedding.injective ?_⟩
      rw [← Scheme.Hom.comp_apply, chartLift_comp_chartPullbackMap, Scheme.Hom.comp_apply, ← hx]
      rfl
  rw [hrange]
  exact IsClosed.preimage (D.mT k).continuous D.α.isClosedEmbedding.isClosed_range

def rk (k : Fin D.m) : (D.Ω k : Scheme.{u}) ⟶
    Spec (.of (Away (grading A (D.e k)) (MvPolynomial.X (0 : Fin (D.e k + 1))))) :=
  IsOpenImmersion.lift (awayι₀ A (D.e k)) ((D.Ω k).ι ≫ D.pr k) (by
    rintro _ ⟨w, rfl⟩
    rw [← Scheme.Hom.coe_opensRange, Proj.opensRange_awayι]
    exact w.2)

@[scoped simp] lemma rk_awayι (k : Fin D.m) : D.rk k ≫ awayι₀ A (D.e k) = (D.Ω k).ι ≫ D.pr k :=
  IsOpenImmersion.lift_fac ..

abbrev G (k : Fin D.m) : Scheme.{u} := pullback (D.c k) (D.rk k)

def tk' (k : Fin D.m) : (D.V k : Scheme.{u}) ⟶ D.G k :=
  pullback.lift (D.πk k) (D.ιΩ k) (by
    rw [← cancel_mono (awayι₀ A (D.e k)), Category.assoc, Category.assoc, rk_awayι,
      ← Category.assoc (D.ιΩ k), ιΩ_ι, Category.assoc]
    exact D.chartMaps_eq k)

abbrev ik (k : Fin D.m) : Spec (.of (Away (grading A (D.e k)) (MvPolynomial.X (0 : Fin (D.e k + 1)))))
    ⟶ Spec (CommRingCat.of A) := awayι₀ A (D.e k) ≫ ProjSpace.π A (D.e k)

lemma chartMap_comp_baseInclusion (k : Fin D.m) : D.c k ≫ D.ik k = (D.U k).ι ≫ f := D.hover k

lemma productChartMap_comp_baseInclusion (k : Fin D.m) : D.rk k ≫ D.ik k = (D.Ω k).ι ≫ D.prπ := by
  rw [← Category.assoc, rk_awayι, Category.assoc, ProjSpace.prodProjection_comp_π]

lemma tk'_comp (k : Fin D.m) :
    D.tk' k ≫ pullback.mapDesc (D.c k) (D.rk k) (D.ik k) ≫
      (pullback.congrHom (D.chartMap_comp_baseInclusion k) (D.productChartMap_comp_baseInclusion k)).hom = D.tk k := by
  apply pullback.hom_ext
  · simp only [tk', tk, pullback.mapDesc, Category.assoc, pullback.congrHom_hom,
      pullback.lift_fst, Category.comp_id]
  · simp only [tk', tk, pullback.mapDesc, Category.assoc, pullback.congrHom_hom,
      pullback.lift_snd, Category.comp_id]

scoped instance (k : Fin D.m) : IsClosedImmersion (D.tk' k) := by
  haveI : IsClosedImmersion (D.tk' k ≫ (pullback.mapDesc (D.c k) (D.rk k) (D.ik k) ≫
      (pullback.congrHom (D.chartMap_comp_baseInclusion k) (D.productChartMap_comp_baseInclusion k)).hom)) := by
    rw [tk'_comp]; infer_instance
  exact IsClosedImmersion.of_comp_isClosedImmersion _
    (pullback.mapDesc (D.c k) (D.rk k) (D.ik k) ≫ (pullback.congrHom (D.chartMap_comp_baseInclusion k) (D.productChartMap_comp_baseInclusion k)).hom)

theorem isClosedImmersion_ιΩ (k : Fin D.m) : IsClosedImmersion (D.ιΩ k) := by
  have : D.ιΩ k = D.tk' k ≫ pullback.snd (D.c k) (D.rk k) := (pullback.lift_snd _ _ _).symm
  rw [this]
  infer_instance

end ChartData
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_exists_isProper_surjective_isOpenImmersion_isIntegral_isIso_morphismRestrict_of_isIntegral.SolCHint.ChartData"

end Step3
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_exists_isProper_surjective_isOpenImmersion_isIntegral_isIso_morphismRestrict_of_isIntegral.SolCHint.ChartData"

section Step2

variable {A : Type u} [CommRing A] [IsNoetherianRing A] {X : Scheme.{u}} [IsIntegral X]
  {f : X ⟶ Spec (CommRingCat.of A)} [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f]
  (D : ChartData f)

namespace ChartData

abbrev O (k : Fin D.m) : D.X'.Opens := D.ιι ⁻¹ᵁ D.Ω k

abbrev ek (k : Fin D.m) : (D.V k : Scheme.{u}) ⟶ (D.O k : Scheme.{u}) := D.X'.homOfLE (D.V_le_preimage_Ω k)

lemma chartComparison_comp (k : Fin D.m) : D.ek k ≫ (D.ιι ∣_ D.Ω k) = D.ιΩ k := rfl

lemma V_nonempty (k : Fin D.m) : ((D.V k : D.X'.Opens) : Set D.X').Nonempty := by
  obtain ⟨u⟩ := D.nonempty_commonOpen
  exact ⟨(D.ψk k u).1, (D.ψk k u).2⟩

scoped instance nonempty_O (k : Fin D.m) : Nonempty (D.O k : Scheme.{u}) := by
  obtain ⟨x, hx⟩ := D.V_nonempty k
  exact ⟨⟨x, D.V_le_preimage_Ω k hx⟩⟩

scoped instance isProper_chartComparison (k : Fin D.m) : IsProper (D.ek k) := by
  haveI : IsClosedImmersion (D.ιΩ k) := D.isClosedImmersion_ιΩ k
  haveI : IsProper (D.ek k ≫ (D.ιι ∣_ D.Ω k)) := by rw [chartComparison_comp]; infer_instance
  exact IsProper.of_comp _ (D.ιι ∣_ D.Ω k)

theorem V_eq_O (k : Fin D.m) : D.V k = D.O k := by
  refine le_antisymm (D.V_le_preimage_Ω k) ?_

  have hclopen : IsClopen (Set.range (D.ek k)) :=
    ⟨(D.ek k).isClosedMap.isClosed_range, (D.ek k).isOpenEmbedding.isOpen_range⟩
  have hne : (Set.range (D.ek k)).Nonempty := by
    obtain ⟨x, hx⟩ := D.V_nonempty k
    exact ⟨_, ⟨⟨x, hx⟩, rfl⟩⟩
  have huniv := hclopen.eq_univ hne
  intro x hx
  obtain ⟨v, hv⟩ : (⟨x, hx⟩ : (D.O k : Scheme.{u})) ∈ Set.range (D.ek k) := by
    rw [huniv]; trivial
  have h1 : ((D.ek k) v).1 = x := congrArg Subtype.val hv
  rw [Scheme.homOfLE_apply] at h1
  rw [← h1]
  exact v.2

end ChartData
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_exists_isProper_surjective_isOpenImmersion_isIntegral_isIso_morphismRestrict_of_isIntegral.SolCHint.ChartData"

end Step2
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_exists_isProper_surjective_isOpenImmersion_isIntegral_isIso_morphismRestrict_of_isIntegral.SolCHint.ChartData"

section Step4

variable {A : Type u} [CommRing A] [IsNoetherianRing A] {X : Scheme.{u}} [IsIntegral X]
  {f : X ⟶ Spec (CommRingCat.of A)} [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f]
  (D : ChartData f)

namespace ChartData

scoped instance isClosedImmersion_restrict (k : Fin D.m) : IsClosedImmersion (D.ιι ∣_ D.Ω k) := by
  haveI : IsClosedImmersion (D.ιΩ k) := D.isClosedImmersion_ιΩ k

  haveI : Epi (D.ek k).base := by
    rw [TopCat.epi_iff_surjective]
    rintro ⟨x, hx⟩
    have hx' : x ∈ D.V k := by rw [D.V_eq_O k]; exact hx
    exact ⟨⟨x, hx'⟩, Subtype.ext (Scheme.homOfLE_apply _ _)⟩
  haveI : IsIso (D.ek k) := (isIso_iff_isOpenImmersion_and_epi_base _).mpr ⟨inferInstance, ‹_›⟩
  rw [← MorphismProperty.cancel_left_of_respectsIso @IsClosedImmersion (D.ek k), chartComparison_comp]
  infer_instance

def Ωall : D.PiS.Opens := ⨆ k, D.Ω k

lemma range_ιι_subset : Set.range D.ιι ⊆ Set.range D.Ωall.ι := by
  rintro _ ⟨x, rfl⟩
  rw [Scheme.Opens.range_ι, Ωall, SetLike.mem_coe, Opens.mem_iSup]

  have hx : D.π x ∈ (⊤ : X.Opens) := trivial
  rw [← D.hcov, Opens.mem_iSup] at hx
  obtain ⟨k, hk⟩ := hx
  exact ⟨k, D.V_le_preimage_Ω k hk⟩

def ιall : D.X' ⟶ (D.Ωall : Scheme.{u}) := IsOpenImmersion.lift D.Ωall.ι D.ιι D.range_ιι_subset

@[scoped simp] lemma ιall_ι : D.ιall ≫ D.Ωall.ι = D.ιι := IsOpenImmersion.lift_fac ..

scoped instance isClosedImmersion_ιall : IsClosedImmersion D.ιall := by
  refine IsZariskiLocalAtTarget.of_iSup_eq_top (fun k => D.Ωall.ι ⁻¹ᵁ D.Ω k) ?_ fun k => ?_
  · apply le_antisymm le_top
    rintro ⟨w, hw⟩ -
    rw [Opens.mem_iSup]
    obtain ⟨k, hk⟩ := Opens.mem_iSup.mp (show w ∈ D.Ωall from hw)
    exact ⟨k, hk⟩
  · have h1 : IsClosedImmersion ((D.ιall ≫ D.Ωall.ι) ∣_ D.Ω k) := by rw [ιall_ι]; infer_instance
    rw [morphismRestrict_comp] at h1
    haveI : IsIso (D.Ωall.ι ∣_ D.Ω k) := by
      haveI : Epi (D.Ωall.ι ∣_ D.Ω k).base := by
        rw [TopCat.epi_iff_surjective]
        rintro ⟨w, hw⟩
        have hw' : w ∈ D.Ωall := by rw [Ωall, Opens.mem_iSup]; exact ⟨k, hw⟩
        exact ⟨⟨⟨w, hw'⟩, hw⟩, Subtype.ext (morphismRestrict_base_coe _ _ _)⟩
      exact (isIso_iff_isOpenImmersion_and_epi_base _).mpr ⟨inferInstance, ‹_›⟩
    exact (MorphismProperty.cancel_right_of_respectsIso @IsClosedImmersion _ (D.Ωall.ι ∣_ D.Ω k)).mp h1

scoped instance isImmersion_ιι : IsImmersion D.ιι := by rw [← ιall_ι]; infer_instance

scoped instance isNoetherian_X' : IsNoetherian D.X' := by
  haveI := D.isNoetherian_X
  haveI : IsLocallyNoetherian D.PiS := LocallyOfFiniteType.isLocallyNoetherian D.prπ
  haveI : IsLocallyNoetherian D.XP := inferInstance
  haveI : IsLocallyNoetherian D.X' := LocallyOfFiniteType.isLocallyNoetherian D.α
  exact {}

scoped instance quasiCompact_ιι : QuasiCompact D.ιι := inferInstance

scoped instance surjective_π : Surjective D.π := by
  haveI := D.isNoetherian_X
  constructor
  rw [← Set.range_eq_univ]
  have hdense : Dense ((D.Uo : X.Opens) : Set X) := (D.Uo).isOpen.dense D.commonOpen_set_nonempty
  have hsub : ((D.Uo : X.Opens) : Set X) ⊆ Set.range D.π := by
    rw [← Scheme.Opens.range_ι, ← D.ψ'_π, Scheme.Hom.comp_base, TopCat.coe_comp]
    exact Set.range_comp_subset_range _ _
  have hclosed : IsClosed (Set.range D.π) := D.π.isClosedMap.isClosed_range
  exact Set.eq_univ_of_univ_subset ((hdense.mono hsub).closure_eq ▸ hclosed.closure_subset)

abbrev Vu : D.X'.Opens := D.π ⁻¹ᵁ D.Uo

lemma range_map_subset_range_openPart : Set.range D.ψ' ⊆ Set.range D.Vu.ι := by
  rintro _ ⟨u, rfl⟩
  rw [Scheme.Opens.range_ι]
  show D.π.base (D.ψ'.base u) ∈ D.Uo
  rw [← Scheme.Hom.comp_apply, D.ψ'_π]
  exact u.2

def ψu : (D.Uo : Scheme.{u}) ⟶ (D.Vu : Scheme.{u}) := IsOpenImmersion.lift D.Vu.ι D.ψ' D.range_map_subset_range_openPart

@[scoped simp] lemma ψu_ι : D.ψu ≫ D.Vu.ι = D.ψ' := IsOpenImmersion.lift_fac ..

scoped instance : IsOpenImmersion D.ψu := by
  haveI : IsOpenImmersion (D.ψu ≫ D.Vu.ι) := by rw [ψu_ι]; infer_instance
  exact IsOpenImmersion.of_comp D.ψu D.Vu.ι

lemma ψu_restrict : D.ψu ≫ (D.π ∣_ D.Uo) = 𝟙 _ := by
  rw [← cancel_mono D.Uo.ι, Category.assoc, morphismRestrict_ι, ← Category.assoc, ψu_ι, ψ'_π,
    Category.id_comp]

scoped instance : IsClosedImmersion D.ψu := by
  haveI : IsClosedImmersion (D.ψu ≫ (D.π ∣_ D.Uo)) := by rw [ψu_restrict]; infer_instance
  exact IsClosedImmersion.of_comp (f := D.ψu) (g := D.π ∣_ D.Uo)

scoped instance nonempty_openPart : Nonempty (D.Vu : Scheme.{u}) := ⟨D.ψu.base (Classical.arbitrary _)⟩

scoped instance isIso_ψu : IsIso D.ψu := by
  haveI : IsIntegral (D.Vu : Scheme.{u}) := isIntegral_of_isOpenImmersion D.Vu.ι
  have hclopen : IsClopen (Set.range D.ψu.base) :=
    ⟨D.ψu.isClosedEmbedding.isClosed_range, D.ψu.isOpenEmbedding.isOpen_range⟩
  have huniv : Set.range D.ψu.base = Set.univ := hclopen.eq_univ (Set.range_nonempty _)
  haveI : Epi D.ψu.base := (TopCat.epi_iff_surjective _).mpr (Set.range_eq_univ.mp huniv)
  exact (isIso_iff_isOpenImmersion_and_epi_base _).mpr ⟨inferInstance, ‹_›⟩

theorem isIso_projection_morphismRestrict_open : IsIso (D.π ∣_ D.Uo) := by
  rw [IsIso.eq_inv_of_hom_inv_id D.ψu_restrict]
  infer_instance

lemma openSubset_ne_bot : D.Uo ≠ ⊥ := by
  intro h
  obtain ⟨x, hx⟩ := D.commonOpen_set_nonempty
  rw [h] at hx
  exact hx

scoped instance isReduced_P : IsReduced D.ιι.image := by
  haveI : ∀ U' : D.PiS.affineOpens,
      _root_.IsReduced ((Γ(D.PiS, (U' : D.PiS.Opens)) : Type u) ⧸ D.ιι.ker.ideal U') := fun U' => by
    rw [← Ideal.isRadical_iff_quotient_reduced, Scheme.Hom.ker_apply]
    intro x ⟨n, hn⟩
    rw [RingHom.mem_ker, map_pow] at hn
    exact RingHom.mem_ker.mpr (IsReduced.eq_zero _ ⟨n, hn⟩)
  haveI : ∀ U' : D.PiS.affineOpens, IsReduced (D.ιι.ker.subschemeCover.openCover.X U') :=
    fun U' => by
    show IsReduced (Spec (.of ((Γ(D.PiS, (U' : D.PiS.Opens)) : Type u) ⧸ D.ιι.ker.ideal U')))
    infer_instance
  exact IsReduced.of_openCover _ D.ιι.ker.subschemeCover.openCover

scoped instance irreducibleSpace_P : IrreducibleSpace D.ιι.image := by
  have h : IsIrreducible (D.ιι.ker.support : Set D.PiS) := by
    rw [Scheme.Hom.support_ker, ← Set.image_univ]
    exact ((IrreducibleSpace.isIrreducible_univ _).image _ D.ιι.continuous.continuousOn).closure
  exact Subtype.irreducibleSpace h

scoped instance isIntegral_P : IsIntegral D.ιι.image := isIntegral_of_irreducibleSpace_of_isReduced _

include D in

theorem chow_lemma_birational : ∃ (X' P : Scheme.{u}) (π : X' ⟶ X) (j : X' ⟶ P) (q : P ⟶ Spec (CommRingCat.of A)),
    IsProper π ∧ Surjective π ∧ IsOpenImmersion j ∧ IsProper q ∧ j ≫ q = π ≫ f ∧
    IsIntegral X' ∧ IsIntegral P ∧ ∃ U : X.Opens, U ≠ ⊥ ∧ IsIso (π ∣_ U) :=
  ⟨D.X', D.ιι.image, D.π, D.ιι.toImage, D.ιι.imageι ≫ D.prπ, inferInstance, inferInstance,
    inferInstance, inferInstance, by rw [← Category.assoc, Scheme.Hom.toImage_imageι, π_comp_f],
    inferInstance, inferInstance, D.Uo, D.openSubset_ne_bot, D.isIso_projection_morphismRestrict_open⟩

include D in

theorem chow : ∃ (X' P : Scheme.{u}) (π : X' ⟶ X) (j : X' ⟶ P) (q : P ⟶ Spec (CommRingCat.of A)),
    IsProper π ∧ Surjective π ∧ IsOpenImmersion j ∧ IsProper q ∧ j ≫ q = π ≫ f :=
  ⟨D.X', D.ιι.image, D.π, D.ιι.toImage, D.ιι.imageι ≫ D.prπ, inferInstance, inferInstance,
    inferInstance, inferInstance, by rw [← Category.assoc, Scheme.Hom.toImage_imageι, π_comp_f]⟩

end ChartData
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_exists_isProper_surjective_isOpenImmersion_isIntegral_isIso_morphismRestrict_of_isIntegral.SolCHint.ChartData"

end Step4
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_exists_isProper_surjective_isOpenImmersion_isIntegral_isIso_morphismRestrict_of_isIntegral.SolCHint.ChartData"

theorem exists_proper_birational_chow_cover {A : Type u} [CommRing A] [IsNoetherianRing A]
    {X : Scheme.{u}} [IsIntegral X] (f : X ⟶ Spec (CommRingCat.of A))
    [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f] :
    ∃ (X' P : Scheme.{u}) (π : X' ⟶ X) (j : X' ⟶ P) (q : P ⟶ Spec (CommRingCat.of A)),
      IsProper π ∧ Surjective π ∧ IsOpenImmersion j ∧ IsProper q ∧ j ≫ q = π ≫ f ∧
      IsIntegral X' ∧ IsIntegral P ∧ ∃ U : X.Opens, U ≠ ⊥ ∧ IsIso (π ∣_ U) := by
  haveI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  obtain ⟨D⟩ := nonempty_chartData f
  exact D.chow_lemma_birational

end SolCHint
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_exists_isProper_surjective_isOpenImmersion_isIntegral_isIso_morphismRestrict_of_isIntegral.SolCHint.ChartData FermatProofs.S_AlgebraicGeometry_exists_isProper_surjective_isOpenImmersion_isIntegral_isIso_morphismRestrict_of_isIntegral.SolCHint"

end
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_exists_isProper_surjective_isOpenImmersion_isIntegral_isIso_morphismRestrict_of_isIntegral.SolCHint.ChartData FermatProofs.S_AlgebraicGeometry_exists_isProper_surjective_isOpenImmersion_isIntegral_isIso_morphismRestrict_of_isIntegral.SolCHint"

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry in
theorem solution
    {A : Type u} [CommRing A] [IsNoetherianRing A]
    {X : Scheme.{u}} [IsIntegral X] (f : X ⟶ Spec (CommRingCat.of A))
    [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f] :
    ∃ (X' P : Scheme.{u}) (π : X' ⟶ X) (j : X' ⟶ P) (q : P ⟶ Spec (CommRingCat.of A)),
      IsProper π ∧ Surjective π ∧ IsOpenImmersion j ∧ IsProper q ∧ j ≫ q = π ≫ f ∧
      IsIntegral X' ∧ IsIntegral P ∧ ∃ U : X.Opens, U ≠ ⊥ ∧ IsIso (π ∣_ U) :=
  SolCHint.exists_proper_birational_chow_cover f
end S_AlgebraicGeometry_exists_isProper_surjective_isOpenImmersion_isIntegral_isIso_morphismRestrict_of_isIntegral
end FermatProofs
end
section
attribute [-instance] AlgebraicGeometry.ChowDatum.hι_closed AlgebraicGeometry.ChowDatumProj.hιN_closed AlgebraicGeometry.ChowDatumProj.hp_proper AlgebraicGeometry.ChowDatum.hp_isoU AlgebraicGeometry.ChowDatum.hp_proper AlgebraicGeometry.ProjSpace.algebraAway AlgebraicGeometry.ProjSpace.instIsProperProdOverπ AlgebraicGeometry.ChowDatumProj.hp_isoU AlgebraicGeometry.ProjSpace.isProper_π AlgebraicGeometry.ProjSpace.finiteType_mvPolynomial
attribute [-simp] AlgebraicGeometry.ChowDatumProj.mk.sizeOf_spec AlgebraicGeometry.ChowDatum.mk.sizeOf_spec AlgebraicGeometry.ChowDatumProj.mk.injEq AlgebraicGeometry.ChowDatum.mk.injEq

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

theorem AlgebraicGeometry.exists_isProper_surjective_isOpenImmersion_isIntegral_isIso_morphismRestrict_of_isIntegral
    {A : Type u} [CommRing A] [IsNoetherianRing A]
    {X : Scheme.{u}} [IsIntegral X] (f : X ⟶ Spec (CommRingCat.of A))
    [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f] :
    ∃ (X' P : Scheme.{u}) (π : X' ⟶ X) (j : X' ⟶ P) (q : P ⟶ Spec (CommRingCat.of A)),
      IsProper π ∧ Surjective π ∧ IsOpenImmersion j ∧ IsProper q ∧ j ≫ q = π ≫ f ∧
      IsIntegral X' ∧ IsIntegral P ∧ ∃ U : X.Opens, U ≠ ⊥ ∧ IsIso (π ∣_ U) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_exists_isProper_surjective_isOpenImmersion_isIntegral_isIso_morphismRestrict_of_isIntegral.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_exists_isProper_isIntegrallyClosed_stalk_isOpenImmersion_comp_eq_of_isSeparated
attribute [-instance] AlgebraicGeometry.ChowDatum.hι_closed AlgebraicGeometry.ChowDatumProj.hιN_closed AlgebraicGeometry.ChowDatumProj.hp_proper AlgebraicGeometry.ChowDatum.hp_isoU AlgebraicGeometry.ChowDatum.hp_proper AlgebraicGeometry.ProjSpace.algebraAway AlgebraicGeometry.ProjSpace.instIsProperProdOverπ AlgebraicGeometry.ChowDatumProj.hp_isoU AlgebraicGeometry.ProjSpace.isProper_π AlgebraicGeometry.ProjSpace.finiteType_mvPolynomial
attribute [-simp] AlgebraicGeometry.ChowDatumProj.mk.sizeOf_spec AlgebraicGeometry.ChowDatum.mk.sizeOf_spec AlgebraicGeometry.ChowDatumProj.mk.injEq AlgebraicGeometry.ChowDatum.mk.injEq

set_option autoImplicit false

p2m_open "CategoryTheory CategoryTheory.Limits AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_exists_isProper_isIntegrallyClosed_stalk_isOpenImmersion_comp_eq_of_isSeparated.AlgebraicGeometry TopologicalSpace"

universe u

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "IsProper morphismRestrict_ι Scheme.Hom QuasiCompact LocallyOfFiniteType Spec IsIntegral Scheme.Hom.stalkMap_comp Scheme IsOpenImmersion IsSeparated Scheme.homOfLE_ι_assoc Scheme.Hom.isoImage_hom_ι Scheme.Hom.isoOpensRange_hom_ι exists_isProper_surjective_isOpenImmersion_isIntegral_isIso_morphismRestrict_of_isIntegral exists_isFinite_isIntegrallyClosed_stalk_isIso_morphismRestrict_of_isIntegral"
namespace StalkMapIsoOfRestrict
p2m_open "AlgebraicGeometry"

theorem isIso_stalkMap_of_isIso_morphismRestrict {X Y : Scheme.{u}} (g : X ⟶ Y) (U : Y.Opens)
    [IsIso (g ∣_ U)] (x : X) (hx : g.base x ∈ U) : IsIso (g.stalkMap x) := by
  haveI : IsOpenImmersion ((g ⁻¹ᵁ U).ι ≫ g) := by
    rw [← morphismRestrict_ι]; infer_instance
  obtain ⟨x', rfl⟩ : ∃ x' : ↥((g ⁻¹ᵁ U : X.Opens) : Scheme.{u}), (g ⁻¹ᵁ U).ι x' = x :=
    ⟨⟨x, hx⟩, rfl⟩
  have h := Scheme.Hom.stalkMap_comp (g ⁻¹ᵁ U).ι g x'
  haveI i1 : IsIso (((g ⁻¹ᵁ U).ι ≫ g).stalkMap x') := inferInstance
  haveI i2 : IsIso ((g ⁻¹ᵁ U).ι.stalkMap x') := inferInstance
  rw [h] at i1
  exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ i2 i1

end AlgebraicGeometry.StalkMapIsoOfRestrict

open AlgebraicGeometry.StalkMapIsoOfRestrict in
theorem solution
    (k : Type u) [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k))
    [IsIntegral X] [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f]
    (hX : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) :
    ∃ (P : Scheme.{u}) (p : P ⟶ Spec (CommRingCat.of k)) (D : P.Opens)
      (τ : (D : Scheme.{u}) ⟶ X) (V : X.Opens) (ι : (V : Scheme.{u}) ⟶ (D : Scheme.{u})),
      IsProper p ∧ IsIntegral P ∧ (∀ y : P, IsIntegrallyClosed (P.presheaf.stalk y)) ∧
      IsProper τ ∧ τ ≫ f = D.ι ≫ p ∧
      Nonempty (V : Scheme.{u}) ∧ IsOpenImmersion ι ∧ ι ≫ τ = V.ι := by

  obtain ⟨X', Pt, π, j, q, hπ, -, hj, hq, hjq, hX', hPt, U, hU, hiso⟩ :=
    AlgebraicGeometry.exists_isProper_surjective_isOpenImmersion_isIntegral_isIso_morphismRestrict_of_isIntegral f
  haveI := hπ; haveI := hj; haveI := hq; haveI := hX'; haveI := hPt; haveI := hiso

  obtain ⟨P, ν, hPint, hPn, hνfin, -, -, hνiso⟩ :=
    AlgebraicGeometry.exists_isFinite_isIntegrallyClosed_stalk_isIso_morphismRestrict_of_isIntegral k q
  haveI := hPint; haveI := hνfin

  let U₀ : Pt.Opens := j.opensRange
  let D : P.Opens := ν ⁻¹ᵁ U₀
  let τ : (D : Scheme.{u}) ⟶ X := (ν ∣_ U₀) ≫ j.isoOpensRange.inv ≫ π

  let U₁ : Pt.Opens := j ''ᵁ (π ⁻¹ᵁ U)
  have hU₁ : ∀ z ∈ U₁, IsIntegrallyClosed (Pt.presheaf.stalk z) := by
    rintro _ ⟨y, hy, rfl⟩
    haveI : IsIso (π.stalkMap y) := isIso_stalkMap_of_isIso_morphismRestrict π U y hy
    haveI : IsIntegrallyClosed (X'.presheaf.stalk y) := by
      haveI := hX (π.base y)
      exact IsIntegrallyClosed.of_equiv (asIso (π.stalkMap y)).commRingCatIsoToRingEquiv
    exact IsIntegrallyClosed.of_equiv (asIso (j.stalkMap y)).symm.commRingCatIsoToRingEquiv
  haveI hνU₁ : IsIso (ν ∣_ U₁) := hνiso U₁ hU₁
  have hle : ν ⁻¹ᵁ U₁ ≤ D := by
    intro z hz
    show ν.base z ∈ U₀
    obtain ⟨y, -, hy⟩ := hz
    exact ⟨y, hy⟩

  let ι : (U : Scheme.{u}) ⟶ (D : Scheme.{u}) :=
    inv (π ∣_ U) ≫ (j.isoImage (π ⁻¹ᵁ U)).hom ≫ inv (ν ∣_ U₁) ≫ P.homOfLE hle
  refine ⟨P, ν ≫ q, D, τ, U, ι, inferInstance, hPint, hPn, inferInstance, ?_, ?_, inferInstance, ?_⟩
  ·
    simp only [τ, Category.assoc]
    rw [← hjq, j.isoOpensRange_inv_comp_assoc, ← Category.assoc, morphismRestrict_ι, Category.assoc]
  ·
    have : (U : Set X).Nonempty := by
      rw [Set.nonempty_iff_ne_empty]
      intro h
      exact hU (TopologicalSpace.Opens.ext (h.trans TopologicalSpace.Opens.coe_bot.symm))
    obtain ⟨x, hx⟩ := this
    exact ⟨⟨x, hx⟩⟩
  ·
    rw [← cancel_epi (π ∣_ U)]
    have hm : (j.isoImage (π ⁻¹ᵁ U)).hom ≫ inv (ν ∣_ U₁) ≫ P.homOfLE hle ≫ (ν ∣_ U₀) =
        (π ⁻¹ᵁ U).ι ≫ j.isoOpensRange.hom := by
      rw [← cancel_mono U₀.ι]
      simp only [Category.assoc, morphismRestrict_ι]
      rw [Scheme.homOfLE_ι_assoc, ← morphismRestrict_ι, IsIso.inv_hom_id_assoc,
        Scheme.Hom.isoImage_hom_ι]
      simp only [U₀, Scheme.Hom.isoOpensRange_hom_ι]
    simp only [ι, τ, Category.assoc, IsIso.hom_inv_id_assoc]
    rw [← Category.assoc (j.isoImage _).hom, ← Category.assoc ((j.isoImage _).hom ≫ _),
      ← Category.assoc (((j.isoImage _).hom ≫ _) ≫ _)]
    simp only [Category.assoc] at hm ⊢
    rw [reassoc_of% hm, Iso.hom_inv_id_assoc, morphismRestrict_ι]
end S_AlgebraicGeometry_exists_isProper_isIntegrallyClosed_stalk_isOpenImmersion_comp_eq_of_isSeparated
end FermatProofs
end
section
attribute [-instance] AlgebraicGeometry.ChowDatum.hι_closed AlgebraicGeometry.ChowDatumProj.hιN_closed AlgebraicGeometry.ChowDatumProj.hp_proper AlgebraicGeometry.ChowDatum.hp_isoU AlgebraicGeometry.ChowDatum.hp_proper AlgebraicGeometry.ProjSpace.algebraAway AlgebraicGeometry.ProjSpace.instIsProperProdOverπ AlgebraicGeometry.ChowDatumProj.hp_isoU AlgebraicGeometry.ProjSpace.isProper_π AlgebraicGeometry.ProjSpace.finiteType_mvPolynomial
attribute [-simp] AlgebraicGeometry.ChowDatumProj.mk.sizeOf_spec AlgebraicGeometry.ChowDatum.mk.sizeOf_spec AlgebraicGeometry.ChowDatumProj.mk.injEq AlgebraicGeometry.ChowDatum.mk.injEq

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

theorem AlgebraicGeometry.exists_isProper_isIntegrallyClosed_stalk_isOpenImmersion_comp_eq_of_isSeparated
    (k : Type u) [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k))
    [IsIntegral X] [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f]
    (hX : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) :
    ∃ (P : Scheme.{u}) (p : P ⟶ Spec (CommRingCat.of k)) (D : P.Opens)
      (τ : (D : Scheme.{u}) ⟶ X) (V : X.Opens) (ι : (V : Scheme.{u}) ⟶ (D : Scheme.{u})),
      IsProper p ∧ IsIntegral P ∧ (∀ y : P, IsIntegrallyClosed (P.presheaf.stalk y)) ∧
      IsProper τ ∧ τ ≫ f = D.ι ≫ p ∧
      Nonempty (V : Scheme.{u}) ∧ IsOpenImmersion ι ∧ ι ≫ τ = V.ι := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_exists_isProper_isIntegrallyClosed_stalk_isOpenImmersion_comp_eq_of_isSeparated.solution
end
section
namespace FermatProofs.S_Ideal_exists_valuationSubring_valuation_lt_one_iff_mem_of_finiteType

set_option autoImplicit false

universe u v w

open scoped nonZeroDivisors

namespace Ideal
p2m_export "Ideal" "height Quotient.eq_zero_iff_mem mul_mem_right Quotient.mkₐ span_empty image_subset_nonunits_valuationSubring primeCompl span primeCompl_le_nonZeroDivisors isPrime_bot isDomain comap_isPrime Quotient.isDomain Quotient.mk exists_minimalPrimes_le span_singleton_le_iff_mem height_le_one_of_isPrincipal_of_mem_minimalPrimes FG ext height_eq_zero_iff IsPrime span_le comap Quotient.mkₐ_eq_mk subset_span Quotient.mk_surjective span_eq_bot height_add_ringKrullDim_quotient_eq_ringKrullDim_of_finiteType"
namespace PrimeDivisorCentre
p2m_open "Ideal"

theorem exists_valuationSubring_centre {B : Type*} [CommRing B] [IsDomain B] {K : Type*} [Field K]
    [Algebra B K] [IsFractionRing B K] (Q : Ideal B) [Q.IsPrime] :
    ∃ V : ValuationSubring K, (∀ b : B, algebraMap B K b ∈ V) ∧
      ∀ b : B, V.valuation (algebraMap B K b) < 1 ↔ b ∈ Q := by
  classical
  let L : Subalgebra B K :=
    Localization.subalgebra.ofField K Q.primeCompl Q.primeCompl_le_nonZeroDivisors
  haveI : IsLocalization.AtPrime L Q :=
    Localization.subalgebra.isLocalization_ofField K Q.primeCompl Q.primeCompl_le_nonZeroDivisors
  haveI hLloc : IsLocalRing L := IsLocalization.AtPrime.isLocalRing L Q
  have hne : (IsLocalRing.maximalIdeal L : Ideal L.toSubring) ≠ ⊤ :=
    (IsLocalRing.maximalIdeal.isMaximal L).ne_top
  obtain ⟨V, hLV, hnon⟩ :=
    Ideal.image_subset_nonunits_valuationSubring (A := L.toSubring) (IsLocalRing.maximalIdeal L) hne
  refine ⟨V, fun b => hLV (algebraMap B L b).2, fun b => ?_⟩
  have hcoe : ((algebraMap B L b : L) : K) = algebraMap B K b := rfl
  constructor
  · intro hlt
    by_contra hb
    have hu : IsUnit (algebraMap B L b) := IsLocalization.map_units L (⟨b, hb⟩ : Q.primeCompl)
    have hu' : IsUnit (⟨algebraMap B K b, hLV (algebraMap B L b).2⟩ : V) := by
      obtain ⟨u, hu⟩ := hu
      refine ⟨⟨⟨(u.1 : K), hLV u.1.2⟩, ⟨(u.2 : K), hLV u.2.2⟩, ?_, ?_⟩, ?_⟩
      · exact Subtype.ext (by
          change ((u.1 : L) : K) * ((u.2 : L) : K) = 1
          rw [← Subalgebra.coe_mul, u.3]; rfl)
      · exact Subtype.ext (by
          change ((u.2 : L) : K) * ((u.1 : L) : K) = 1
          rw [← Subalgebra.coe_mul, u.4]; rfl)
      · exact Subtype.ext (by change ((u : L) : K) = _; rw [hu]; exact hcoe)
    have h1 := (V.valuation_eq_one_iff _).mp hu'
    change V.valuation (algebraMap B K b) = 1 at h1
    exact (lt_irrefl _) (h1 ▸ hlt)
  · intro hb
    have hmem : algebraMap B L b ∈ IsLocalRing.maximalIdeal L :=
      (IsLocalization.AtPrime.to_map_mem_maximal_iff L Q b).mpr hb
    have : algebraMap B K b ∈ V.nonunits := hnon ⟨algebraMap B L b, hmem, rfl⟩
    exact (ValuationSubring.mem_nonunits_iff V).mp this

theorem eq_of_one_add_eq_natCast_succ {x : WithBot ℕ∞} {d : ℕ}
    (h : (1 : WithBot ℕ∞) + x = ((d + 1 : ℕ) : WithBot ℕ∞)) : x = (d : WithBot ℕ∞) := by
  rw [← WithBot.coe_natCast] at h
  induction x using WithBot.recBotCoe with
  | bot => rw [WithBot.add_bot] at h; exact absurd h WithBot.bot_ne_coe
  | coe y =>
    rw [← WithBot.coe_one, ← WithBot.coe_add, WithBot.coe_inj] at h
    induction y using ENat.recTopCoe with
    | top =>
      exfalso
      have h1 : (1 : ℕ∞) + ⊤ = ⊤ := by simp
      rw [h1] at h
      exact ENat.top_ne_coe _ h
    | coe m =>
      have h' : ((1 + m : ℕ) : ℕ∞) = ((d + 1 : ℕ) : ℕ∞) := by rw [← h]; push_cast; rfl
      have : 1 + m = d + 1 := by exact_mod_cast h'
      have hm : m = d := by omega
      subst hm; rfl

theorem exists_ringKrullDim_eq_natCast (k : Type u) [Field k] (A : Type v) [CommRing A]
    [IsDomain A] [Algebra k A] [Algebra.FiniteType k A] :
    ∃ n : ℕ, ringKrullDim A = (n : WithBot ℕ∞) := by
  have h := Algebra.ringKrullDim_eq_toENat_trdeg_of_finiteType k A
  have hfin : Algebra.trdeg k A < Cardinal.aleph0 := trdeg_lt_aleph0_of_finiteType
  obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.mp hfin
  refine ⟨n, ?_⟩
  rw [h, hn]
  simp

theorem trdeg_eq_natCast_of_ringKrullDim_eq (k : Type u) [Field k] (A : Type v) [CommRing A]
    [IsDomain A] [Algebra k A] [Algebra.FiniteType k A] {n : ℕ}
    (h : ringKrullDim A = (n : WithBot ℕ∞)) : Algebra.trdeg k A = n := by
  have h1 := Algebra.ringKrullDim_eq_toENat_trdeg_of_finiteType k A
  rw [h] at h1
  have h2 : Cardinal.toENat (Algebra.trdeg k A) = n := by
    have : ((n : ℕ∞) : WithBot ℕ∞) = (Cardinal.toENat (Algebra.trdeg k A) : WithBot ℕ∞) := by
      rw [← h1]; rfl
    exact_mod_cast this.symm
  exact (Cardinal.toENat_eq_natCast).mp h2

theorem exists_algebraicIndependent_of_ringKrullDim_eq (k : Type u) [Field k] (C : Type v)
    [CommRing C] [IsDomain C] [Algebra k C] [Algebra.FiniteType k C] {d : ℕ}
    (h : ringKrullDim C = (d : WithBot ℕ∞)) :
    ∃ x : Fin d → C, AlgebraicIndependent k x := by
  classical
  haveI : FaithfulSMul k C :=
    (faithfulSMul_iff_algebraMap_injective k C).mpr (algebraMap k C).injective
  have htr : Algebra.trdeg k C = d := trdeg_eq_natCast_of_ringKrullDim_eq k C h
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis k C
  have hcard : Cardinal.mk s = d := by rw [hs.cardinalMk_eq_trdeg, htr]
  have hfin : (s : Set C).Finite := by
    rw [← Cardinal.lt_aleph0_iff_set_finite, hcard]
    exact Cardinal.natCast_lt_aleph0
  haveI : Fintype s := hfin.fintype
  have hcard' : Fintype.card s = d := by
    have : Cardinal.mk s = Fintype.card s := Cardinal.mk_fintype s
    rw [this] at hcard
    exact_mod_cast hcard
  let e : s ≃ Fin d := Fintype.equivFinOfCardEq hcard'
  exact ⟨fun i => ((e.symm i : s) : C), hs.1.comp _ e.symm.injective⟩

section Main

variable (k : Type u) [Field k] {A : Type v} [CommRing A] [IsDomain A] [Algebra k A]
  [Algebra.FiniteType k A]
  (K : Type w) [Field K] [Algebra A K] [IsFractionRing A K] [Algebra k K] [IsScalarTower k A K]

theorem main (p : Ideal A) [hp : p.IsPrime] (hp0 : p ≠ ⊥) :
    ∃ (O : ValuationSubring K) (d : ℕ) (f : Fin d → K),
      O ≠ ⊤ ∧ (∀ a : A, algebraMap A K a ∈ O) ∧
      (∀ a : A, O.valuation (algebraMap A K a) < 1 ↔ a ∈ p) ∧
      ((d + 1 : ℕ) : WithBot ℕ∞) = ringKrullDim A ∧
      (∀ i, f i ∈ O) ∧
      ∀ Q : MvPolynomial (Fin d) k, O.valuation (MvPolynomial.aeval f Q) < 1 → Q = 0 := by
  classical
  have hinjA : Function.Injective (algebraMap A K) := IsFractionRing.injective A K
  haveI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A

  obtain ⟨n, hn⟩ := exists_ringKrullDim_eq_natCast k A
  have hn1 : 1 ≤ n := by
    have hpos : 0 < ringKrullDim A := by
      rw [ringKrullDim, Order.krullDim_pos_iff]
      refine ⟨⟨⊥, Ideal.isPrime_bot⟩, ⟨p, hp⟩, ?_⟩
      change (⊥ : Ideal A) < p
      exact bot_lt_iff_ne_bot.mpr hp0
    rw [hn] at hpos
    have : (0 : ℕ) < n := by exact_mod_cast hpos
    omega
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := ⟨n - 1, by omega⟩

  obtain ⟨V, hAV, hVcen⟩ := exists_valuationSubring_centre (K := K) p
  obtain ⟨s, hs⟩ := (IsNoetherian.noetherian p : p.FG)
  have hsne : s.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    apply hp0
    rw [← hs, Finset.coe_empty]
    exact Ideal.span_empty
  obtain ⟨a₁, ha₁s, ha₁max⟩ :=
    s.exists_max_image (fun a => V.valuation (algebraMap A K a)) hsne
  have hsp : ∀ a ∈ s, a ∈ p := fun a ha => hs ▸ Ideal.subset_span ha
  have ha₁p : a₁ ∈ p := hsp a₁ ha₁s
  have ha₁0 : a₁ ≠ 0 := by
    intro h0
    apply hp0
    rw [← hs, Ideal.span_eq_bot]
    intro a ha
    have hle := ha₁max a ha
    rw [h0, map_zero, Valuation.map_zero, le_zero_iff, Valuation.zero_iff] at hle
    exact hinjA (by rw [hle, map_zero])
  set α₁ : K := algebraMap A K a₁ with hα₁
  have hα₁0 : α₁ ≠ 0 := fun h => ha₁0 (hinjA (by rw [← hα₁, h, map_zero]))
  have hα₁lt : V.valuation α₁ < 1 := (hVcen a₁).mpr ha₁p

  let T : Finset K := s.image fun a => algebraMap A K a / α₁
  let B : Subalgebra A K := Algebra.adjoin A (T : Set K)
  have hAB : ∀ a : A, algebraMap A K a ∈ B := fun a => B.algebraMap_mem a
  have hTV : (T : Set K) ⊆ V := by
    intro x hx
    rw [Finset.mem_coe, Finset.mem_image] at hx
    obtain ⟨a, ha, rfl⟩ := hx
    apply V.mem_of_valuation_le_one
    rw [Valuation.map_div]
    exact div_le_one_of_le₀ (ha₁max a ha) zero_le'
  let SV : Subalgebra A K :=
    { V.toSubring with
      algebraMap_mem' := fun a => hAV a }
  have hBV : B ≤ SV := Algebra.adjoin_le hTV
  have hBV' : ∀ x : B, (x : K) ∈ V := fun x => hBV x.2

  haveI : Algebra.FiniteType A B :=
    (Subalgebra.fg_iff_finiteType _).mp (Subalgebra.fg_adjoin_finset T)
  haveI : IsScalarTower k A B :=
    IsScalarTower.of_algebraMap_eq fun r => Subtype.ext (IsScalarTower.algebraMap_apply k A K r)
  haveI hBft : Algebra.FiniteType k B := Algebra.FiniteType.trans (inferInstance) (S := A) inferInstance
  haveI : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing k B
  have hinjAB : Function.Injective (algebraMap A B) := by
    intro a b hab
    apply hinjA
    have := congrArg (fun x : B => (x : K)) hab
    exact this
  haveI : FaithfulSMul A B := (faithfulSMul_iff_algebraMap_injective A B).mpr hinjAB
  haveI : FaithfulSMul k A :=
    (faithfulSMul_iff_algebraMap_injective k A).mpr (algebraMap k A).injective
  haveI : Algebra.IsAlgebraic A K := IsLocalization.isAlgebraic K (nonZeroDivisors A)
  haveI : Algebra.IsAlgebraic A B :=
    Algebra.IsAlgebraic.of_injective B.val Subtype.val_injective
  have htrB : Algebra.trdeg k B = (d + 1 : ℕ) := by
    have h1 := lift_trdeg_add_eq k A B
    rw [trdeg_eq_zero (R := A) (A := B), trdeg_eq_natCast_of_ringKrullDim_eq k A hn] at h1
    simp only [Cardinal.lift_natCast, Cardinal.lift_zero, add_zero] at h1
    exact (Cardinal.lift_eq_nat_iff.mp h1.symm)
  have hdimB : ringKrullDim B = ((d + 1 : ℕ) : WithBot ℕ∞) := by
    rw [Algebra.ringKrullDim_eq_toENat_trdeg_of_finiteType k B, htrB]
    simp

  let ψ : B →+* V := (B.val : B →ₐ[A] K).toRingHom.codRestrict V hBV'
  let Q₁ : Ideal B := (IsLocalRing.maximalIdeal V).comap ψ
  haveI : Q₁.IsPrime := Ideal.comap_isPrime ψ _
  have hQ₁ : ∀ x : B, x ∈ Q₁ ↔ V.valuation (x : K) < 1 := by
    intro x
    change ψ x ∈ IsLocalRing.maximalIdeal V ↔ _
    rw [ValuationSubring.valuation_lt_one_iff]
    rfl
  let b₁ : B := algebraMap A B a₁
  have hb₁K : (b₁ : K) = α₁ := rfl
  have hb₁0 : b₁ ≠ 0 := fun h => hα₁0 (by rw [← hb₁K, h]; rfl)
  have hb₁Q₁ : b₁ ∈ Q₁ := (hQ₁ b₁).mpr (by rw [hb₁K]; exact hα₁lt)
  let I : Ideal B := Ideal.span {b₁}
  have hIQ₁ : I ≤ Q₁ := (Ideal.span_singleton_le_iff_mem _).mpr hb₁Q₁
  obtain ⟨Q, hQmin, hQQ₁⟩ := Ideal.exists_minimalPrimes_le hIQ₁
  haveI hQ : Q.IsPrime := hQmin.1.1
  have hIQ : I ≤ Q := hQmin.1.2
  have hb₁Q : b₁ ∈ Q := hIQ (Ideal.subset_span rfl)

  have hQht : Q.height = 1 := by
    have hle : Q.height ≤ 1 := Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes I Q hQmin
    have hne : Q.height ≠ 0 := by
      intro h0
      rw [Ideal.height_eq_zero_iff, IsDomain.minimalPrimes_eq_singleton_bot,
        Set.mem_singleton_iff] at h0
      apply hb₁0
      have : b₁ ∈ (⊥ : Ideal B) := h0 ▸ hb₁Q
      exact this
    exact le_antisymm hle (ENat.one_le_iff_ne_zero.mpr hne)

  have hQA : ∀ a : A, algebraMap A B a ∈ Q ↔ a ∈ p := by
    intro a
    constructor
    · intro ha
      have h1 : V.valuation ((algebraMap A B a : B) : K) < 1 := (hQ₁ _).mp (hQQ₁ ha)
      exact (hVcen a).mp h1
    · intro ha
      have hpI : p ≤ I.comap (algebraMap A B) := by
        rw [← hs, Ideal.span_le]
        intro a' ha'
        change algebraMap A B a' ∈ I
        have hq : algebraMap A K a' / α₁ ∈ B :=
          Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ ha'))
        have hfac : algebraMap A B a' = b₁ * ⟨_, hq⟩ := by
          apply Subtype.ext
          change algebraMap A K a' = α₁ * (algebraMap A K a' / α₁)
          rw [mul_div_cancel₀ _ hα₁0]
        rw [hfac]
        exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
      exact hIQ (hpI ha)

  have hdimBQ : ringKrullDim (B ⧸ Q) = (d : WithBot ℕ∞) := by
    have h := Ideal.height_add_ringKrullDim_quotient_eq_ringKrullDim_of_finiteType k Q
    rw [hdimB, hQht] at h
    exact eq_of_one_add_eq_natCast_succ (by simpa using h)
  haveI : IsDomain (B ⧸ Q) := Ideal.Quotient.isDomain Q
  obtain ⟨x, hx⟩ := exists_algebraicIndependent_of_ringKrullDim_eq k (B ⧸ Q) hdimBQ
  let g : Fin d → B := fun i => (Ideal.Quotient.mk_surjective (x i)).choose
  have hg : ∀ i, Ideal.Quotient.mk Q (g i) = x i := fun i =>
    (Ideal.Quotient.mk_surjective (x i)).choose_spec
  let f : Fin d → K := fun i => (g i : K)

  obtain ⟨O, hBO, hOcen⟩ := exists_valuationSubring_centre (K := K) Q
  have hBO' : ∀ y : B, (y : K) ∈ O := hBO
  have hOcen' : ∀ y : B, O.valuation (y : K) < 1 ↔ y ∈ Q := hOcen
  refine ⟨O, d, f, ?_, fun a => hBO' (algebraMap A B a), fun a => ?_, hn.symm, fun i => hBO' _, ?_⟩
  ·
    intro htop
    have hlt : O.valuation α₁ < 1 := (hOcen' b₁).mpr hb₁Q
    have hmem : α₁⁻¹ ∈ O := htop ▸ ValuationSubring.mem_top _
    have hle : O.valuation α₁⁻¹ ≤ 1 := O.valuation_le_one_iff _ |>.mpr hmem
    rw [Valuation.map_inv, inv_le_one₀ ((Valuation.pos_iff _).mpr hα₁0)] at hle
    exact (not_le.mpr hlt) hle
  ·
    rw [← hQA a, ← hOcen' (algebraMap A B a)]
    rfl
  ·
    intro P hP
    have hval : MvPolynomial.aeval f P = ((MvPolynomial.aeval g P : B) : K) := by
      have := MvPolynomial.comp_aeval_apply g (IsScalarTower.toAlgHom k B K) P
      exact this.symm
    rw [hval] at hP
    have hmemQ : MvPolynomial.aeval g P ∈ Q := (hOcen' _).mp hP
    have hzero : MvPolynomial.aeval x P = 0 := by
      have h1 : Ideal.Quotient.mkₐ k Q (MvPolynomial.aeval g P) = MvPolynomial.aeval x P := by
        rw [MvPolynomial.comp_aeval_apply]
        have hfun : (fun i => Ideal.Quotient.mkₐ k Q (g i)) = x := funext hg
        rw [hfun]
      rw [← h1, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
      exact hmemQ
    exact hx (by rw [hzero, map_zero])

end Main

end Ideal.PrimeDivisorCentre

open Ideal.PrimeDivisorCentre in

theorem solution
    (k : Type u) [Field k] {A : Type v} [CommRing A] [IsDomain A] [Algebra k A]
    [Algebra.FiniteType k A]
    (K : Type w) [Field K] [Algebra A K] [IsFractionRing A K] [Algebra k K] [IsScalarTower k A K]
    (p : Ideal A) [p.IsPrime] (hp : p ≠ ⊥) :
    ∃ (O : ValuationSubring K) (d : ℕ) (f : Fin d → K),
      O ≠ ⊤ ∧ (∀ a : A, algebraMap A K a ∈ O) ∧
      (∀ a : A, O.valuation (algebraMap A K a) < 1 ↔ a ∈ p) ∧
      ((d + 1 : ℕ) : WithBot ℕ∞) = ringKrullDim A ∧
      (∀ i, f i ∈ O) ∧
      ∀ Q : MvPolynomial (Fin d) k, O.valuation (MvPolynomial.aeval f Q) < 1 → Q = 0 :=
  Ideal.PrimeDivisorCentre.main k K p hp
end S_Ideal_exists_valuationSubring_valuation_lt_one_iff_mem_of_finiteType
end FermatProofs
end
section

set_option autoImplicit false

universe u v w

theorem Ideal.exists_valuationSubring_valuation_lt_one_iff_mem_of_finiteType
    (k : Type u) [Field k] {A : Type v} [CommRing A] [IsDomain A] [Algebra k A]
    [Algebra.FiniteType k A]
    (K : Type w) [Field K] [Algebra A K] [IsFractionRing A K] [Algebra k K] [IsScalarTower k A K]
    (p : Ideal A) [p.IsPrime] (hp : p ≠ ⊥) :
    ∃ (O : ValuationSubring K) (d : ℕ) (f : Fin d → K),
      O ≠ ⊤ ∧ (∀ a : A, algebraMap A K a ∈ O) ∧
      (∀ a : A, O.valuation (algebraMap A K a) < 1 ↔ a ∈ p) ∧
      ((d + 1 : ℕ) : WithBot ℕ∞) = ringKrullDim A ∧
      (∀ i, f i ∈ O) ∧
      ∀ Q : MvPolynomial (Fin d) k, O.valuation (MvPolynomial.aeval f Q) < 1 → Q = 0 := by p2m_exact_reverting @_root_.FermatProofs.S_Ideal_exists_valuationSubring_valuation_lt_one_iff_mem_of_finiteType.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_exists_isProper_notMem_ringKrullDim_stalk_eq_one_of_not_isProper
attribute [-instance] AlgebraicGeometry.ChowDatum.hι_closed AlgebraicGeometry.ChowDatumProj.hιN_closed AlgebraicGeometry.ChowDatumProj.hp_proper AlgebraicGeometry.ChowDatum.hp_isoU AlgebraicGeometry.ChowDatum.hp_proper AlgebraicGeometry.ProjSpace.algebraAway AlgebraicGeometry.ProjSpace.instIsProperProdOverπ AlgebraicGeometry.ChowDatumProj.hp_isoU AlgebraicGeometry.ProjSpace.isProper_π AlgebraicGeometry.ProjSpace.finiteType_mvPolynomial
attribute [-simp] AlgebraicGeometry.ChowDatumProj.mk.sizeOf_spec AlgebraicGeometry.ChowDatum.mk.sizeOf_spec AlgebraicGeometry.ChowDatumProj.mk.injEq AlgebraicGeometry.ChowDatum.mk.injEq

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits TopologicalSpace Topology

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "IsOpenImmersion.lift Surjective IsOpenImmersion.of_comp Spec.map_comp_assoc Spec.map_apply IsProper morphismRestrict_ι Scheme.Opens.range_ι Scheme.Hom UniversallyClosed QuasiCompact Scheme.topIso LocallyOfFiniteType Spec IsIntegral Spec.map Scheme IsAffineOpen.fromSpecStalk Scheme.Hom.appTop IsOpenImmersion functionField_isFractionRing_of_isAffineOpen IsSeparated exists_isAffineOpen_mem_and_subset Scheme.Hom.isoImage_inv_ι morphismRestrict_ι_assoc isAffineOpen_top UniversallyClosed.of_comp_surjective IsAffineOpen genericPoint_eq_bot_of_affine Scheme.Opens Scheme.Hom.isoOpensRange_hom_ι IsOpenImmersion.lift_fac Scheme.Hom.comp_apply Scheme.Hom.appLE Scheme.ΓSpecIso exists_isProper_ringKrullDim_stalk_eq_one_of_valuationSubring_functionField exists_isFinite_isIntegrallyClosed_stalk_isIso_morphismRestrict_of_isIntegral topologicalKrullDim_eq_ringKrullDim_of_isAffineOpen_of_isIntegral"
namespace RosenlichtL2
p2m_open "AlgebraicGeometry"

theorem exists_notMem {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k))
    [IsIntegral X] [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f]
    (hX : ¬ IsProper f)
    {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k)) [IsProper p]
    (D : P.Opens) (τ : (D : Scheme.{u}) ⟶ X) [IsProper τ] (hτ : τ ≫ f = D.ι ≫ p)
    (V : X.Opens) [hV : Nonempty (V : Scheme.{u})] (ι : (V : Scheme.{u}) ⟶ (D : Scheme.{u}))
    (hτι : ι ≫ τ = V.ι) :
    ∃ x : P, x ∉ D := by
  by_contra hall
  have hTopDegree : D = ⊤ := top_unique fun x _ => by
    by_contra hx
    exact hall ⟨x, hx⟩

  haveI : IsIso D.ι := by
    rw [hTopDegree]
    exact inferInstanceAs (IsIso (Scheme.topIso P).hom)
  haveI : IsProper (D.ι ≫ p) := inferInstance
  haveI : IsProper (τ ≫ f) := hτ ▸ inferInstance

  haveI : Surjective τ := by
    refine ⟨fun y => ?_⟩
    have hcl : IsClosed (Set.range τ.base) :=
      τ.isClosedMap.isClosed_range
    have hdense : Dense (Set.range τ.base) := by
      have hVsub : (V : Set X) ⊆ Set.range τ.base := by
        intro z hz
        refine ⟨ι.base ⟨z, hz⟩, ?_⟩
        change (ι ≫ τ).base ⟨z, hz⟩ = z
        rw [hτι]
        rfl
      have hVne : (V : Set X).Nonempty := by
        obtain ⟨v⟩ := hV
        exact ⟨v.1, v.2⟩
      have hVdense : Dense (V : Set X) := V.2.dense hVne
      exact hVdense.mono hVsub
    have : Set.range τ.base = Set.univ := by
      rw [← hcl.closure_eq, hdense.closure_eq]
    obtain ⟨z, hz⟩ := (Set.eq_univ_iff_forall.mp this) y
    exact ⟨z, hz⟩
  haveI : UniversallyClosed f := UniversallyClosed.of_comp_surjective τ f
  exact hX ⟨⟩

section Charts

variable {k : Type u} [Field k]

noncomputable abbrev chartAlgebra {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k))
    (U : X.Opens) : Algebra k Γ(X, U) :=
  ((f.appLE ⊤ U le_top).hom.comp (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom).toAlgebra

theorem chart_finiteType {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k))
    [LocallyOfFiniteType f] {U : X.Opens} (hU : IsAffineOpen U) :
    letI := chartAlgebra f U
    Algebra.FiniteType k Γ(X, U) := by
  have h1 : (f.appLE ⊤ U le_top).hom.FiniteType :=
    f.finiteType_appLE (isAffineOpen_top _) hU le_top
  have h2 : (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom.FiniteType :=
    RingHom.FiniteType.of_surjective _
      (Scheme.ΓSpecIso (CommRingCat.of k)).commRingCatIsoToRingEquiv.symm.surjective
  exact h1.comp h2

noncomputable abbrev functionFieldAlgebraOverBase {X : Scheme.{u}} [IsIntegral X] (f : X ⟶ Spec (CommRingCat.of k)) :
    Algebra k X.functionField :=
  ((X.presheaf.germ ⊤ (genericPoint X) trivial).hom.comp
    (f.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom)).toAlgebra

theorem isScalarTower_chart_functionField {X : Scheme.{u}} [IsIntegral X] (f : X ⟶ Spec (CommRingCat.of k))
    (U : X.Opens) [Nonempty U] :
    letI := chartAlgebra f U
    letI := functionFieldAlgebraOverBase f
    IsScalarTower k Γ(X, U) X.functionField := by
  letI := chartAlgebra f U
  letI := functionFieldAlgebraOverBase f
  refine IsScalarTower.of_algebraMap_eq' ?_
  change (X.presheaf.germ ⊤ (genericPoint X) trivial).hom.comp
      (f.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom) =
    (X.germToFunctionField U).hom.comp
      ((f.appLE ⊤ U le_top).hom.comp (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom)
  have hgerm : X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op ≫ X.germToFunctionField U =
      X.presheaf.germ ⊤ (genericPoint X) trivial :=
    X.presheaf.germ_res _ _ _
  simp only [Scheme.Hom.appLE, Scheme.Hom.appTop, ← RingHom.comp_assoc]
  congr 1
  rw [← hgerm]
  rfl

end Charts

theorem isIntegrallyClosed_stalk_of_isOpenImmersion {X Y : Scheme.{u}} (g : X ⟶ Y)
    [IsOpenImmersion g] (x : X)
    (h : IsIntegrallyClosed (Y.presheaf.stalk (g.base x))) :
    IsIntegrallyClosed (X.presheaf.stalk x) := by
  have e : Y.presheaf.stalk (g.base x) ≅ X.presheaf.stalk x := asIso (g.stalkMap x)
  exact IsIntegrallyClosed.of_equiv e.commRingCatIsoToRingEquiv

end AlgebraicGeometry.RosenlichtL2

open _root_.AlgebraicGeometry _root_.FermatProofs.S_AlgebraicGeometry_exists_isProper_notMem_ringKrullDim_stalk_eq_one_of_not_isProper.AlgebraicGeometry AlgebraicGeometry.RosenlichtL2 in

theorem solution
    (k : Type u) [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k))
    [IsIntegral X] [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f]
    (hX : ¬ IsProper f)
    {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k)) [IsProper p] [IsIntegral P]
    (hn : ∀ y : P, IsIntegrallyClosed (P.presheaf.stalk y))
    (D : P.Opens) (τ : (D : Scheme.{u}) ⟶ X) [IsProper τ] (hτ : τ ≫ f = D.ι ≫ p)
    (V : X.Opens) [Nonempty (V : Scheme.{u})] (ι : (V : Scheme.{u}) ⟶ (D : Scheme.{u}))
    [IsOpenImmersion ι] (hτι : ι ≫ τ = V.ι) :
    ∃ (P' : Scheme.{u}) (π : P' ⟶ P) (V' : X.Opens)
      (ι' : (V' : Scheme.{u}) ⟶ (π ⁻¹ᵁ D : Scheme.{u})),
      IsIntegral P' ∧ (∀ y : P', IsIntegrallyClosed (P'.presheaf.stalk y)) ∧ IsProper π ∧
      Nonempty (V' : Scheme.{u}) ∧ IsOpenImmersion ι' ∧ ι' ≫ (π ∣_ D) ≫ τ = V'.ι ∧
      ∃ w : P', w ∉ (π ⁻¹ᵁ D : Set P') ∧ ringKrullDim (P'.presheaf.stalk w) = 1 := by
  classical

  obtain ⟨x, hxD⟩ := exists_notMem f hX p D τ hτ V ι hτι
  obtain ⟨Ua, hUa, hxUa, -⟩ :=
    exists_isAffineOpen_mem_and_subset (X := P) (x := x) (U := ⊤) trivial
  haveI hUane : Nonempty Ua := ⟨⟨x, hxUa⟩⟩

  have hηD : genericPoint P ∈ D := by
    obtain ⟨v⟩ := (inferInstance : Nonempty (V : Scheme.{u}))
    have hmem : (ι.base v).1 ∈ (D : Set P) := (ι.base v).2
    exact ((genericPoint_spec P).mem_open_set_iff D.2).mpr ⟨_, Set.mem_univ _, hmem⟩
  have hxη : x ≠ genericPoint P := fun h => hxD (h ▸ hηD)
  set A := Γ(P, Ua) with hA
  let 𝔭 : PrimeSpectrum A := hUa.primeIdealOf ⟨x, hxUa⟩
  have h𝔭 : 𝔭.asIdeal ≠ ⊥ := by
    intro hbot
    apply hxη
    have h1 : hUa.primeIdealOf ⟨x, hxUa⟩ =
        hUa.primeIdealOf ⟨genericPoint P,
          ((genericPoint_spec P).mem_open_set_iff Ua.2).mpr ⟨x, Set.mem_univ _, hxUa⟩⟩ := by
      rw [hUa.primeIdealOf_genericPoint, genericPoint_eq_bot_of_affine]
      exact PrimeSpectrum.ext hbot
    have h2 := congrArg hUa.fromSpec h1
    rw [hUa.fromSpec_primeIdealOf, hUa.fromSpec_primeIdealOf] at h2
    exact h2

  letI algA : Algebra k A := chartAlgebra p Ua
  haveI : Algebra.FiniteType k A := chart_finiteType p hUa
  letI algK : Algebra k P.functionField := functionFieldAlgebraOverBase p
  haveI : IsScalarTower k A P.functionField := isScalarTower_chart_functionField p Ua
  haveI : IsFractionRing A P.functionField :=
    functionField_isFractionRing_of_isAffineOpen P Ua hUa
  haveI : 𝔭.asIdeal.IsPrime := 𝔭.2

  obtain ⟨O, d, g, hOtop, hAO, descentField1, hd, hgO, hind⟩ :=
    Ideal.exists_valuationSubring_valuation_lt_one_iff_mem_of_finiteType k P.functionField
      𝔭.asIdeal h𝔭

  let φ : A →+* O := (algebraMap A P.functionField).codRestrict O hAO
  have hφ : (algebraMap O P.functionField).comp φ = algebraMap A P.functionField := by
    ext a; rfl
  let ℓ₀ : Spec (CommRingCat.of O) ⟶ P := Spec.map (CommRingCat.ofHom φ) ≫ hUa.fromSpec
  have hℓ₀ : Spec.map (CommRingCat.ofHom (algebraMap O P.functionField)) ≫ ℓ₀ =
      P.fromSpecStalk (genericPoint P) := by
    have hη : genericPoint P ∈ Ua :=
      ((genericPoint_spec P).mem_open_set_iff Ua.2).mpr ⟨x, Set.mem_univ _, hxUa⟩
    rw [← hUa.fromSpecStalk_eq_fromSpecStalk hη, IsAffineOpen.fromSpecStalk]
    change Spec.map _ ≫ Spec.map _ ≫ hUa.fromSpec = _
    rw [← Spec.map_comp_assoc]
    congr 2
  have hℓ₀x : ℓ₀.base (IsLocalRing.closedPoint O) = x := by
    change hUa.fromSpec ((Spec.map (CommRingCat.ofHom φ)).base (IsLocalRing.closedPoint O)) = x
    have hpt : (Spec.map (CommRingCat.ofHom φ)).base (IsLocalRing.closedPoint O) = 𝔭 := by
      rw [Spec.map_apply]
      refine PrimeSpectrum.ext (Ideal.ext fun a => ?_)
      change φ a ∈ IsLocalRing.maximalIdeal O ↔ a ∈ 𝔭.asIdeal
      rw [ValuationSubring.valuation_lt_one_iff]
      exact descentField1 a
    rw [hpt]
    exact hUa.fromSpec_primeIdealOf ⟨x, hxUa⟩

  have hd' : ((d + 1 : ℕ) : WithBot ℕ∞) = topologicalKrullDim P := by
    rw [hd]
    exact (AlgebraicGeometry.topologicalKrullDim_eq_ringKrullDim_of_isAffineOpen_of_isIntegral p
      hUa ⟨x, hxUa⟩).symm
  have hind' : ∀ Q : MvPolynomial (Fin d) k,
      O.valuation (Q.eval₂ ((P.presheaf.germ ⊤ (genericPoint P) trivial).hom.comp
        (p.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom)) g) < 1 → Q = 0 := by
    intro Q hQ
    apply hind Q
    rwa [MvPolynomial.aeval_def]

  obtain ⟨P₁, β, U, s, ℓ, y', hP₁, hβ, hUne, hs, hsβ, hsrange, hℓβ, hℓy', hdim⟩ :=
    AlgebraicGeometry.exists_isProper_ringKrullDim_stalk_eq_one_of_valuationSubring_functionField
      k p O hOtop ℓ₀ hℓ₀ d hd' g hgO hind'
  haveI := hP₁
  haveI := hβ
  haveI := hs
  have hβy' : β.base y' = x := by
    rw [← hℓy', ← Scheme.Hom.comp_apply, hℓβ]
    exact hℓ₀x

  obtain ⟨P', ν, hP', hnorm, hfin, hsurj, hdimeq, hiso⟩ :=
    AlgebraicGeometry.exists_isFinite_isIntegrallyClosed_stalk_isIso_morphismRestrict_of_isIntegral
      k (β ≫ p)
  haveI := hP'
  haveI := hfin
  let π : P' ⟶ P := ν ≫ β
  haveI hπ : IsProper π := inferInstance

  obtain ⟨w, hw⟩ := hsurj y'
  have hwdim : ringKrullDim (P'.presheaf.stalk w) = 1 := by rw [hdimeq w, hw, hdim]
  have hwD : w ∉ (π ⁻¹ᵁ D : Set P') := by
    intro hmem
    apply hxD
    have : π.base w ∈ (D : Set P) := hmem
    rwa [show π.base w = x by
      change (ν ≫ β).base w = x
      rw [Scheme.Hom.comp_apply, hw, hβy']] at this

  let U₁ : P₁.Opens := s.opensRange
  have hU₁norm : ∀ z ∈ U₁, IsIntegrallyClosed (P₁.presheaf.stalk z) := by
    rintro z ⟨u, rfl⟩

    have h1 : IsIntegrallyClosed ((U : Scheme.{u}).presheaf.stalk u) :=
      isIntegrallyClosed_stalk_of_isOpenImmersion U.ι u (hn _)
    have e : (U : Scheme.{u}).presheaf.stalk u ≅ P₁.presheaf.stalk (s.base u) :=
      (asIso (s.stalkMap u)).symm
    exact IsIntegrallyClosed.of_equiv e.commRingCatIsoToRingEquiv
  haveI hisoU₁ : IsIso (ν ∣_ U₁) := hiso U₁ hU₁norm

  let t : (U : Scheme.{u}) ⟶ P' := s.isoOpensRange.hom ≫ inv (ν ∣_ U₁) ≫ (ν ⁻¹ᵁ U₁).ι
  haveI ht : IsOpenImmersion t := inferInstance
  have htπ : t ≫ π = U.ι := by
    change (s.isoOpensRange.hom ≫ inv (ν ∣_ U₁) ≫ (ν ⁻¹ᵁ U₁).ι) ≫ ν ≫ β = U.ι
    simp only [Category.assoc]
    rw [← morphismRestrict_ι_assoc, IsIso.inv_hom_id_assoc, ← Category.assoc,
      Scheme.Hom.isoOpensRange_hom_ι, hsβ]

  let jP : (V : Scheme.{u}) ⟶ P := ι ≫ D.ι
  haveI : IsOpenImmersion jP := inferInstance
  let W : (V : Scheme.{u}).Opens := jP ⁻¹ᵁ U
  let V' : X.Opens := V.ι ''ᵁ W

  have hV'ne : Nonempty (V' : Scheme.{u}) := by
    have hr : IsOpen (Set.range jP.base) := jP.isOpenEmbedding.isOpen_range
    have hrne : (Set.range jP.base).Nonempty := by
      obtain ⟨v⟩ := (inferInstance : Nonempty (V : Scheme.{u}))
      exact ⟨_, v, rfl⟩
    obtain ⟨z, hzU, ⟨v, rfl⟩⟩ := nonempty_preirreducible_inter U.2 hr hUne hrne
    have hvW : v ∈ W := hzU
    exact ⟨⟨V.ι.base v, ⟨v, hvW, rfl⟩⟩⟩
  let e : (V' : Scheme.{u}) ⟶ (W : Scheme.{u}) := (V.ι.isoImage W).inv
  have he : e ≫ W.ι ≫ V.ι = V'.ι := Scheme.Hom.isoImage_inv_ι V.ι W
  let ι'₀ : (V' : Scheme.{u}) ⟶ P' := e ≫ (jP ∣_ U) ≫ t
  haveI hι'₀ : IsOpenImmersion ι'₀ := inferInstance
  have hι'₀π : ι'₀ ≫ π = e ≫ W.ι ≫ jP := by
    change (e ≫ (jP ∣_ U) ≫ t) ≫ π = e ≫ W.ι ≫ jP
    simp only [Category.assoc]
    rw [htπ, morphismRestrict_ι]
  have hrange : Set.range ι'₀.base ⊆ Set.range (π ⁻¹ᵁ D).ι.base := by
    rintro _ ⟨y, rfl⟩
    rw [Scheme.Opens.range_ι]
    change π.base (ι'₀.base y) ∈ D
    rw [← Scheme.Hom.comp_apply, hι'₀π]
    change (D.ι.base (ι.base (W.ι.base (e.base y)))) ∈ D
    exact (ι.base (W.ι.base (e.base y))).2
  let ι' : (V' : Scheme.{u}) ⟶ (π ⁻¹ᵁ D : Scheme.{u}) := IsOpenImmersion.lift (π ⁻¹ᵁ D).ι ι'₀ hrange
  have hι'fac : ι' ≫ (π ⁻¹ᵁ D).ι = ι'₀ := IsOpenImmersion.lift_fac _ _ _
  have hι' : IsOpenImmersion ι' := by
    haveI : IsOpenImmersion (ι' ≫ (π ⁻¹ᵁ D).ι) := hι'fac ▸ hι'₀
    exact IsOpenImmersion.of_comp ι' (π ⁻¹ᵁ D).ι
  have hsec : ι' ≫ (π ∣_ D) ≫ τ = V'.ι := by
    have h1 : ι' ≫ (π ∣_ D) = e ≫ W.ι ≫ ι := by
      rw [← cancel_mono D.ι]
      simp only [Category.assoc]
      rw [morphismRestrict_ι, ← Category.assoc ι', hι'fac, hι'₀π]
    rw [← Category.assoc, h1]
    simp only [Category.assoc]
    rw [hτι]
    exact he

  exact ⟨P', π, V', ι', hP', hnorm, hπ, hV'ne, hι', hsec, w, hwD, hwdim⟩
end S_AlgebraicGeometry_exists_isProper_notMem_ringKrullDim_stalk_eq_one_of_not_isProper
end FermatProofs
end
section
attribute [-instance] AlgebraicGeometry.ChowDatum.hι_closed AlgebraicGeometry.ChowDatumProj.hιN_closed AlgebraicGeometry.ChowDatumProj.hp_proper AlgebraicGeometry.ChowDatum.hp_isoU AlgebraicGeometry.ChowDatum.hp_proper AlgebraicGeometry.ProjSpace.algebraAway AlgebraicGeometry.ProjSpace.instIsProperProdOverπ AlgebraicGeometry.ChowDatumProj.hp_isoU AlgebraicGeometry.ProjSpace.isProper_π AlgebraicGeometry.ProjSpace.finiteType_mvPolynomial
attribute [-simp] AlgebraicGeometry.ChowDatumProj.mk.sizeOf_spec AlgebraicGeometry.ChowDatum.mk.sizeOf_spec AlgebraicGeometry.ChowDatumProj.mk.injEq AlgebraicGeometry.ChowDatum.mk.injEq

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

theorem AlgebraicGeometry.exists_isProper_notMem_ringKrullDim_stalk_eq_one_of_not_isProper
    (k : Type u) [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k))
    [IsIntegral X] [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f]
    (hX : ¬ IsProper f)
    {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k)) [IsProper p] [IsIntegral P]
    (hn : ∀ y : P, IsIntegrallyClosed (P.presheaf.stalk y))
    (D : P.Opens) (τ : (D : Scheme.{u}) ⟶ X) [IsProper τ] (hτ : τ ≫ f = D.ι ≫ p)
    (V : X.Opens) [Nonempty (V : Scheme.{u})] (ι : (V : Scheme.{u}) ⟶ (D : Scheme.{u}))
    [IsOpenImmersion ι] (hτι : ι ≫ τ = V.ι) :
    ∃ (P' : Scheme.{u}) (π : P' ⟶ P) (V' : X.Opens)
      (ι' : (V' : Scheme.{u}) ⟶ (π ⁻¹ᵁ D : Scheme.{u})),
      IsIntegral P' ∧ (∀ y : P', IsIntegrallyClosed (P'.presheaf.stalk y)) ∧ IsProper π ∧
      Nonempty (V' : Scheme.{u}) ∧ IsOpenImmersion ι' ∧ ι' ≫ (π ∣_ D) ≫ τ = V'.ι ∧
      ∃ w : P', w ∉ (π ⁻¹ᵁ D : Set P') ∧ ringKrullDim (P'.presheaf.stalk w) = 1 := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_exists_isProper_notMem_ringKrullDim_stalk_eq_one_of_not_isProper.solution
end
section
namespace FermatProofs.S_GoodReductionJacobian_PartialAction_exists_stable_defined_one_of_closure_image_eq_closure_singleton
attribute [-simp] GoodReductionJacobian.RelativeGroupLaw.nsmul_zero GoodReductionJacobian.RelativeGroupLaw.mem_torsionSubset GoodReductionJacobian.RelativeGroupLaw.nsmul_succ

set_option autoImplicit false

p2m_open "CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian FermatProofs.S_GoodReductionJacobian_PartialAction_exists_stable_defined_one_of_closure_image_eq_closure_singleton.GoodReductionJacobian"
open Topology

universe u

noncomputable section

namespace GoodReductionJacobian
p2m_export "GoodReductionJacobian" "schemeHomOverComp schemeHomOverComp_coe RelativeGroupLaw PartialAction RelativeGroupLaw.exists_isOpenImmersion_irreducibleSpace_range_eq_connectedComponent_finiteIndex"
namespace PartialAction
p2m_export "GoodReductionJacobian.PartialAction" "pair Defined liftDom liftDom_ι act act_coe UnitActs Assoc Stable hom_comp dom hom"
namespace SweptDivisor
p2m_open "GoodReductionJacobian.PartialAction GoodReductionJacobian"

section General

variable {k : Type u} [Field k]

theorem dim_closure_add_one_le {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k))
    [IsIntegral P] [LocallyOfFiniteType p] (w' : P)
    (hw'₁ : ringKrullDim (P.presheaf.stalk w') = 1) :
    topologicalKrullDim ↥(closure ({w'} : Set P)) + 1 ≤ topologicalKrullDim P := by
  have h := AlgebraicGeometry.ringKrullDim_stalk_add_topologicalKrullDim_closure_of_isIntegral p w'
  rw [hw'₁, add_comm] at h
  exact h.le

theorem irreducibleSpace_of_connected [IsAlgClosed k] {G : Scheme.{u}}
    {f : G ⟶ Spec (CommRingCat.of k)} [LocallyOfFiniteType f] [QuasiCompact f] [ConnectedSpace G]
    (L : RelativeGroupLaw k f) : IrreducibleSpace G := by
  obtain ⟨G₀, i, L₀, hi, -, hirr, hrange, -⟩ :=
    GoodReductionJacobian.RelativeGroupLaw.exists_isOpenImmersion_irreducibleSpace_range_eq_connectedComponent_finiteIndex
      k L
  have hsurj : Function.Surjective i.base := by
    rw [← Set.range_eq_univ]
    show Set.range i = Set.univ
    rw [hrange]
    exact PreconnectedSpace.connectedComponent_eq_univ _
  have h : IsIrreducible (Set.univ : Set G) := by
    have := (IrreducibleSpace.isIrreducible_univ G₀).image i.base i.base.hom.continuous.continuousOn
    rwa [Set.image_univ, Set.range_eq_univ.mpr hsurj] at this
  exact (irreducibleSpace_def G).2 h

theorem eq_of_closure_singleton_eq {X : Type u} [TopologicalSpace X] [T0Space X] {x y : X}
    (h : closure ({x} : Set X) = closure {y}) : x = y := by
  have h₁ : x ⤳ y := specializes_iff_mem_closure.mpr (h ▸ subset_closure rfl)
  have h₂ : y ⤳ x := specializes_iff_mem_closure.mpr (h.symm ▸ subset_closure rfl)
  exact (h₁.antisymm h₂).eq

end General

section Sweep

variable {k : Type u} [Field k] {G : Scheme.{u}} {f : G ⟶ Spec (CommRingCat.of k)}
  {P : Scheme.{u}} {p : P ⟶ Spec (CommRingCat.of k)}
  (a : PartialAction k f p)

def sweep (w : P) : Set P :=
  a.hom.base '' ((a.dom.ι ≫ pullback.snd f p).base ⁻¹' closure {w})

theorem sweep_eq_image_closure {w : P} {ζ : ↥(pullback f p)} (hζ : ζ ∈ a.dom)
    (hcl : closure ({ζ} : Set ↥(pullback f p)) = (pullback.snd f p).base ⁻¹' closure {w}) :
    sweep a w = a.hom.base '' closure {(⟨ζ, hζ⟩ : ↥(a.dom : Scheme.{u}))} := by
  unfold sweep
  congr 1
  have himg : (a.dom.ι : ↥(a.dom : Scheme.{u}) → ↥(pullback f p)) '' {⟨ζ, hζ⟩} = {ζ} := by
    ext z; simp [Scheme.Opens.ι_apply]
  rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.preimage_comp, ← hcl,
    a.dom.ι.isOpenEmbedding.isInducing.closure_eq_preimage_closure_image]
  congr 2
  exact himg.symm

theorem hom_apply_eq_of_closure_sweep_eq {w w' : P} {ζ : ↥(pullback f p)} (hζ : ζ ∈ a.dom)
    (hcl : closure ({ζ} : Set ↥(pullback f p)) = (pullback.snd f p).base ⁻¹' closure {w})
    (hsw : closure (sweep a w) = closure {w'}) :
    a.hom.base ⟨ζ, hζ⟩ = w' := by
  rw [sweep_eq_image_closure a hζ hcl] at hsw
  apply eq_of_closure_singleton_eq
  rw [← hsw]
  apply le_antisymm
  · exact closure_mono (Set.singleton_subset_iff.2 ⟨_, subset_closure rfl, rfl⟩)
  · rw [← closure_closure (s := ({a.hom.base _} : Set P))]
    refine closure_mono ?_
    have h__af := (image_closure_subset_closure_image a.hom.base.hom.continuous
        (s := ({(⟨ζ, hζ⟩ : ↥(a.dom : Scheme.{u}))} : Set _)))
    simp only [Set.image_singleton] at h__af
    exact h__af

theorem sweep_subset {w w' : P} (hsw : closure (sweep a w) = closure {w'}) :
    sweep a w ⊆ closure {w'} :=
  hsw ▸ subset_closure

end Sweep

section FlatFamilyAndSectionProperties

variable {k : Type u} [Field k] {G : Scheme.{u}} {f : G ⟶ Spec (CommRingCat.of k)}
  {P : Scheme.{u}} {p : P ⟶ Spec (CommRingCat.of k)} (a : PartialAction k f p)
  {T T' : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of k)} {t' : T' ⟶ Spec (CommRingCat.of k)}

theorem pair_comp (ψ : T' ⟶ T) (hψ : ψ ≫ t = t') (γ : SchemeHomOver t f)
    (x : SchemeHomOver t p) :
    pair (GoodReductionJacobian.schemeHomOverComp ψ hψ γ)
      (GoodReductionJacobian.schemeHomOverComp ψ hψ x) = ψ ≫ pair γ x := by
  apply pullback.hom_ext
  · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst]; rfl
  · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd]; rfl

theorem defined_comp (ψ : T' ⟶ T) (hψ : ψ ≫ t = t') {γ : SchemeHomOver t f}
    {x : SchemeHomOver t p} (hd : a.Defined γ x) :
    a.Defined (GoodReductionJacobian.schemeHomOverComp ψ hψ γ)
      (GoodReductionJacobian.schemeHomOverComp ψ hψ x) := by
  unfold Defined
  rw [pair_comp]
  rintro _ ⟨z, rfl⟩
  rw [Scheme.Hom.comp_apply]
  exact hd ⟨_, rfl⟩

theorem liftDom_eq {γ : SchemeHomOver t f} {x : SchemeHomOver t p} (hd : a.Defined γ x)
    {g : T ⟶ (a.dom : Scheme.{u})} (hg : g ≫ a.dom.ι = pair γ x) : a.liftDom γ x hd = g := by
  rw [← cancel_mono a.dom.ι, liftDom_ι, hg]

theorem liftDom_comp (ψ : T' ⟶ T) (hψ : ψ ≫ t = t') {γ : SchemeHomOver t f}
    {x : SchemeHomOver t p} (hd : a.Defined γ x) :
    a.liftDom _ _ (defined_comp a ψ hψ hd) = ψ ≫ a.liftDom γ x hd :=
  liftDom_eq a _ (by rw [Category.assoc, liftDom_ι, pair_comp])

theorem act_comp (ψ : T' ⟶ T) (hψ : ψ ≫ t = t') {γ : SchemeHomOver t f}
    {x : SchemeHomOver t p} (hd : a.Defined γ x)
    (hd' : a.Defined (GoodReductionJacobian.schemeHomOverComp ψ hψ γ)
      (GoodReductionJacobian.schemeHomOverComp ψ hψ x)) :
    a.act _ _ hd' = GoodReductionJacobian.schemeHomOverComp ψ hψ (a.act γ x hd) := by
  apply Subtype.ext
  simp only [act_coe, GoodReductionJacobian.schemeHomOverComp_coe, ← Category.assoc]
  rw [← liftDom_comp a ψ hψ hd]

theorem act_apply {γ : SchemeHomOver t f} {x : SchemeHomOver t p} (hd : a.Defined γ x) (z : T)
    (d : ↥(a.dom : Scheme.{u})) (hdz : a.dom.ι d = pair γ x z) :
    (a.act γ x hd).1 z = a.hom d := by
  rw [act_coe, Scheme.Hom.comp_apply]
  congr 1
  apply a.dom.ι.injective
  rw [hdz, ← Scheme.Hom.comp_apply, liftDom_ι]

theorem mem_dom_of_defined {γ : SchemeHomOver t f} {x : SchemeHomOver t p} (hd : a.Defined γ x)
    (z : T) : pair γ x z ∈ a.dom :=
  hd ⟨z, rfl⟩

end FlatFamilyAndSectionProperties

section Incidence

variable {k : Type u} [Field k] {G : Scheme.{u}} {f : G ⟶ Spec (CommRingCat.of k)}
  (L : RelativeGroupLaw k f)
  {P : Scheme.{u}} {p : P ⟶ Spec (CommRingCat.of k)} (a : PartialAction k f p)

abbrev R : Scheme.{u} := pullback (pullback.snd f p) a.hom

abbrev tR : R a ⟶ Spec (CommRingCat.of k) :=
  pullback.snd (pullback.snd f p) a.hom ≫ a.dom.ι ≫ pullback.snd f p ≫ p

def γR : SchemeHomOver (tR a) f :=
  ⟨pullback.fst (pullback.snd f p) a.hom ≫ pullback.fst f p, by
    simp only [tR, Category.assoc]
    rw [pullback.condition, ← Category.assoc, pullback.condition, Category.assoc, a.hom_comp]⟩

def δR : SchemeHomOver (tR a) f :=
  ⟨pullback.snd (pullback.snd f p) a.hom ≫ a.dom.ι ≫ pullback.fst f p, by
    simp only [tR, Category.assoc, pullback.condition]⟩

def xR : SchemeHomOver (tR a) p :=
  ⟨pullback.snd (pullback.snd f p) a.hom ≫ a.dom.ι ≫ pullback.snd f p, by
    simp only [tR, Category.assoc]⟩

theorem pair_innerPoints_actionPullback : pair (δR a) (xR a) = pullback.snd (pullback.snd f p) a.hom ≫ a.dom.ι := by
  apply pullback.hom_ext
  · rw [pullback.lift_fst]; rfl
  · rw [pullback.lift_snd]; rfl

theorem defined_innerPoints_actionPullback : a.Defined (δR a) (xR a) := by
  unfold Defined
  rw [pair_innerPoints_actionPullback, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp]
  refine (Set.image_subset_range _ _).trans ?_
  rw [Scheme.Opens.range_ι]

theorem liftDom_innerPoints_actionPullback : a.liftDom (δR a) (xR a) (defined_innerPoints_actionPullback a) =
    pullback.snd (pullback.snd f p) a.hom :=
  liftDom_eq a _ (pair_innerPoints_actionPullback a).symm

theorem act_innerPoints_actionPullback_coe : (a.act (δR a) (xR a) (defined_innerPoints_actionPullback a)).1 =
    pullback.fst (pullback.snd f p) a.hom ≫ pullback.snd f p := by
  rw [act_coe, liftDom_innerPoints_actionPullback, pullback.condition]

theorem pair_γR_act : pair (γR a) (a.act (δR a) (xR a) (defined_innerPoints_actionPullback a)) =
    pullback.fst (pullback.snd f p) a.hom := by
  apply pullback.hom_ext
  · rw [pullback.lift_fst]; rfl
  · rw [pullback.lift_snd, act_innerPoints_actionPullback_coe]

abbrev T₁ : (R a).Opens := pullback.fst (pullback.snd f p) a.hom ⁻¹ᵁ a.dom

abbrev t₁ : (T₁ a : Scheme.{u}) ⟶ Spec (CommRingCat.of k) := (T₁ a).ι ≫ tR a

abbrev γ₁ : SchemeHomOver (t₁ a) f := GoodReductionJacobian.schemeHomOverComp (T₁ a).ι rfl (γR a)
abbrev δ₁ : SchemeHomOver (t₁ a) f := GoodReductionJacobian.schemeHomOverComp (T₁ a).ι rfl (δR a)
abbrev x₁ : SchemeHomOver (t₁ a) p := GoodReductionJacobian.schemeHomOverComp (T₁ a).ι rfl (xR a)

theorem defined₁ : a.Defined (δ₁ a) (x₁ a) := defined_comp a _ _ (defined_innerPoints_actionPullback a)

theorem act₁_eq : a.act (δ₁ a) (x₁ a) (defined₁ a) =
    GoodReductionJacobian.schemeHomOverComp (T₁ a).ι rfl (a.act (δR a) (xR a) (defined_innerPoints_actionPullback a)) :=
  act_comp a _ _ _ _

theorem pair_γ₁_act₁ : pair (γ₁ a) (a.act (δ₁ a) (x₁ a) (defined₁ a)) =
    (T₁ a).ι ≫ pullback.fst (pullback.snd f p) a.hom := by
  rw [act₁_eq, pair_comp, pair_γR_act]

theorem defined₂ : a.Defined (γ₁ a) (a.act (δ₁ a) (x₁ a) (defined₁ a)) := by
  unfold Defined
  rw [pair_γ₁_act₁]
  rintro _ ⟨z, rfl⟩
  rw [Scheme.Hom.comp_apply, Scheme.Opens.ι_apply]
  exact z.2

theorem assoc₁ (ha : a.Assoc L) :
    ∃ hd₃ : a.Defined (L.mul (t₁ a) (γ₁ a) (δ₁ a)) (x₁ a),
      a.act (γ₁ a) (a.act (δ₁ a) (x₁ a) (defined₁ a)) (defined₂ a) =
        a.act (L.mul (t₁ a) (γ₁ a) (δ₁ a)) (x₁ a) hd₃ :=
  ha (t₁ a) (γ₁ a) (δ₁ a) (x₁ a) (defined₁ a) (defined₂ a)

theorem hom_apply_mem_of_sweep_subset (ha : a.Assoc L) {w : P} {ζ ζ' : ↥(pullback f p)}
    (hζ : ζ ∈ a.dom) (hζw : pullback.snd f p ζ = w) (hζ' : ζ' ∈ a.dom)
    (hζ'w' : pullback.snd f p ζ' = a.hom (⟨ζ, hζ⟩ : ↥(a.dom : Scheme.{u})))
    {W : Set P} (hW : sweep a w ⊆ W) :
    a.hom.base (⟨ζ', hζ'⟩ : ↥(a.dom : Scheme.{u})) ∈ W := by

  obtain ⟨θ, hθ₁, hθ₂⟩ := Scheme.Pullback.exists_preimage_pullback (f := pullback.snd f p)
    (g := a.hom) ζ' ⟨ζ, hζ⟩ hζ'w'
  have hθT : θ ∈ T₁ a := by
    show pullback.fst (pullback.snd f p) a.hom θ ∈ a.dom
    rw [hθ₁]; exact hζ'
  obtain ⟨hd₃, heq⟩ := assoc₁ L a ha

  have hval := congrArg (fun s : SchemeHomOver (t₁ a) p => s.1 (⟨θ, hθT⟩ : ↥(T₁ a))) heq
  simp only at hval

  rw [act_apply a (defined₂ a) ⟨θ, hθT⟩ ⟨ζ', hζ'⟩ (by
    simp only [pair_γ₁_act₁, Scheme.Hom.comp_apply, Scheme.Opens.ι_apply, hθ₁])]
    at hval
  rw [hval]

  set d := a.liftDom _ _ hd₃ (⟨θ, hθT⟩ : ↥(T₁ a)) with hd
  rw [act_coe, Scheme.Hom.comp_apply]
  apply hW
  refine ⟨d, ?_, rfl⟩
  show (a.dom.ι ≫ pullback.snd f p) d ∈ closure {w}
  have : (a.dom.ι ≫ pullback.snd f p) d = w := by
    rw [hd, ← Scheme.Hom.comp_apply, ← Category.assoc, liftDom_ι, pullback.lift_snd]
    show ((T₁ a).ι ≫ pullback.snd (pullback.snd f p) a.hom ≫ a.dom.ι ≫ pullback.snd f p) _ = w
    rw [Scheme.Hom.comp_apply, Scheme.Opens.ι_apply, Scheme.Hom.comp_apply, hθ₂, ← hζw]
    rfl
  rw [this]
  exact subset_closure rfl

end Incidence

section GroupLaw

variable {k : Type u} [Field k] {G : Scheme.{u}} {f : G ⟶ Spec (CommRingCat.of k)}
  (L : RelativeGroupLaw k f)
  {T T' : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of k)} {t' : T' ⟶ Spec (CommRingCat.of k)}

theorem inv_inv (x : SchemeHomOver t f) : L.inv t (L.inv t x) = x := by
  letI := L.pointGroup t
  exact _root_.inv_inv x

theorem inv_mul_cancel_left (x y : SchemeHomOver t f) : L.mul t (L.inv t x) (L.mul t x y) = y := by
  letI := L.pointGroup t
  exact _root_.inv_mul_cancel_left x y

theorem inv_natural (ψ : T' ⟶ T) (hψ : ψ ≫ t = t') (x : SchemeHomOver t f) :
    GoodReductionJacobian.schemeHomOverComp ψ hψ (L.inv t x) =
      L.inv t' (GoodReductionJacobian.schemeHomOverComp ψ hψ x) := by
  letI := L.pointGroup t'
  have h : L.mul t' (GoodReductionJacobian.schemeHomOverComp ψ hψ (L.inv t x))
      (GoodReductionJacobian.schemeHomOverComp ψ hψ x) = L.one t' := by
    rw [← L.mul_natural t t' ψ hψ, L.inv_mul_cancel, L.one_natural]
  exact inv_eq_of_mul_eq_one_left h |>.symm

end GroupLaw

section Involution

variable {k : Type u} [Field k] {G : Scheme.{u}} (f : G ⟶ Spec (CommRingCat.of k))
  (L : RelativeGroupLaw k f) {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k))

abbrev Q : Scheme.{u} := pullback f (pullback.snd f p ≫ p)

abbrev tQ : Q f p ⟶ Spec (CommRingCat.of k) :=
  pullback.snd f (pullback.snd f p ≫ p) ≫ pullback.snd f p ≫ p

def γQ : SchemeHomOver (tQ f p) f :=
  ⟨pullback.fst f (pullback.snd f p ≫ p), by rw [pullback.condition]⟩

def δQ : SchemeHomOver (tQ f p) f :=
  ⟨pullback.snd f (pullback.snd f p ≫ p) ≫ pullback.fst f p, by
    simp only [Category.assoc, pullback.condition]⟩

def xQ : SchemeHomOver (tQ f p) p :=
  ⟨pullback.snd f (pullback.snd f p ≫ p) ≫ pullback.snd f p, by simp only [Category.assoc]⟩

theorem pair_innerPoints_tripleProduct : pair (δQ f p) (xQ f p) = pullback.snd f (pullback.snd f p ≫ p) := by
  apply pullback.hom_ext
  · rw [pullback.lift_fst]; rfl
  · rw [pullback.lift_snd]; rfl

def ν : Q f p ⟶ Q f p :=
  pullback.lift (L.inv (tQ f p) (γQ f p)).1 (pair (L.mul (tQ f p) (γQ f p) (δQ f p)) (xQ f p)) (by
    rw [(L.inv (tQ f p) (γQ f p)).2, ← Category.assoc, pullback.lift_snd]
    exact (xQ f p).2.symm)

theorem ν_fst : ν f L p ≫ pullback.fst f _ = (L.inv (tQ f p) (γQ f p)).1 := pullback.lift_fst _ _ _

theorem ν_snd : ν f L p ≫ pullback.snd f _ = pair (L.mul (tQ f p) (γQ f p) (δQ f p)) (xQ f p) :=
  pullback.lift_snd _ _ _

theorem ν_snd_snd : ν f L p ≫ pullback.snd f _ ≫ pullback.snd f p =
    pullback.snd f _ ≫ pullback.snd f p := by
  rw [← Category.assoc, ν_snd, pullback.lift_snd]; rfl

theorem tripleProductEndo_comp_structureMap : ν f L p ≫ tQ f p = tQ f p := by
  have h := ν_snd_snd f L p
  calc ν f L p ≫ tQ f p
      = (ν f L p ≫ pullback.snd f _ ≫ pullback.snd f p) ≫ p := by simp only [tQ, Category.assoc]
    _ = (pullback.snd f _ ≫ pullback.snd f p) ≫ p := by rw [h]
    _ = tQ f p := by simp only [tQ, Category.assoc]

theorem comp_ν_γQ : GoodReductionJacobian.schemeHomOverComp (ν f L p) (tripleProductEndo_comp_structureMap f L p) (γQ f p) =
    L.inv (tQ f p) (γQ f p) :=
  Subtype.ext (ν_fst f L p)

theorem comp_ν_δQ : GoodReductionJacobian.schemeHomOverComp (ν f L p) (tripleProductEndo_comp_structureMap f L p) (δQ f p) =
    L.mul (tQ f p) (γQ f p) (δQ f p) := by
  apply Subtype.ext
  change ν f L p ≫ pullback.snd f _ ≫ pullback.fst f p = (L.mul (tQ f p) (γQ f p) (δQ f p)).1
  rw [← Category.assoc, ν_snd, pullback.lift_fst]

theorem comp_tripleProductEndo_spacePoint : GoodReductionJacobian.schemeHomOverComp (ν f L p) (tripleProductEndo_comp_structureMap f L p) (xQ f p) =
    xQ f p := by
  apply Subtype.ext
  change ν f L p ≫ pullback.snd f _ ≫ pullback.snd f p = pullback.snd f _ ≫ pullback.snd f p
  rw [← Category.assoc, ν_snd, pullback.lift_snd]
  rfl

theorem ν_ν : ν f L p ≫ ν f L p = 𝟙 _ := by
  apply pullback.hom_ext
  · rw [Category.assoc, ν_fst, Category.id_comp]
    have h1 := inv_natural L (ν f L p) (tripleProductEndo_comp_structureMap f L p) (γQ f p)
    rw [comp_ν_γQ, inv_inv] at h1
    exact congrArg Subtype.val h1
  · rw [Category.assoc, ν_snd, Category.id_comp, ← pair_innerPoints_tripleProduct]
    have hm := L.mul_natural _ _ (ν f L p) (tripleProductEndo_comp_structureMap f L p) (γQ f p) (δQ f p)
    rw [comp_ν_γQ, comp_ν_δQ, inv_mul_cancel_left] at hm
    rw [← pair_comp (ν f L p) (tripleProductEndo_comp_structureMap f L p), hm, comp_tripleProductEndo_spacePoint]

scoped instance : IsIso (ν f L p) := ⟨⟨ν f L p, ν_ν f L p, ν_ν f L p⟩⟩

theorem ν_apply_eq_of_closure_eq {Ξ : ↥(Q f p)} {Z : Set P}
    (hΞ : closure ({Ξ} : Set ↥(Q f p)) =
      (pullback.snd f (pullback.snd f p ≫ p) ≫ pullback.snd f p).base ⁻¹' Z) :
    ν f L p Ξ = Ξ := by
  have hS : ∀ z, ν f L p z ∈ closure ({Ξ} : Set ↥(Q f p)) ↔ z ∈ closure ({Ξ} : Set ↥(Q f p)) := by
    intro z
    rw [hΞ, Set.mem_preimage, Set.mem_preimage, ← Scheme.Hom.comp_apply, ν_snd_snd]
  have hinv : ∀ z, ν f L p (ν f L p z) = z := fun z => by
    rw [← Scheme.Hom.comp_apply, ν_ν]; rfl
  have himg : (ν f L p).base '' closure {Ξ} = closure {Ξ} := by
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact (hS y).2 hy
    · intro hz
      have h1 : ν f L p (ν f L p z) ∈ closure ({Ξ} : Set ↥(Q f p)) := by rw [hinv]; exact hz
      exact ⟨ν f L p z, (hS _).1 h1, hinv z⟩
  apply eq_of_closure_singleton_eq
  calc closure {ν f L p Ξ}
      = (ν f L p).homeomorph '' closure {Ξ} := by
        rw [(ν f L p).homeomorph.image_closure, Set.image_singleton]; rfl
    _ = closure {Ξ} := himg

end Involution

section Transport

variable {k : Type u} [Field k] {G : Scheme.{u}} (f : G ⟶ Spec (CommRingCat.of k))
  (L : RelativeGroupLaw k f) {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k))
  (a : PartialAction k f p)

theorem comp_comp {B T'' T' T A : Scheme.{u}} {t : T ⟶ B} {t' : T' ⟶ B} {t'' : T'' ⟶ B}
    {g : A ⟶ B} (φ : T'' ⟶ T') (ψ : T' ⟶ T) (hψ : ψ ≫ t = t') (hφ : φ ≫ t' = t'')
    (h : (φ ≫ ψ) ≫ t = t'') (x : SchemeHomOver t g) :
    GoodReductionJacobian.schemeHomOverComp (φ ≫ ψ) h x =
      GoodReductionJacobian.schemeHomOverComp φ hφ (GoodReductionJacobian.schemeHomOverComp ψ hψ x) :=
  Subtype.ext (Category.assoc _ _ _)

def j : R a ⟶ Q f p :=
  (pullbackLeftPullbackSndIso f p a.hom).hom ≫
    pullback.map f (a.hom ≫ p) f (pullback.snd f p ≫ p) (𝟙 G) a.dom.ι (𝟙 _)
      (by simp) (by rw [Category.comp_id, a.hom_comp])

scoped instance : IsOpenImmersion (j f p a) := by
  unfold j; infer_instance

theorem j_fst : j f p a ≫ pullback.fst f _ = pullback.fst _ _ ≫ pullback.fst f p := by
  unfold j
  rw [Category.assoc, pullback.lift_fst, ← Category.assoc, pullbackLeftPullbackSndIso_hom_fst,
    Category.comp_id]

theorem j_snd : j f p a ≫ pullback.snd f _ = pullback.snd _ _ ≫ a.dom.ι := by
  unfold j
  rw [Category.assoc, pullback.lift_snd, ← Category.assoc, pullbackLeftPullbackSndIso_hom_snd]

theorem toTripleProduct_comp_structureMap : j f p a ≫ tQ f p = tR a := by
  show j f p a ≫ pullback.snd f _ ≫ pullback.snd f p ≫ p = _
  rw [← Category.assoc, j_snd, Category.assoc]

theorem range_j : Set.range (j f p a).base = (pullback.snd f (pullback.snd f p ≫ p)).base ⁻¹' a.dom := by
  unfold j
  rw [Scheme.Hom.comp_base, TopCat.coe_comp,
    (ConcreteCategory.bijective_of_isIso (pullbackLeftPullbackSndIso f p a.hom).hom.base).2.range_comp,
    Scheme.Pullback.range_map]
  simp [Scheme.Opens.range_ι]

theorem comp_j_γQ : GoodReductionJacobian.schemeHomOverComp (j f p a) (toTripleProduct_comp_structureMap f p a) (γQ f p) = γR a :=
  Subtype.ext (j_fst f p a)

theorem comp_j_δQ : GoodReductionJacobian.schemeHomOverComp (j f p a) (toTripleProduct_comp_structureMap f p a) (δQ f p) = δR a := by
  apply Subtype.ext
  change j f p a ≫ pullback.snd f _ ≫ pullback.fst f p = pullback.snd _ _ ≫ a.dom.ι ≫ pullback.fst f p
  rw [← Category.assoc, j_snd, Category.assoc]

theorem comp_toTripleProduct_spacePoint : GoodReductionJacobian.schemeHomOverComp (j f p a) (toTripleProduct_comp_structureMap f p a) (xQ f p) = xR a := by
  apply Subtype.ext
  change j f p a ≫ pullback.snd f _ ≫ pullback.snd f p = pullback.snd _ _ ≫ a.dom.ι ≫ pullback.snd f p
  rw [← Category.assoc, j_snd, Category.assoc]

variable {hd₃ : a.Defined (L.mul (t₁ a) (γ₁ a) (δ₁ a)) (x₁ a)}

def Ψ (hd₃ : a.Defined (L.mul (t₁ a) (γ₁ a) (δ₁ a)) (x₁ a)) : (T₁ a : Scheme.{u}) ⟶ pullback f p :=
  pair (L.inv (t₁ a) (γ₁ a)) (a.act _ _ hd₃)

def ω (hd₃ : a.Defined (L.mul (t₁ a) (γ₁ a) (δ₁ a)) (x₁ a)) : (T₁ a : Scheme.{u}) ⟶ R a :=
  pullback.lift (Ψ f L p a hd₃) (a.liftDom _ _ hd₃) (by rw [Ψ, pullback.lift_snd, act_coe])

theorem ω_fst (hd₃ : a.Defined (L.mul (t₁ a) (γ₁ a) (δ₁ a)) (x₁ a)) :
    ω f L p a hd₃ ≫ pullback.fst _ _ = Ψ f L p a hd₃ := pullback.lift_fst _ _ _

theorem ω_snd (hd₃ : a.Defined (L.mul (t₁ a) (γ₁ a) (δ₁ a)) (x₁ a)) :
    ω f L p a hd₃ ≫ pullback.snd _ _ = a.liftDom _ _ hd₃ := pullback.lift_snd _ _ _

theorem inclusion_toTripleProduct_comp_structureMap : ((T₁ a).ι ≫ j f p a) ≫ tQ f p = t₁ a := by
  rw [Category.assoc, toTripleProduct_comp_structureMap]

theorem ω_j (hd₃ : a.Defined (L.mul (t₁ a) (γ₁ a) (δ₁ a)) (x₁ a)) :
    ω f L p a hd₃ ≫ j f p a = ((T₁ a).ι ≫ j f p a) ≫ ν f L p := by
  have hγ : GoodReductionJacobian.schemeHomOverComp ((T₁ a).ι ≫ j f p a) (inclusion_toTripleProduct_comp_structureMap f p a) (γQ f p) =
      γ₁ a := by
    rw [comp_comp _ _ (toTripleProduct_comp_structureMap f p a) rfl, comp_j_γQ]
  have hδ : GoodReductionJacobian.schemeHomOverComp ((T₁ a).ι ≫ j f p a) (inclusion_toTripleProduct_comp_structureMap f p a) (δQ f p) =
      δ₁ a := by
    rw [comp_comp _ _ (toTripleProduct_comp_structureMap f p a) rfl, comp_j_δQ]
  have hx : GoodReductionJacobian.schemeHomOverComp ((T₁ a).ι ≫ j f p a) (inclusion_toTripleProduct_comp_structureMap f p a) (xQ f p) =
      x₁ a := by
    rw [comp_comp _ _ (toTripleProduct_comp_structureMap f p a) rfl, comp_toTripleProduct_spacePoint]
  apply pullback.hom_ext
  · rw [Category.assoc, j_fst, ← Category.assoc, ω_fst, Ψ, pullback.lift_fst, Category.assoc, ν_fst]
    have h := inv_natural L ((T₁ a).ι ≫ j f p a) (inclusion_toTripleProduct_comp_structureMap f p a) (γQ f p)
    rw [hγ] at h
    exact (congrArg Subtype.val h).symm
  · rw [Category.assoc, j_snd, ← Category.assoc, ω_snd, liftDom_ι, Category.assoc, ν_snd,
      ← pair_comp _ (inclusion_toTripleProduct_comp_structureMap f p a), L.mul_natural, hγ, hδ, hx]

end Transport

section Generic

variable {k : Type u} [Field k] {G : Scheme.{u}} (f : G ⟶ Spec (CommRingCat.of k))
  (L : RelativeGroupLaw k f) {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k))
  (a : PartialAction k f p)

theorem eq_of_mem_closure_of_mem_closure {X : Type u} [TopologicalSpace X] [T0Space X] {x y : X}
    (h₁ : x ∈ closure ({y} : Set X)) (h₂ : y ∈ closure ({x} : Set X)) : x = y :=
  ((specializes_iff_mem_closure.mpr h₂).antisymm (specializes_iff_mem_closure.mpr h₁)).eq

theorem exists_mem_T₁_Ψ_eq [GeometricallyIrreducible f] [LocallyOfFiniteType f]
    [LocallyOfFiniteType p]
    (hd₃ : a.Defined (L.mul (t₁ a) (γ₁ a) (δ₁ a)) (x₁ a))
    {w : P} {ζ ζ' : ↥(pullback f p)} (hζ : ζ ∈ a.dom)
    (hζcl : closure ({ζ} : Set ↥(pullback f p)) = (pullback.snd f p).base ⁻¹' closure {w})
    (hζ' : ζ' ∈ a.dom)
    (hζ'cl : closure ({ζ'} : Set ↥(pullback f p)) =
      (pullback.snd f p).base ⁻¹' closure {a.hom (⟨ζ, hζ⟩ : ↥(a.dom : Scheme.{u}))})
    (hζ'snd : pullback.snd f p ζ' = a.hom (⟨ζ, hζ⟩ : ↥(a.dom : Scheme.{u}))) :
    ∃ (r : ↥(R a)) (hr : r ∈ T₁ a), Ψ f L p a hd₃ ⟨r, hr⟩ = ζ' ∧
      pullback.snd (pullback.snd f p) a.hom r = ⟨ζ, hζ⟩ := by

  obtain ⟨Ξ, hΞcl, hΞζ, -⟩ :=
    AlgebraicGeometry.exists_closure_eq_preimage_closure_and_ringKrullDim_stalk_eq_of_flat f
      (pullback.snd f p ≫ p) ζ
  have hΞM : Ξ ∈ Set.range (j f p a).base := by
    rw [range_j]
    show pullback.snd f _ Ξ ∈ a.dom
    rw [hΞζ]; exact hζ
  obtain ⟨ΞR, hΞR⟩ := hΞM
  have hsndR : pullback.snd (pullback.snd f p) a.hom ΞR = ⟨ζ, hζ⟩ := by
    apply a.dom.ι.injective
    rw [← Scheme.Hom.comp_apply, ← j_snd, Scheme.Hom.comp_apply, hΞR, hΞζ, Scheme.Opens.ι_apply]

  have h1 : pullback.fst (pullback.snd f p) a.hom ΞR ∈ closure ({ζ'} : Set ↥(pullback f p)) := by
    rw [hζ'cl, Set.mem_preimage, ← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply,
      hsndR]
    exact subset_closure rfl
  obtain ⟨θ, hθ₁, hθ₂⟩ := Scheme.Pullback.exists_preimage_pullback (f := pullback.snd f p)
    (g := a.hom) ζ' ⟨ζ, hζ⟩ hζ'snd
  have hθcl : θ ∈ closure ({ΞR} : Set ↥(R a)) := by
    rw [(j f p a).isOpenEmbedding.isInducing.closure_eq_preimage_closure_image, Set.image_singleton,
      Set.mem_preimage]
    rw [hΞR, hΞcl, Set.mem_preimage, ← Scheme.Hom.comp_apply, j_snd, Scheme.Hom.comp_apply, hθ₂,
      Scheme.Opens.ι_apply]
    exact subset_closure rfl
  have h2 : ζ' ∈ closure ({pullback.fst (pullback.snd f p) a.hom ΞR} : Set ↥(pullback f p)) := by
    have := image_closure_subset_closure_image
      (pullback.fst (pullback.snd f p) a.hom).base.hom.continuous ⟨θ, hθcl, rfl⟩
    rwa [Set.image_singleton, hθ₁] at this
  have hfst : pullback.fst (pullback.snd f p) a.hom ΞR = ζ' := eq_of_mem_closure_of_mem_closure h1 h2
  have hT : ΞR ∈ T₁ a := by
    show pullback.fst (pullback.snd f p) a.hom ΞR ∈ a.dom
    rw [hfst]; exact hζ'

  have e1 : Ψ f L p a hd₃ ⟨ΞR, hT⟩ =
      pullback.fst (pullback.snd f p) a.hom (ω f L p a hd₃ ⟨ΞR, hT⟩) := by
    rw [← Scheme.Hom.comp_apply, ω_fst]
  have e2 : j f p a (ω f L p a hd₃ ⟨ΞR, hT⟩) = j f p a ΞR := by
    rw [← Scheme.Hom.comp_apply, ω_j, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply,
      Scheme.Opens.ι_apply]
    change ν f L p (j f p a ΞR) = j f p a ΞR
    rw [hΞR]
    exact ν_apply_eq_of_closure_eq f L p (Z := closure {w}) (by
      rw [hΞcl, hζcl, ← Set.preimage_comp]; rfl)
  have e3 : ω f L p a hd₃ ⟨ΞR, hT⟩ = ΞR := (j f p a).injective e2
  exact ⟨ΞR, hT, by rw [e1, e3, hfst], hsndR⟩

end Generic

section Final

variable {k : Type u} [Field k] {G : Scheme.{u}} (f : G ⟶ Spec (CommRingCat.of k))
  (L : RelativeGroupLaw k f) {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k))
  (a : PartialAction k f p)

theorem stable_of_closure_eq {W : Set P} (hWc : IsClosed W) {ζ' : ↥(pullback f p)} (hζ' : ζ' ∈ a.dom)
    (hcl : closure ({ζ'} : Set ↥(pullback f p)) = (pullback.snd f p).base ⁻¹' W)
    (hmem : a.hom (⟨ζ', hζ'⟩ : ↥(a.dom : Scheme.{u})) ∈ W) : a.Stable W := by
  intro z hz
  have hz' : z ∈ closure ({⟨ζ', hζ'⟩} : Set ↥(a.dom : Scheme.{u})) := by
    rw [a.dom.ι.isOpenEmbedding.isInducing.closure_eq_preimage_closure_image, Set.image_singleton,
      Set.mem_preimage, Scheme.Opens.ι_apply, hcl]
    exact hz
  have h := image_closure_subset_closure_image a.hom.base.hom.continuous ⟨z, hz', rfl⟩
  rw [Set.image_singleton] at h
  exact closure_minimal (Set.singleton_subset_iff.2 hmem) hWc h

theorem act_congr {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of k)} (γ : SchemeHomOver t f)
    {x x' : SchemeHomOver t p} (h : x = x') (hd : a.Defined γ x) (hd' : a.Defined γ x') :
    a.act γ x hd = a.act γ x' hd' := by
  subst h; rfl

theorem exists_rational_defined_one [IsAlgClosed k] [LocallyOfFiniteType (tR a)] (ha : a.Assoc L)
    (hd₃ : a.Defined (L.mul (t₁ a) (γ₁ a) (δ₁ a)) (x₁ a))
    (heq : a.act (γ₁ a) (a.act (δ₁ a) (x₁ a) (defined₁ a)) (defined₂ a) =
      a.act (L.mul (t₁ a) (γ₁ a) (δ₁ a)) (x₁ a) hd₃)
    {r : ↥(R a)} (hr : r ∈ T₁ a) (hΨr : Ψ f L p a hd₃ ⟨r, hr⟩ ∈ a.dom) {w : P}
    (hrw : (pullback.snd (pullback.snd f p) a.hom ≫ a.dom.ι ≫ pullback.snd f p) r ∈ closure {w})
    {W : Set P} (hW : sweep a w ⊆ W) :
    ∃ P₀ : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) p,
      P₀.1 (IsLocalRing.closedPoint k) ∈ W ∧
      a.Defined (L.one (𝟙 (Spec (CommRingCat.of k)))) P₀ := by

  let T₃ : (T₁ a : Scheme.{u}).Opens := Ψ f L p a hd₃ ⁻¹ᵁ a.dom
  let A : Set ↥(R a) := ((T₁ a).ι ''ᵁ T₃ : Set ↥(R a)) ∩
    (pullback.snd (pullback.snd f p) a.hom ≫ a.dom.ι ≫ pullback.snd f p).base ⁻¹' closure {w}
  have hA : IsLocallyClosed A :=
    ((T₁ a).ι ''ᵁ T₃).isOpen.isLocallyClosed.inter
      (isClosed_closure.preimage (Scheme.Hom.continuous _)).isLocallyClosed
  have hAne : A.Nonempty := ⟨r, ⟨⟨r, hr⟩, hΨr, rfl⟩, hrw⟩
  haveI : JacobsonSpace ↥(R a) := AlgebraicGeometry.jacobsonSpace_of_locallyOfFiniteType (tR a)
  obtain ⟨t, ⟨⟨t₁', ht₃, ht₁⟩, htw⟩, htc⟩ := nonempty_inter_closedPoints hAne hA
  obtain ⟨τ, hτ, hτt⟩ :=
    AlgebraicGeometry.Scheme.exists_SpecMap_comp_eq_of_isAlgClosed_of_isClosed_singleton (tR a) k t htc
  have hτ1 : τ ≫ tR a = 𝟙 _ := by
    rw [hτ, Algebra.algebraMap_self]
    exact Spec.map_id _

  have hτT : Set.range τ.base ⊆ Set.range (T₁ a).ι.base := by
    rintro _ ⟨z, rfl⟩
    obtain rfl : z = IsLocalRing.closedPoint k := Subsingleton.elim _ _
    exact ⟨t₁', ht₁.trans hτt.symm⟩
  let τ₁ : Spec (CommRingCat.of k) ⟶ (T₁ a : Scheme.{u}) := IsOpenImmersion.lift (T₁ a).ι τ hτT
  have hτ₁ : τ₁ ≫ (T₁ a).ι = τ := IsOpenImmersion.lift_fac _ _ _
  have hτ₁t : τ₁ (IsLocalRing.closedPoint k) = t₁' := by
    apply (T₁ a).ι.injective
    rw [← Scheme.Hom.comp_apply, hτ₁, hτt]
    exact ht₁.symm
  have hs : τ₁ ≫ t₁ a = 𝟙 _ := by
    show τ₁ ≫ (T₁ a).ι ≫ tR a = 𝟙 _
    rw [← Category.assoc, hτ₁, hτ1]

  have hd01 : a.Defined (GoodReductionJacobian.schemeHomOverComp τ₁ hs (δ₁ a))
      (GoodReductionJacobian.schemeHomOverComp τ₁ hs (x₁ a)) := defined_comp a τ₁ hs (defined₁ a)
  have hy : a.act _ _ hd01 =
      GoodReductionJacobian.schemeHomOverComp τ₁ hs (a.act (δ₁ a) (x₁ a) (defined₁ a)) :=
    act_comp a τ₁ hs (defined₁ a) hd01
  have hd02' : a.Defined (GoodReductionJacobian.schemeHomOverComp τ₁ hs (γ₁ a))
      (GoodReductionJacobian.schemeHomOverComp τ₁ hs (a.act (δ₁ a) (x₁ a) (defined₁ a))) :=
    defined_comp a τ₁ hs (defined₂ a)
  have hd02 : a.Defined (GoodReductionJacobian.schemeHomOverComp τ₁ hs (γ₁ a)) (a.act _ _ hd01) := by
    rw [hy]; exact hd02'
  have hact2 : a.act _ _ hd02 = GoodReductionJacobian.schemeHomOverComp τ₁ hs
      (a.act (γ₁ a) (a.act (δ₁ a) (x₁ a) (defined₁ a)) (defined₂ a)) := by
    rw [act_congr f p a _ hy hd02 hd02']
    exact act_comp a τ₁ hs (defined₂ a) hd02'

  have hyp383 : a.Defined (L.inv _ (GoodReductionJacobian.schemeHomOverComp τ₁ hs (γ₁ a)))
      (a.act _ _ hd02) := by
    have hp : pair (L.inv _ (GoodReductionJacobian.schemeHomOverComp τ₁ hs (γ₁ a))) (a.act _ _ hd02) =
        τ₁ ≫ Ψ f L p a hd₃ := by
      rw [hact2, heq, ← inv_natural L τ₁ hs (γ₁ a), pair_comp]
      rfl
    unfold Defined
    rw [hp]
    rintro _ ⟨z, rfl⟩
    obtain rfl : z = IsLocalRing.closedPoint k := Subsingleton.elim _ _
    rw [Scheme.Hom.comp_apply, hτ₁t]
    exact ht₃
  obtain ⟨hd0e, -⟩ := ha _ (L.inv _ (GoodReductionJacobian.schemeHomOverComp τ₁ hs (γ₁ a)))
    (GoodReductionJacobian.schemeHomOverComp τ₁ hs (γ₁ a)) (a.act _ _ hd01) hd02 hyp383
  rw [L.inv_mul_cancel] at hd0e
  refine ⟨a.act _ _ hd01, ?_, hd0e⟩

  rw [hy, GoodReductionJacobian.schemeHomOverComp_coe, act₁_eq,
    GoodReductionJacobian.schemeHomOverComp_coe, act_innerPoints_actionPullback_coe, ← Category.assoc, hτ₁,
    Scheme.Hom.comp_apply, hτt, pullback.condition, Scheme.Hom.comp_apply]
  apply hW
  refine ⟨_, ?_, rfl⟩
  rw [Set.mem_preimage, Scheme.Hom.comp_apply] at htw
  exact htw

end Final

end GoodReductionJacobian.PartialAction.SweptDivisor
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_PartialAction_exists_stable_defined_one_of_closure_image_eq_closure_singleton.GoodReductionJacobian FermatProofs.S_GoodReductionJacobian_PartialAction_exists_stable_defined_one_of_closure_image_eq_closure_singleton.GoodReductionJacobian.PartialAction FermatProofs.S_GoodReductionJacobian_PartialAction_exists_stable_defined_one_of_closure_image_eq_closure_singleton.GoodReductionJacobian.PartialAction.SweptDivisor"
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_PartialAction_exists_stable_defined_one_of_closure_image_eq_closure_singleton.GoodReductionJacobian FermatProofs.S_GoodReductionJacobian_PartialAction_exists_stable_defined_one_of_closure_image_eq_closure_singleton.GoodReductionJacobian.PartialAction"
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_PartialAction_exists_stable_defined_one_of_closure_image_eq_closure_singleton.GoodReductionJacobian"

open GoodReductionJacobian.PartialAction.SweptDivisor in
theorem solution
    (k : Type u) [Field k] [IsAlgClosed k] {G : Scheme.{u}} (f : G ⟶ Spec (CommRingCat.of k))
    [IsSeparated f] [QuasiCompact f] [ConnectedSpace G] [Smooth f]
    (L : RelativeGroupLaw k f)
    {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k)) [IsProper p] [IsIntegral P]
    (a : PartialAction k f p) (hu : a.UnitActs L) (ha : a.Assoc L)
    (hcod : ∀ z : ↥(pullback f p), ringKrullDim ((pullback f p).presheaf.stalk z) ≤ 1 → z ∈ a.dom)
    (w w' : P) (hw₁ : ringKrullDim (P.presheaf.stalk w) = 1)
    (hw'₁ : ringKrullDim (P.presheaf.stalk w') = 1)
    (hsw : closure (a.hom.base '' ((a.dom.ι ≫ pullback.snd f p).base ⁻¹' closure {w})) =
      closure {w'}) :
    ∃ P₀ : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) p,
      topologicalKrullDim ↥(closure {w'}) + 1 ≤ topologicalKrullDim ↥P ∧
      a.Stable (closure {w'}) ∧
      P₀.1 (IsLocalRing.closedPoint k) ∈ closure {w'} ∧
      a.Defined (L.one (𝟙 (Spec (CommRingCat.of k)))) P₀ := by
  haveI : IrreducibleSpace G := irreducibleSpace_of_connected L
  haveI : GeometricallyIrreducible f :=
    AlgebraicGeometry.GeometricallyIrreducible.of_irreducibleSpace_of_isAlgClosed f

  obtain ⟨ζ, hζcl, hζw, hζdim⟩ :=
    AlgebraicGeometry.exists_closure_eq_preimage_closure_and_ringKrullDim_stalk_eq_of_flat f p w
  have hζ : ζ ∈ a.dom := hcod ζ (hζdim.trans hw₁).le
  have hWsub : sweep a w ⊆ closure {w'} := sweep_subset a hsw
  have hw'eq : a.hom.base (⟨ζ, hζ⟩ : ↥(a.dom : Scheme.{u})) = w' :=
    hom_apply_eq_of_closure_sweep_eq a hζ hζcl hsw

  obtain ⟨ζ', hζ'cl, hζ'w', hζ'dim⟩ :=
    AlgebraicGeometry.exists_closure_eq_preimage_closure_and_ringKrullDim_stalk_eq_of_flat f p w'
  have hζ' : ζ' ∈ a.dom := hcod ζ' (hζ'dim.trans hw'₁).le
  have hmem : a.hom (⟨ζ', hζ'⟩ : ↥(a.dom : Scheme.{u})) ∈ closure ({w'} : Set P) :=
    hom_apply_mem_of_sweep_subset L a ha hζ hζw hζ' (by rw [hζ'w', hw'eq]) hWsub
  have hstab : a.Stable (closure {w'}) := stable_of_closure_eq f p a isClosed_closure hζ' hζ'cl hmem

  obtain ⟨hd₃, heq⟩ := assoc₁ L a ha
  obtain ⟨r, hr, hΨ, hrsnd⟩ := exists_mem_T₁_Ψ_eq f L p a hd₃ hζ hζcl hζ'
    (by rw [hw'eq]; exact hζ'cl) (by rw [hw'eq]; exact hζ'w')
  obtain ⟨P₀, hP₀W, hP₀e⟩ := exists_rational_defined_one f L p a ha hd₃ heq hr
    (by rw [hΨ]; exact hζ') (w := w) (by
      rw [Scheme.Hom.comp_apply, hrsnd, Scheme.Hom.comp_apply, Scheme.Opens.ι_apply, hζw]
      exact subset_closure rfl) hWsub
  exact ⟨P₀, dim_closure_add_one_le p w' hw'₁, hstab, hP₀W, hP₀e⟩

end
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_PartialAction_exists_stable_defined_one_of_closure_image_eq_closure_singleton.GoodReductionJacobian FermatProofs.S_GoodReductionJacobian_PartialAction_exists_stable_defined_one_of_closure_image_eq_closure_singleton.GoodReductionJacobian.PartialAction FermatProofs.S_GoodReductionJacobian_PartialAction_exists_stable_defined_one_of_closure_image_eq_closure_singleton.GoodReductionJacobian.PartialAction.SweptDivisor"
end S_GoodReductionJacobian_PartialAction_exists_stable_defined_one_of_closure_image_eq_closure_singleton
end FermatProofs
end
section
attribute [-simp] GoodReductionJacobian.RelativeGroupLaw.nsmul_zero GoodReductionJacobian.RelativeGroupLaw.mem_torsionSubset GoodReductionJacobian.RelativeGroupLaw.nsmul_succ

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

theorem GoodReductionJacobian.PartialAction.exists_stable_defined_one_of_closure_image_eq_closure_singleton
    (k : Type u) [Field k] [IsAlgClosed k] {G : Scheme.{u}} (f : G ⟶ Spec (CommRingCat.of k))
    [IsSeparated f] [QuasiCompact f] [ConnectedSpace G] [Smooth f]
    (L : RelativeGroupLaw k f)
    {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k)) [IsProper p] [IsIntegral P]
    (a : PartialAction k f p) (hu : a.UnitActs L) (ha : a.Assoc L)
    (hcod : ∀ z : ↥(pullback f p), ringKrullDim ((pullback f p).presheaf.stalk z) ≤ 1 → z ∈ a.dom)
    (w w' : P) (hw₁ : ringKrullDim (P.presheaf.stalk w) = 1)
    (hw'₁ : ringKrullDim (P.presheaf.stalk w') = 1)
    (hsw : closure (a.hom.base '' ((a.dom.ι ≫ pullback.snd f p).base ⁻¹' closure {w})) =
      closure {w'}) :
    ∃ P₀ : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) p,
      topologicalKrullDim ↥(closure {w'}) + 1 ≤ topologicalKrullDim ↥P ∧
      a.Stable (closure {w'}) ∧
      P₀.1 (IsLocalRing.closedPoint k) ∈ closure {w'} ∧
      a.Defined (L.one (𝟙 (Spec (CommRingCat.of k)))) P₀ := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_PartialAction_exists_stable_defined_one_of_closure_image_eq_closure_singleton.solution
end
section
namespace FermatProofs.S_GoodReductionJacobian_PartialAction_exists_compatible_stable_defined_one_of_not_isProper
attribute [-instance] AlgebraicGeometry.ChowDatum.hι_closed AlgebraicGeometry.ChowDatumProj.hιN_closed AlgebraicGeometry.ChowDatumProj.hp_proper AlgebraicGeometry.ChowDatum.hp_isoU AlgebraicGeometry.ChowDatum.hp_proper AlgebraicGeometry.ProjSpace.algebraAway AlgebraicGeometry.ProjSpace.instIsProperProdOverπ AlgebraicGeometry.ChowDatumProj.hp_isoU AlgebraicGeometry.ProjSpace.isProper_π AlgebraicGeometry.ProjSpace.finiteType_mvPolynomial
attribute [-simp] AlgebraicGeometry.ChowDatumProj.mk.sizeOf_spec AlgebraicGeometry.ChowDatum.mk.sizeOf_spec AlgebraicGeometry.ChowDatumProj.mk.injEq AlgebraicGeometry.ChowDatum.mk.injEq GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChange_inv GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.baseChange_mul GoodReductionJacobian.RelativeGroupLaw.baseChange_one GoodReductionJacobian.RelativeGroupLaw.nsmul_zero GoodReductionJacobian.RelativeGroupLaw.mem_torsionSubset GoodReductionJacobian.RelativeGroupLaw.nsmul_succ NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst NeronSpecialFibreInfra.neronEndRestrictEquiv_apply NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd NeronSpecialFibreInfra.neronEndExtension_genericFibreRestrict NeronSpecialFibreInfra.specClosedFibreInclusion_eq NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd_assoc NeronSpecialFibreInfra.genericFibreRestrict_neronEndExtension NeronSpecialFibreInfra.homOverId_coe NeronSpecialFibreInfra.homOverComp_coe NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd_assoc GoodReductionJacobian.RelativeGroupLaw.fibre_inv GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.fibre_mul GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.fibre_one GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_coe

set_option autoImplicit false

p2m_open "CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian FermatProofs.S_GoodReductionJacobian_PartialAction_exists_compatible_stable_defined_one_of_not_isProper.GoodReductionJacobian"
open Topology

universe u

namespace GoodReductionJacobian
p2m_export "GoodReductionJacobian" "RelativeGroupLaw PartialAction PartialAction.exists_closure_image_eq_closure_singleton_of_ringKrullDim_eq_one PartialAction.unitActs_and_assoc_of_compatible_of_maximal PartialAction.exists_stable_defined_one_of_closure_image_eq_closure_singleton RelativeGroupLaw.exists_isOpenImmersion_irreducibleSpace_range_eq_connectedComponent_finiteIndex"
namespace PartialAction
p2m_export "GoodReductionJacobian.PartialAction" "Defined UnitActs Assoc Compatible Maximal Stable dom exists_closure_image_eq_closure_singleton_of_ringKrullDim_eq_one unitActs_and_assoc_of_compatible_of_maximal exists_stable_defined_one_of_closure_image_eq_closure_singleton"
namespace GoodModel
p2m_open "GoodReductionJacobian.PartialAction GoodReductionJacobian"

section Group

variable {k : Type u} [Field k]

theorem irreducibleSpace_of_connectedSpace [IsAlgClosed k] {G : Scheme.{u}}
    (f : G ⟶ Spec (CommRingCat.of k)) [QuasiCompact f] [ConnectedSpace G] [Smooth f]
    (L : RelativeGroupLaw k f) : IrreducibleSpace G := by
  obtain ⟨G₀, i, L₀, hoi, -, hirr, hrange, -⟩ :=
    GoodReductionJacobian.RelativeGroupLaw.exists_isOpenImmersion_irreducibleSpace_range_eq_connectedComponent_finiteIndex
      k L
  have hsurj : Function.Surjective i := by
    rw [← Set.range_eq_univ, hrange]
    exact PreconnectedSpace.connectedComponent_eq_univ _
  exact hsurj.irreducibleSpace i.continuous

theorem isField_sections (k : Type u) [Field k] :
    IsField (Γ(Spec (CommRingCat.of k), ⊤) : Type u) :=
  MulEquiv.isField (Field.toIsField k)
    (Scheme.ΓSpecIso (CommRingCat.of k)).commRingCatIsoToRingEquiv.toMulEquiv

scoped instance isDomain_sections (k : Type u) [Field k] :
    IsDomain (Γ(Spec (CommRingCat.of k), ⊤) : Type u) :=
  (isField_sections k).isDomain

scoped instance isIntegrallyClosed_sections (k : Type u) [Field k] :
    IsIntegrallyClosed (Γ(Spec (CommRingCat.of k), ⊤) : Type u) := by
  letI : Field (Γ(Spec (CommRingCat.of k), ⊤) : Type u) := (isField_sections k).toField
  infer_instance

private theorem _root_.GoodReductionJacobian.PartialAction.GoodModel.isDomain_and_isIntegrallyClosed_stalk {G : Scheme.{u}} (f : G ⟶ Spec (CommRingCat.of k))
    [Smooth f] (x : G) :
    IsDomain (G.presheaf.stalk x) ∧ IsIntegrallyClosed (G.presheaf.stalk x) :=
  AlgebraicGeometry.Smooth.isDomain_and_isIntegrallyClosed_stalk f x

p2m_export "GoodReductionJacobian.PartialAction.GoodModel" "isDomain_and_isIntegrallyClosed_stalk"

theorem isReduced_of_smooth {G : Scheme.{u}} (f : G ⟶ Spec (CommRingCat.of k)) [Smooth f] :
    IsReduced G := by
  haveI : ∀ x : G, _root_.IsReduced (G.presheaf.stalk x) := fun x => by
    haveI := (isDomain_and_isIntegrallyClosed_stalk f x).1
    infer_instance
  exact isReduced_of_isReduced_stalk G

theorem isIntegral_of_connectedSpace [IsAlgClosed k] {G : Scheme.{u}}
    (f : G ⟶ Spec (CommRingCat.of k)) [QuasiCompact f] [ConnectedSpace G] [Smooth f]
    (L : RelativeGroupLaw k f) : IsIntegral G := by
  haveI := irreducibleSpace_of_connectedSpace f L
  haveI := isReduced_of_smooth f
  exact isIntegral_of_irreducibleSpace_of_isReduced G

theorem topologicalKrullDim_eq {G : Scheme.{u}} (f : G ⟶ Spec (CommRingCat.of k)) (g : ℕ)
    [SmoothOfRelativeDimension g f] [Nonempty G] : topologicalKrullDim G = g :=
  le_antisymm (AlgebraicGeometry.SmoothOfRelativeDimension.topologicalKrullDim_le f g)
    (AlgebraicGeometry.SmoothOfRelativeDimension.le_topologicalKrullDim f g)

end Group

section Assembly

theorem exists_model (k : Type u) [Field k] [IsAlgClosed k] {G : Scheme.{u}}
    (f : G ⟶ Spec (CommRingCat.of k)) [IsSeparated f] [QuasiCompact f] [ConnectedSpace G]
    (L : RelativeGroupLaw k f) (g : ℕ) [SmoothOfRelativeDimension g f] (hG : ¬ IsProper f) :
    ∃ (P : Scheme.{u}) (p : P ⟶ Spec (CommRingCat.of k)) (V : G.Opens)
      (ι : (V : Scheme.{u}) ⟶ P) (hι : ι ≫ p = V.ι ≫ f) (a : PartialAction k f p)
      (W : Set ↥P) (P₀ : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) p),
      IsProper p ∧ IsIntegral P ∧ (∀ x : P, IsIntegrallyClosed (P.presheaf.stalk x)) ∧
      Nonempty (V : Scheme.{u}) ∧ IsOpenImmersion ι ∧
      a.Compatible L V ι hι ∧ a.Maximal ∧
      (∀ z : ↥(pullback f p), ringKrullDim ((pullback f p).presheaf.stalk z) ≤ 1 → z ∈ a.dom) ∧
      IsClosed W ∧ topologicalKrullDim ↥W + 1 ≤ (g : WithBot ℕ∞) ∧ a.Stable W ∧
      P₀.1 (IsLocalRing.closedPoint k) ∈ W ∧
      a.Defined (L.one (𝟙 (Spec (CommRingCat.of k)))) P₀ := by
  have hsm : Smooth f := SmoothOfRelativeDimension.smooth g f
  haveI : IsIntegral G := isIntegral_of_connectedSpace f L
  have hnG : ∀ x : G, IsIntegrallyClosed (G.presheaf.stalk x) := fun x =>
    (isDomain_and_isIntegrallyClosed_stalk f x).2

  obtain ⟨P₁, p₁, D₁, τ₁, V₁, ι₁, hp₁, hP₁, hn₁, hτ₁, hτ₁f, hV₁, hι₁, hτι₁⟩ :=
    AlgebraicGeometry.exists_isProper_isIntegrallyClosed_stalk_isOpenImmersion_comp_eq_of_isSeparated
      k f hnG
  haveI := hp₁; haveI := hP₁; haveI := hτ₁; haveI := hV₁; haveI := hι₁

  obtain ⟨P₂, π, V₂, ι₂, hP₂, hn₂, hπ, hV₂, hι₂, hτι₂, w₂, hw₂, hw₂₁⟩ :=
    AlgebraicGeometry.exists_isProper_notMem_ringKrullDim_stalk_eq_one_of_not_isProper
      k f hG p₁ hn₁ D₁ τ₁ hτ₁f V₁ ι₁ hτι₁
  haveI := hP₂; haveI := hπ; haveI := hV₂; haveI := hι₂

  haveI hp₂ : IsProper (π ≫ p₁) := inferInstance
  haveI hτ₂ : IsProper ((π ∣_ D₁) ≫ τ₁) := inferInstance
  have hτ₂f : ((π ∣_ D₁) ≫ τ₁) ≫ f = (π ⁻¹ᵁ D₁).ι ≫ π ≫ p₁ := by
    rw [Category.assoc, hτ₁f, ← Category.assoc, morphismRestrict_ι, Category.assoc]
  have hτι₂' : ι₂ ≫ ((π ∣_ D₁) ≫ τ₁) = V₂.ι := by rw [hτι₂]

  obtain ⟨P₃, π₃, V₃, ι₃, hι₃, a₃, w₃, w₃', hP₃, hn₃, hπ₃, hdim₃, hV₃, hι₃o, hc₃, hm₃, hcod₃, -,
      hw₃₁, hw₃'₁, hsw⟩ :=
    GoodReductionJacobian.PartialAction.exists_closure_image_eq_closure_singleton_of_ringKrullDim_eq_one
      k f L (π ≫ p₁) hn₂ (π ⁻¹ᵁ D₁) ((π ∣_ D₁) ≫ τ₁) hτ₂f V₂ ι₂ hτι₂' w₂ hw₂ hw₂₁
  haveI := hP₃; haveI := hπ₃; haveI := hV₃; haveI := hι₃o
  haveI hp₃ : IsProper (π₃ ≫ π ≫ p₁) := inferInstance

  obtain ⟨hu, ha⟩ :=
    GoodReductionJacobian.PartialAction.unitActs_and_assoc_of_compatible_of_maximal
      k f L (π₃ ≫ π ≫ p₁) V₃ ι₃ hι₃ a₃ hc₃ hm₃

  obtain ⟨P₀, hdimW, hst, hP₀, he⟩ :=
    GoodReductionJacobian.PartialAction.exists_stable_defined_one_of_closure_image_eq_closure_singleton
      k f L (π₃ ≫ π ≫ p₁) a₃ hu ha hcod₃ w₃ w₃' hw₃₁ hw₃'₁ hsw

  haveI : Nonempty G := ⟨(L.one (𝟙 _)).1.base (IsLocalRing.closedPoint k)⟩
  have hdimG : topologicalKrullDim G = g := topologicalKrullDim_eq f g
  rw [hdim₃, hdimG] at hdimW
  exact ⟨P₃, π₃ ≫ π ≫ p₁, V₃, ι₃, hι₃, a₃, closure {w₃'}, P₀, hp₃, hP₃, hn₃, hV₃, hι₃o, hc₃, hm₃,
    hcod₃, isClosed_closure, hdimW, hst, hP₀, he⟩

end Assembly

end GoodReductionJacobian.PartialAction.GoodModel
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_PartialAction_exists_compatible_stable_defined_one_of_not_isProper.GoodReductionJacobian FermatProofs.S_GoodReductionJacobian_PartialAction_exists_compatible_stable_defined_one_of_not_isProper.GoodReductionJacobian.PartialAction FermatProofs.S_GoodReductionJacobian_PartialAction_exists_compatible_stable_defined_one_of_not_isProper.GoodReductionJacobian.PartialAction.GoodModel"
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_PartialAction_exists_compatible_stable_defined_one_of_not_isProper.GoodReductionJacobian FermatProofs.S_GoodReductionJacobian_PartialAction_exists_compatible_stable_defined_one_of_not_isProper.GoodReductionJacobian.PartialAction"
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_PartialAction_exists_compatible_stable_defined_one_of_not_isProper.GoodReductionJacobian"

theorem solution
    (k : Type u) [Field k] [IsAlgClosed k] {G : Scheme.{u}} (f : G ⟶ Spec (CommRingCat.of k))
    [IsSeparated f] [QuasiCompact f] [ConnectedSpace G]
    (L : RelativeGroupLaw k f) (g : ℕ) [SmoothOfRelativeDimension g f] (hG : ¬ IsProper f) :
    ∃ (V : G.Opens) (_ : Nonempty (V : Scheme.{u})) (P : Scheme.{u}) (p : P ⟶ Spec (CommRingCat.of k))
      (_ : IsSeparated p) (_ : LocallyOfFiniteType p) (_ : IsIntegral P)
      (ι : (V : Scheme.{u}) ⟶ P) (_ : IsOpenImmersion ι) (hι : ι ≫ p = V.ι ≫ f)
      (a : PartialAction k f p), a.Compatible L V ι hι ∧ a.UnitActs L ∧ a.Assoc L ∧
      ∃ (W : Set ↥P), IsClosed W ∧ a.Stable W ∧ topologicalKrullDim ↥W + 1 ≤ (g : WithBot ℕ∞) ∧
        ∃ P₀ : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) p,
          P₀.1 (IsLocalRing.closedPoint k) ∈ W ∧ a.Defined (L.one (𝟙 (Spec (CommRingCat.of k)))) P₀ := by
  obtain ⟨P, p, V, ι, hι, a, W, P₀, hp, hP, -, hV, hιo, hc, hm, -, hW, hdim, hst, hP₀, he⟩ :=
    GoodReductionJacobian.PartialAction.GoodModel.exists_model k f L g hG
  haveI := hp; haveI := hV; haveI := hιo; haveI := hP
  haveI : Smooth f := SmoothOfRelativeDimension.smooth g f
  obtain ⟨hu, ha⟩ :=
    GoodReductionJacobian.PartialAction.unitActs_and_assoc_of_compatible_of_maximal
      k f L p V ι hι a hc hm
  exact ⟨V, hV, P, p, inferInstance, inferInstance, hP, ι, hιo, hι, a, hc, hu, ha, W, hW, hst, hdim,
    P₀, hP₀, he⟩
end S_GoodReductionJacobian_PartialAction_exists_compatible_stable_defined_one_of_not_isProper
end FermatProofs
end
section
attribute [-instance] AlgebraicGeometry.ChowDatum.hι_closed AlgebraicGeometry.ChowDatumProj.hιN_closed AlgebraicGeometry.ChowDatumProj.hp_proper AlgebraicGeometry.ChowDatum.hp_isoU AlgebraicGeometry.ChowDatum.hp_proper AlgebraicGeometry.ProjSpace.algebraAway AlgebraicGeometry.ProjSpace.instIsProperProdOverπ AlgebraicGeometry.ChowDatumProj.hp_isoU AlgebraicGeometry.ProjSpace.isProper_π AlgebraicGeometry.ProjSpace.finiteType_mvPolynomial
attribute [-simp] AlgebraicGeometry.ChowDatumProj.mk.sizeOf_spec AlgebraicGeometry.ChowDatum.mk.sizeOf_spec AlgebraicGeometry.ChowDatumProj.mk.injEq AlgebraicGeometry.ChowDatum.mk.injEq GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChange_inv GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.baseChange_mul GoodReductionJacobian.RelativeGroupLaw.baseChange_one GoodReductionJacobian.RelativeGroupLaw.nsmul_zero GoodReductionJacobian.RelativeGroupLaw.mem_torsionSubset GoodReductionJacobian.RelativeGroupLaw.nsmul_succ NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst NeronSpecialFibreInfra.neronEndRestrictEquiv_apply NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd NeronSpecialFibreInfra.neronEndExtension_genericFibreRestrict NeronSpecialFibreInfra.specClosedFibreInclusion_eq NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd_assoc NeronSpecialFibreInfra.genericFibreRestrict_neronEndExtension NeronSpecialFibreInfra.homOverId_coe NeronSpecialFibreInfra.homOverComp_coe NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd_assoc GoodReductionJacobian.RelativeGroupLaw.fibre_inv GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.fibre_mul GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.fibre_one GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_coe

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

theorem GoodReductionJacobian.PartialAction.exists_compatible_stable_defined_one_of_not_isProper
    (k : Type u) [Field k] [IsAlgClosed k] {G : Scheme.{u}} (f : G ⟶ Spec (CommRingCat.of k))
    [IsSeparated f] [QuasiCompact f] [ConnectedSpace G]
    (L : RelativeGroupLaw k f) (g : ℕ) [SmoothOfRelativeDimension g f] (hG : ¬ IsProper f) :
    ∃ (V : G.Opens) (_ : Nonempty (V : Scheme.{u})) (P : Scheme.{u}) (p : P ⟶ Spec (CommRingCat.of k))
      (_ : IsSeparated p) (_ : LocallyOfFiniteType p) (_ : IsIntegral P)
      (ι : (V : Scheme.{u}) ⟶ P) (_ : IsOpenImmersion ι) (hι : ι ≫ p = V.ι ≫ f)
      (a : PartialAction k f p), a.Compatible L V ι hι ∧ a.UnitActs L ∧ a.Assoc L ∧
      ∃ (W : Set ↥P), IsClosed W ∧ a.Stable W ∧ topologicalKrullDim ↥W + 1 ≤ (g : WithBot ℕ∞) ∧
        ∃ P₀ : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) p,
          P₀.1 (IsLocalRing.closedPoint k) ∈ W ∧ a.Defined (L.one (𝟙 (Spec (CommRingCat.of k)))) P₀ := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_PartialAction_exists_compatible_stable_defined_one_of_not_isProper.solution
end
