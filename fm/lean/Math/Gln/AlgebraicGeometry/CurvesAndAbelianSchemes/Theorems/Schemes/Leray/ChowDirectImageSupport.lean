import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ModulePresheaf.LerayDoubleComplex
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ProjectiveSpace.StandardCover
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ModulePresheaf.LerayBicomplex
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.OrderedAffineCover.CechExactOnAffine
section
namespace FermatProofs.S_AlgebraicGeometry_OModulePresheaf_Leray_nonempty_relHPresheaf_obj_equiv_of_isAffineOpen

set_option autoImplicit false

universe u

p2m_open "CategoryTheory AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_OModulePresheaf_Leray_nonempty_relHPresheaf_obj_equiv_of_isAffineOpen.AlgebraicGeometry TopologicalSpace Opposite"

noncomputable section

set_option autoImplicit false

section

p2m_open "CategoryTheory AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_OModulePresheaf_Leray_nonempty_relHPresheaf_obj_equiv_of_isAffineOpen.AlgebraicGeometry TopologicalSpace Opposite"

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "Spec Scheme IsSeparated IsAffineOpen OModulePresheaf.Leray.restrictToPreimage OModulePresheaf.Leray.relHPresheaf Scheme.OrderedAffineCover OModulePresheaf Scheme.OrderedAffineCoverOf Scheme.OrderedAffineCoverOf.moduleSections Scheme.OrderedAffineCoverOf.res Scheme.OrderedAffineCoverOf.d_apply"
namespace OModulePresheaf
p2m_export "AlgebraicGeometry.OModulePresheaf" "Leray.restrictToPreimage Leray.relHPresheaf res_res cochain d d_apply H0 HSucc res obj moduleSections"
namespace Leray
p2m_export "AlgebraicGeometry.OModulePresheaf.Leray" "inter_restrictToPreimage restrictToPreimage relAltC relAltCechDifferential relAltCechDifferential_apply' relAltCechCoboundaries relHPresheaf"
namespace CoverMatch
p2m_open "AlgebraicGeometry.OModulePresheaf.Leray AlgebraicGeometry.OModulePresheaf AlgebraicGeometry"

variable {R : Type u} [CommRing R] {V' Z : Scheme.{u}}

theorem res_res {O₁ O₂ O₃ : V'.Opens} (h₂₁ : O₂ ≤ O₁) (h₃₂ : O₃ ≤ O₂) (x : Γ(V', O₁)) :
    (V'.presheaf.map (homOfLE h₃₂).op).hom ((V'.presheaf.map (homOfLE h₂₁).op).hom x)
      = (V'.presheaf.map (homOfLE (h₃₂.trans h₂₁)).op).hom x := by
  rw [← CommRingCat.comp_apply, ← Functor.map_comp]
  rfl

theorem res_self {O : V'.Opens} (h : O ≤ O) (x : Γ(V', O)) :
    (V'.presheaf.map (homOfLE h).op).hom x = x := by
  rw [Subsingleton.elim (homOfLE h).op (𝟙 (op O)), V'.presheaf.map_id]
  rfl

variable (p : V' ⟶ Z) (πZ : Z ⟶ Spec (CommRingCat.of R)) [IsSeparated πZ]
variable (K' : Scheme.OrderedAffineCover V') {U : Z.Opens} (hU : IsAffineOpen U)

def cochainEquiv (b : ℕ) :
    letI := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ)
    relAltC p πZ K' U b ≃ₗ[R] (restrictToPreimage p πZ K' hU).cochain b :=
  letI := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ)
  { toFun := fun f τ => (V'.presheaf.map
      (homOfLE (inter_restrictToPreimage p πZ K' hU τ).le).op).hom (f τ)
    invFun := fun g τ => (V'.presheaf.map
      (homOfLE (inter_restrictToPreimage p πZ K' hU τ).ge).op).hom (g τ)
    left_inv := fun f => funext fun τ => by
      show (V'.presheaf.map _).hom ((V'.presheaf.map _).hom (f τ)) = f τ
      rw [res_res, res_self]
    right_inv := fun g => funext fun τ => by
      show (V'.presheaf.map _).hom ((V'.presheaf.map _).hom (g τ)) = g τ
      rw [res_res, res_self]
    map_add' := fun _ _ => funext fun τ => map_add _ _ _
    map_smul' := fun r f => funext fun τ =>
      (Scheme.OrderedAffineCoverOf.res (p ≫ πZ)
        (inter_restrictToPreimage p πZ K' hU τ).le).map_smul r (f τ) }

theorem cochainEquiv_apply (b : ℕ) (f : relAltC p πZ K' U b) (τ : (restrictToPreimage p πZ K' hU).Idx b) :
    cochainEquiv p πZ K' hU b f τ
      = (V'.presheaf.map (homOfLE (inter_restrictToPreimage p πZ K' hU τ).le).op).hom (f τ) :=
  rfl

theorem cochainEquiv_relAltCechDifferential (b : ℕ) (f : relAltC p πZ K' U b) :
    letI := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ)
    cochainEquiv p πZ K' hU (b + 1) (relAltCechDifferential p πZ K' U b f)
      = (restrictToPreimage p πZ K' hU).d (p ≫ πZ) b (cochainEquiv p πZ K' hU b f) := by
  letI := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ)
  funext τ
  rw [cochainEquiv_apply, relAltCechDifferential_apply', Scheme.OrderedAffineCoverOf.d_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_zsmul, cochainEquiv_apply, res_res, res_res]
  rfl

def kerEquiv (b : ℕ) :
    letI := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ)
    LinearMap.ker (relAltCechDifferential p πZ K' U b)
      ≃ₗ[R] LinearMap.ker ((restrictToPreimage p πZ K' hU).d (p ≫ πZ) b) :=
  letI := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ)
  LinearEquiv.ofLinear
    ((cochainEquiv p πZ K' hU b).toLinearMap.restrict fun x hx =>
      LinearMap.mem_ker.mpr
        (((cochainEquiv_relAltCechDifferential p πZ K' hU b x).symm.trans
          (congrArg (cochainEquiv p πZ K' hU (b + 1)) (LinearMap.mem_ker.mp hx))).trans
          (map_zero _)))
    ((cochainEquiv p πZ K' hU b).symm.toLinearMap.restrict fun y hy =>
      LinearMap.mem_ker.mpr ((cochainEquiv p πZ K' hU (b + 1)).injective
        ((cochainEquiv_relAltCechDifferential p πZ K' hU b _).trans
          (((congrArg ((restrictToPreimage p πZ K' hU).d (p ≫ πZ) b)
              ((cochainEquiv p πZ K' hU b).apply_symm_apply y)).trans
            (LinearMap.mem_ker.mp hy)).trans (map_zero _).symm))))
    (LinearMap.ext fun y => Subtype.ext
      ((cochainEquiv p πZ K' hU b).apply_symm_apply y.1))
    (LinearMap.ext fun x => Subtype.ext
      ((cochainEquiv p πZ K' hU b).symm_apply_apply x.1))

theorem kerEquiv_apply_coe (b : ℕ)
    (x : letI := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ); ↥(LinearMap.ker (relAltCechDifferential p πZ K' U b))) :
    letI := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ)
    ((kerEquiv p πZ K' hU b x : LinearMap.ker ((restrictToPreimage p πZ K' hU).d (p ≫ πZ) b))
        : (restrictToPreimage p πZ K' hU).cochain b)
      = cochainEquiv p πZ K' hU b x.1 :=
  rfl

theorem kerEquiv_symm_apply_coe (b : ℕ)
    (y : letI := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ)
      ↥(LinearMap.ker ((restrictToPreimage p πZ K' hU).d (p ≫ πZ) b))) :
    letI := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ)
    (((kerEquiv p πZ K' hU b).symm y : LinearMap.ker (relAltCechDifferential p πZ K' U b)) : relAltC p πZ K' U b)
      = (cochainEquiv p πZ K' hU b).symm y.1 :=
  rfl

def H0Equiv :
    (relHPresheaf p πZ K' 0).obj U ≃ₗ[R] (restrictToPreimage p πZ K' hU).H0 (p ≫ πZ) :=
  letI := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ)
  (Submodule.quotEquivOfEqBot (relAltCechCoboundaries p πZ K' U 0) rfl).trans (kerEquiv p πZ K' hU 0)

theorem relAltCechCoboundaries_map_kerEquiv (b : ℕ) :
    letI := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ)
    (relAltCechCoboundaries p πZ K' U (b + 1)).map (kerEquiv p πZ K' hU (b + 1)).toLinearMap
      = (LinearMap.range ((restrictToPreimage p πZ K' hU).d (p ≫ πZ) b)).comap
          (LinearMap.ker ((restrictToPreimage p πZ K' hU).d (p ≫ πZ) (b + 1))).subtype := by
  letI := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ)
  refine le_antisymm (Submodule.map_le_iff_le_comap.mpr ?_) ?_
  · rintro x ⟨y, hy⟩
    exact ⟨cochainEquiv p πZ K' hU b y,
      (cochainEquiv_relAltCechDifferential p πZ K' hU b y).symm.trans (congrArg (cochainEquiv p πZ K' hU (b + 1)) hy)⟩
  · rintro y ⟨g, hg⟩
    refine ⟨(kerEquiv p πZ K' hU (b + 1)).symm y, ⟨(cochainEquiv p πZ K' hU b).symm g, ?_⟩,
      (kerEquiv p πZ K' hU (b + 1)).apply_symm_apply y⟩
    show _ = (cochainEquiv p πZ K' hU (b + 1)).symm y.1
    apply (cochainEquiv p πZ K' hU (b + 1)).injective
    rw [cochainEquiv_relAltCechDifferential, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    exact hg

def HSuccEquiv (b : ℕ) :
    (relHPresheaf p πZ K' (b + 1)).obj U ≃ₗ[R] (restrictToPreimage p πZ K' hU).HSucc (p ≫ πZ) b :=
  letI := Scheme.OrderedAffineCoverOf.moduleSections (p ≫ πZ)
  Submodule.Quotient.equiv (relAltCechCoboundaries p πZ K' U (b + 1))
    ((LinearMap.range ((restrictToPreimage p πZ K' hU).d (p ≫ πZ) b)).comap
      (LinearMap.ker ((restrictToPreimage p πZ K' hU).d (p ≫ πZ) (b + 1))).subtype)
    (kerEquiv p πZ K' hU (b + 1)) (relAltCechCoboundaries_map_kerEquiv p πZ K' hU b)

end AlgebraicGeometry.OModulePresheaf.Leray.CoverMatch

end

end

open _root_.AlgebraicGeometry.OModulePresheaf.Leray _root_.FermatProofs.S_AlgebraicGeometry_OModulePresheaf_Leray_nonempty_relHPresheaf_obj_equiv_of_isAffineOpen.AlgebraicGeometry.OModulePresheaf.Leray in

theorem solution
    {R : Type u} [CommRing R] {V' Z : Scheme.{u}} (p : V' ⟶ Z) (πZ : Z ⟶ Spec (.of R)) [IsSeparated πZ]
    (K' : V'.OrderedAffineCover) {U : Z.Opens} (hU : IsAffineOpen U) :
    Nonempty ((OModulePresheaf.Leray.relHPresheaf p πZ K' 0).obj U
        ≃ₗ[R] (OModulePresheaf.Leray.restrictToPreimage p πZ K' hU).H0 (p ≫ πZ)) ∧
      ∀ b : ℕ, Nonempty ((OModulePresheaf.Leray.relHPresheaf p πZ K' (b + 1)).obj U
        ≃ₗ[R] (OModulePresheaf.Leray.restrictToPreimage p πZ K' hU).HSucc (p ≫ πZ) b) :=
  ⟨⟨CoverMatch.H0Equiv p πZ K' hU⟩, fun b => ⟨CoverMatch.HSuccEquiv p πZ K' hU b⟩⟩
end S_AlgebraicGeometry_OModulePresheaf_Leray_nonempty_relHPresheaf_obj_equiv_of_isAffineOpen
end FermatProofs
end
section

universe u

open CategoryTheory AlgebraicGeometry

theorem AlgebraicGeometry.OModulePresheaf.Leray.nonempty_relHPresheaf_obj_equiv_of_isAffineOpen
    {R : Type u} [CommRing R] {V' Z : Scheme.{u}} (p : V' ⟶ Z) (πZ : Z ⟶ Spec (.of R)) [IsSeparated πZ]
    (K' : V'.OrderedAffineCover) {U : Z.Opens} (hU : IsAffineOpen U) :
    Nonempty ((OModulePresheaf.Leray.relHPresheaf p πZ K' 0).obj U
        ≃ₗ[R] (OModulePresheaf.Leray.restrictToPreimage p πZ K' hU).H0 (p ≫ πZ)) ∧
      ∀ b : ℕ, Nonempty ((OModulePresheaf.Leray.relHPresheaf p πZ K' (b + 1)).obj U
        ≃ₗ[R] (OModulePresheaf.Leray.restrictToPreimage p πZ K' hU).HSucc (p ≫ πZ) b) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_OModulePresheaf_Leray_nonempty_relHPresheaf_obj_equiv_of_isAffineOpen.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_OModulePresheaf_Leray_supportedIn_relHPresheaf_chow

set_option autoImplicit false
set_option maxHeartbeats 6400000
set_option synthInstance.maxHeartbeats 1600000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

noncomputable section

universe u

p2m_open "CategoryTheory AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_OModulePresheaf_Leray_supportedIn_relHPresheaf_chow.AlgebraicGeometry TopologicalSpace Opposite CategoryTheory.Limits"

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "Spec.map_comp IsLocallyNoetherian IsProper LocallyOfFiniteType.isLocallyNoetherian IsAffineOpen.fromSpec_top IsAffine.of_isIso QuasiCompact IsAffine isPullback_morphismRestrict IsAffineOpen.SpecMap_appLE_fromSpec LocallyOfFiniteType Spec Spec.map Scheme QuasiCompact.compactSpace_of_compactSpace Scheme.isoSpec_Spec_inv IsSeparated isAffineOpen_top IsAffineOpen IsNoetherian Scheme.homOfLE_ι Scheme.ΓSpecIso ProjSpace.stdCoverPullback ChowDatumProj OModulePresheaf Scheme.TwoAffineOpenCover Scheme.TwoAffineOpenCover.algebraOfHom OModulePresheaf.Leray.relHPresheaf Scheme.OrderedAffineCoverOf Scheme.OrderedAffineCoverOf.moduleSections Scheme.OrderedAffineCoverOf.ker_d_succ_le_range_d_of_isAffineOpen"
namespace OModulePresheaf
p2m_export "AlgebraicGeometry.OModulePresheaf" "d HSucc SupportedIn obj moduleSections Leray.relHPresheaf"
namespace Leray
p2m_export "AlgebraicGeometry.OModulePresheaf.Leray" "restrictToPreimage relAltH relHPresheaf nonempty_relHPresheaf_obj_equiv_of_isAffineOpen"
p2m_open "AlgebraicGeometry.OModulePresheaf.Leray AlgebraicGeometry.OModulePresheaf AlgebraicGeometry"

attribute [local instance] MvPolynomial.gradedAlgebra

section Local

variable {R : Type u} [CommRing R]

theorem res_res' {V : Scheme.{u}} {O₁ O₂ O₃ : V.Opens} (h12 : O₁ ≤ O₂) (h23 : O₂ ≤ O₃) (x : Γ(V, O₃)) :
    (V.presheaf.map (homOfLE h12).op).hom ((V.presheaf.map (homOfLE h23).op).hom x)
      = (V.presheaf.map (homOfLE (h12.trans h23)).op).hom x := by
  rw [← CommRingCat.comp_apply, ← V.presheaf.map_comp]; rfl

theorem res_refl' {V : Scheme.{u}} {O : V.Opens} (h : O ≤ O) (x : Γ(V, O)) :
    (V.presheaf.map (homOfLE h).op).hom x = x := by
  have : (homOfLE h : O ⟶ O) = 𝟙 O := rfl
  rw [this, op_id, V.presheaf.map_id]; rfl

theorem algebraOfHom_algebraMap_compatible {V : Scheme.{u}} (π : V ⟶ Spec (CommRingCat.of R)) (W : V.Opens) :
    ∀ c, letI := Scheme.TwoAffineOpenCover.algebraOfHom π W
      algebraMap R Γ(V, W) c = (V.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op).hom
        (π.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom c)) :=
  fun _ => rfl

theorem specMap_algebraMap_eq_fromSpec_comp {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R))
    {U : X.Opens} (hU : IsAffineOpen U) :
    letI := Scheme.TwoAffineOpenCover.algebraOfHom f U
    Spec.map (CommRingCat.ofHom (algebraMap R Γ(X, U))) = hU.fromSpec ≫ f := by
  letI := Scheme.TwoAffineOpenCover.algebraOfHom f U
  have halg : CommRingCat.ofHom (algebraMap R Γ(X, U))
      = (Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ f.appLE ⊤ U (le_top : U ≤ f ⁻¹ᵁ ⊤) := rfl
  rw [halg, Spec.map_comp, ← Scheme.isoSpec_Spec_inv, ← IsAffineOpen.fromSpec_top,
    IsAffineOpen.SpecMap_appLE_fromSpec f (isAffineOpen_top (Spec (CommRingCat.of R))) hU
      (le_top : U ≤ f ⁻¹ᵁ ⊤)]

theorem isNoeth_of_proper [IsNoetherianRing R] {V : Scheme.{u}}
    (π : V ⟶ Spec (CommRingCat.of R)) [IsProper π] : IsNoetherian V := by
  haveI : LocallyOfFiniteType π := inferInstance
  haveI : IsLocallyNoetherian (Spec (CommRingCat.of R)) := inferInstance
  haveI : IsLocallyNoetherian V := LocallyOfFiniteType.isLocallyNoetherian π
  haveI : CompactSpace V := QuasiCompact.compactSpace_of_compactSpace π
  exact {}

end Local

section RelHPresheafChow

variable {R : Type u} [CommRing R] {Z : Scheme.{u}}
variable (πZ : Z ⟶ Spec (CommRingCat.of R)) (D : ChowDatumProj πZ)

theorem preimage_isAffineOpen {W : Z.Opens} (hW : IsAffineOpen W)
    (hWU : W ≤ D.U) : IsAffineOpen ((Opens.map D.p.base).obj W) := by
  haveI : IsAffine (W : Scheme.{u}) := hW
  haveI : IsAffine (Limits.pullback D.p W.ι) :=
    IsAffine.of_isIso ((Limits.pullback.congrHom rfl (Z.homOfLE_ι hWU).symm).hom ≫
      (Limits.pullbackLeftPullbackSndIso D.p D.U.ι (Z.homOfLE hWU)).inv ≫
      Limits.pullback.snd _ _)
  exact .of_isIso (isPullback_morphismRestrict D.p W).flip.isoPullback.hom

theorem supportedIn_relHPresheaf_chow' [IsSeparated πZ] (b : ℕ) (hb : 1 ≤ b) :
    (relHPresheaf D.p πZ (ProjSpace.stdCoverPullback D.ιN) b).SupportedIn
      ⟨(D.U : Set Z)ᶜ, D.U.isOpen.isClosed_compl⟩ := by
  haveI : IsSeparated (D.p ≫ πZ) := inferInstance
  letI : ∀ O : D.V'.Opens, Module R Γ(D.V', O) := Scheme.OrderedAffineCoverOf.moduleSections (D.p ≫ πZ)
  set K' := ProjSpace.stdCoverPullback D.ιN
  intro W hW

  have hWU : (W : Z.Opens) ≤ D.U := fun x hx =>
    not_not.mp fun hc => (Set.ext_iff.mp hW x).mp ⟨hx, hc⟩

  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, (Nat.sub_add_cancel hb).symm⟩

  have haffpW : IsAffineOpen ((Opens.map D.p.base).obj (W : Z.Opens)) :=
    preimage_isAffineOpen πZ D W.2 hWU

  have hacy := Scheme.OrderedAffineCoverOf.ker_d_succ_le_range_d_of_isAffineOpen (D.p ≫ πZ)
    (restrictToPreimage D.p πZ K' W.2) haffpW b'

  have hsub : Subsingleton ((restrictToPreimage D.p πZ K' W.2).HSucc (D.p ≫ πZ) b') :=
    Submodule.Quotient.subsingleton_iff.mpr
      (Submodule.eq_top_iff'.mpr fun z => hacy z.2)

  obtain ⟨e⟩ := (nonempty_relHPresheaf_obj_equiv_of_isAffineOpen D.p πZ K' W.2).2 b'
  exact e.toEquiv.subsingleton_congr.mpr hsub

end RelHPresheafChow

end AlgebraicGeometry.OModulePresheaf.Leray

attribute [local instance] MvPolynomial.gradedAlgebra in
theorem solution {R : Type u} [CommRing R]
    {Z : Scheme.{u}} (πZ : Z ⟶ Spec (.of R)) [IsSeparated πZ] (D : ChowDatumProj πZ) (b : ℕ) (hb : 1 ≤ b) :
    (OModulePresheaf.Leray.relHPresheaf D.p πZ (ProjSpace.stdCoverPullback D.ιN) b).SupportedIn
      ⟨(D.U : Set Z)ᶜ, D.U.isOpen.isClosed_compl⟩ :=
  AlgebraicGeometry.OModulePresheaf.Leray.supportedIn_relHPresheaf_chow' πZ D b hb

end
end S_AlgebraicGeometry_OModulePresheaf_Leray_supportedIn_relHPresheaf_chow
end FermatProofs
end
section
attribute [-instance] DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I
attribute [-simp] DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq

open CategoryTheory AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

universe u
theorem AlgebraicGeometry.OModulePresheaf.Leray.supportedIn_relHPresheaf_chow {R : Type u} [CommRing R]
    {Z : Scheme.{u}} (πZ : Z ⟶ Spec (.of R)) [IsSeparated πZ] (D : ChowDatumProj πZ) (b : ℕ) (hb : 1 ≤ b) :
    (OModulePresheaf.Leray.relHPresheaf D.p πZ (ProjSpace.stdCoverPullback D.ιN) b).SupportedIn
      ⟨(D.U : Set Z)ᶜ, D.U.isOpen.isClosed_compl⟩ := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_OModulePresheaf_Leray_supportedIn_relHPresheaf_chow.solution
end
