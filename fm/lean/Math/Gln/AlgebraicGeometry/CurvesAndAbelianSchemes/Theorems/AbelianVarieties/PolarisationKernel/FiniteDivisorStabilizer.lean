import Mathlib
import Gln.ForMathlib.Compatibility.Declarations
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheafOfModules.MonoidalLocalization
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.RelativePicard.Functor
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheavesOfModules.SectionZeroSchemeBasic
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ZeroScheme.VanishingIffSupportMonoidal
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheavesOfModules.SectionsTensorBasic
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheavesOfModules.InternalHomSectionsBasic
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Frames.TrivialisationMonoidal
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ZeroScheme.CoefficientIdealMonoidal
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Frames.ExistsFrameMonoidal
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Frames.IsoOfFramesMonoidal
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.SheavesOfModules.MorphismGluing
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ZeroScheme.GenericPointNotInSupportMonoidal
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.DimensionTheory.AlgebraicHartogs
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ZeroScheme.IdealPullbackMonoidal
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AbelianSchemes.PolarisationPicZero
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AbelianSchemes.PolarisedAbelianScheme
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AbelianSchemes.GroupObject
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.AbelianSchemes.JacobianIntegralOverField
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Smooth.StalkNormal
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.PolarisationKernel.MemIffTranslateIso
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_preimage_support_zeroSchemeIdeal_eq_of_forall_pullbackSection_eq_zero_iff_comp

set_option autoImplicit false

universe u

p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry"

theorem solution
    {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType f]
    {M : X.Modules} (hM : Scheme.Modules.IsInvertible M) (s : 𝟙_ X.Modules ⟶ M) (T : X ⟶ X)
    (hs : ∀ z : Spec (CommRingCat.of k) ⟶ X, z ≫ f = 𝟙 _ →
      (Scheme.Modules.pullbackSection z s = 0 ↔ Scheme.Modules.pullbackSection (z ≫ T) s = 0)) :
    T.base ⁻¹' ((Scheme.Modules.zeroSchemeIdeal s).support : Set X) =
      ((Scheme.Modules.zeroSchemeIdeal s).support : Set X) := by
  haveI : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace f
  have hZ : IsClosed ((Scheme.Modules.zeroSchemeIdeal s).support : Set X) :=
    (Scheme.Modules.zeroSchemeIdeal s).support.isClosed
  have hTZ : IsClosed (T.base ⁻¹' ((Scheme.Modules.zeroSchemeIdeal s).support : Set X)) :=
    hZ.preimage T.base.hom.continuous

  have hpt : ∀ p : X, IsClosed {p} →
      (p ∈ (Scheme.Modules.zeroSchemeIdeal s).support ↔ T.base p ∈ (Scheme.Modules.zeroSchemeIdeal s).support) := by
    intro p hpc
    have h1 := hs (pointOfClosedPoint f p hpc) (pointOfClosedPoint_comp f p hpc)
    have h2 := hM.pullbackSection_eq_zero_iff_mem_support_monoidalV2 s (pointOfClosedPoint f p hpc)
    have h3 := hM.pullbackSection_eq_zero_iff_mem_support_monoidalV2 s (pointOfClosedPoint f p hpc ≫ T)
    have e2 : (pointOfClosedPoint f p hpc).base (IsLocalRing.closedPoint k) = p := pointOfClosedPoint_apply f p hpc _
    have e3 : (pointOfClosedPoint f p hpc ≫ T).base (IsLocalRing.closedPoint k) = T.base p := by
      rw [Scheme.Hom.comp_apply, e2]
    rw [e2] at h2
    rw [e3] at h3
    exact (h2.symm.trans h1).trans h3

  have key : T.base ⁻¹' ((Scheme.Modules.zeroSchemeIdeal s).support : Set X) ∩ closedPoints X =
      ((Scheme.Modules.zeroSchemeIdeal s).support : Set X) ∩ closedPoints X := by
    ext p
    simp only [Set.mem_inter_iff, Set.mem_preimage, mem_closedPoints_iff, SetLike.mem_coe]
    constructor
    · rintro ⟨hp, hpc⟩; exact ⟨(hpt p hpc).mpr hp, hpc⟩
    · rintro ⟨hp, hpc⟩; exact ⟨(hpt p hpc).mp hp, hpc⟩
  calc T.base ⁻¹' ((Scheme.Modules.zeroSchemeIdeal s).support : Set X)
      = closure (T.base ⁻¹' ((Scheme.Modules.zeroSchemeIdeal s).support : Set X)) := hTZ.closure_eq.symm
    _ = closure (T.base ⁻¹' ((Scheme.Modules.zeroSchemeIdeal s).support : Set X) ∩ closedPoints X) :=
        (JacobsonSpace.closure_inter_closedPoints_eq_closure hTZ.isLocallyClosed).symm
    _ = closure (((Scheme.Modules.zeroSchemeIdeal s).support : Set X) ∩ closedPoints X) := by rw [key]
    _ = closure ((Scheme.Modules.zeroSchemeIdeal s).support : Set X) :=
        JacobsonSpace.closure_inter_closedPoints_eq_closure hZ.isLocallyClosed
    _ = ((Scheme.Modules.zeroSchemeIdeal s).support : Set X) := hZ.closure_eq
end S_AlgebraicGeometry_Scheme_Modules_IsInvertible_preimage_support_zeroSchemeIdeal_eq_of_forall_pullbackSection_eq_zero_iff_comp
end FermatProofs
end
section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry

theorem AlgebraicGeometry.Scheme.Modules.IsInvertible.preimage_support_zeroSchemeIdeal_eq_of_forall_pullbackSection_eq_zero_iff_comp
    {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType f]
    {M : X.Modules} (hM : Scheme.Modules.IsInvertible M) (s : 𝟙_ X.Modules ⟶ M) (T : X ⟶ X)
    (hs : ∀ z : Spec (CommRingCat.of k) ⟶ X, z ≫ f = 𝟙 _ →
      (Scheme.Modules.pullbackSection z s = 0 ↔ Scheme.Modules.pullbackSection (z ≫ T) s = 0)) :
    T.base ⁻¹' ((Scheme.Modules.zeroSchemeIdeal s).support : Set X) =
      ((Scheme.Modules.zeroSchemeIdeal s).support : Set X) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_preimage_support_zeroSchemeIdeal_eq_of_forall_pullbackSection_eq_zero_iff_comp.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_ideal_zeroSchemeIdeal_eq_span_of_app_eq_smul_monoidalV2

set_option autoImplicit false

universe u

p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_ideal_zeroSchemeIdeal_eq_span_of_app_eq_smul_monoidalV2.AlgebraicGeometry"

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "Scheme.Modules.Hom.app_smul Surjective Scheme.Modules.Hom.comp_app Scheme.Modules.Hom Scheme Scheme.Modules.Hom.id_app Scheme.Opens.topIso_hom Scheme.Modules Scheme.Opens Scheme.Modules.map_smul Scheme.Modules.IsInvertible Scheme.Modules.IsFrameOn Scheme.Modules.toUnitSection Scheme.Modules.ofUnitSection Scheme.Modules.ofUnitSection_toUnitSection Scheme.Modules.ofUnitSection_injective Scheme.Modules.ofUnitSection_map Scheme.Modules.ofUnitSection_smul Scheme.Modules.restrictSection Scheme.Modules.coeff Scheme.Modules.zeroSchemeIdeal Scheme.Modules.restrictIsoOfLE Scheme.Modules.restrict_smul_eq"
namespace Scheme
p2m_export "AlgebraicGeometry.Scheme" "Modules.Hom.app_smul Hom.id_app Hom Γ Modules.Hom.comp_app topIso_hom Modules.Hom topIso Modules.Hom.id_app Opens.topIso_hom affineOpens Hom.comp_app Modules Opens Modules.map_smul restrict Modules.IsInvertible Modules.IsFrameOn Modules.toUnitSection Modules.ofUnitSection Modules.ofUnitSection_toUnitSection Modules.ofUnitSection_injective Modules.ofUnitSection_map Modules.ofUnitSection_smul Modules.restrictSection Modules.coeff Modules.zeroSchemeIdeal Modules.restrictIsoOfLE Modules.restrict_smul_eq"
namespace Modules
p2m_export "AlgebraicGeometry.Scheme.Modules" "Hom.app_smul presheaf Hom.comp_app Hom Hom.id_app restrict map_smul IsInvertible IsFrameOn toUnitSection ofUnitSection ofUnitSection_toUnitSection ofUnitSection_injective ofUnitSection_map ofUnitSection_smul restrictSection coeff zeroSchemeIdeal restrictIsoOfLE restrict_smul_eq"
namespace ZFrameAux
p2m_open "AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme AlgebraicGeometry"

variable {X : Scheme.{u}}

lemma app_map {M N : X.Modules} (φ : M ⟶ N) {U V : X.Opens} (i : V ⟶ U) (x : Γ(M, U)) :
    φ.app V (M.presheaf.map i.op x) = N.presheaf.map i.op (φ.app U x) := by
  simpa using ConcreteCategory.congr_hom (φ.mapPresheaf.naturality i.op) x

lemma map_toUnitSection_one {U V : X.Opens} (i : V ⟶ U) :
    (𝟙_ X.Modules).presheaf.map i.op (Scheme.Modules.toUnitSection U 1) = Scheme.Modules.toUnitSection V 1 := by
  apply Scheme.Modules.ofUnitSection_injective
  rw [Scheme.Modules.ofUnitSection_map, Scheme.Modules.ofUnitSection_toUnitSection,
    Scheme.Modules.ofUnitSection_toUnitSection, map_one]

lemma presheaf_map_map {A B C : X.Opens} (f : B ⟶ A) (g : C ⟶ B) (k : C ⟶ A) (x : Γ(X, A)) :
    X.presheaf.map g.op (X.presheaf.map f.op x) = X.presheaf.map k.op x := by
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, Subsingleton.elim (g ≫ f) k]

end AlgebraicGeometry.Scheme.Modules.ZFrameAux

open AlgebraicGeometry.Scheme.Modules.ZFrameAux in
theorem solution
    {X : Scheme.{u}} {N : X.Modules} (hN : Scheme.Modules.IsInvertible N)
    {V : X.Opens} (Ω : Γ(N, V)) (hΩ : Scheme.Modules.IsFrameOn Ω V)
    (σ : 𝟙_ X.Modules ⟶ N) (c : Γ(X, V))
    (hσ : σ.app V (Scheme.Modules.toUnitSection V 1) = c • Ω)
    (U : X.affineOpens) (hUV : U.1 ≤ V) :
    (Scheme.Modules.zeroSchemeIdeal σ).ideal U = Ideal.span {X.presheaf.map (homOfLE hUV).op c} := by

  obtain ⟨e⟩ := hΩ.nonempty_pullback_iso_unit_monoidalV2 U.1 hUV hUV
  let τ : N.restrict U.1.ι ≅ 𝟙_ (U.1 : Scheme.{u}).Modules := Scheme.Modules.restrictIsoOfLE le_rfl e
  rw [((hN.coeffIdeal_le_and_ideal_zeroSchemeIdeal_eq_monoidalV2 σ).2 U τ).1]

  have hi : U.1.ι ''ᵁ ⊤ ≤ V := (le_of_eq U.1.ι_image_top).trans hUV
  let c' : Γ((U.1 : Scheme.{u}), ⊤) := (X.presheaf.map (homOfLE hi).op c : Γ(X, U.1.ι ''ᵁ ⊤))
  let Ω' : Γ(N.restrict U.1.ι, ⊤) := (N.presheaf.map (homOfLE hi).op Ω : Γ(N, U.1.ι ''ᵁ ⊤))
  have hres : Scheme.Modules.restrictSection σ U.1 = c' • Ω' := by
    refine Eq.trans ?_ (Scheme.Modules.restrict_smul_eq ⊤ c' Ω').symm
    change σ.app (U.1.ι ''ᵁ ⊤) (Scheme.Modules.toUnitSection _ 1) =
      X.presheaf.map (homOfLE hi).op c • N.presheaf.map (homOfLE hi).op Ω
    rw [← map_toUnitSection_one (homOfLE hi), app_map, hσ, Scheme.Modules.map_smul]

  have htt_smul : ∀ (g : Γ((U.1 : Scheme.{u}), ⊤)) (y : Γ(N.restrict U.1.ι, ⊤)),
      τ.hom.app ⊤ (g • y) = g • τ.hom.app ⊤ y := fun g y => Scheme.Modules.Hom.app_smul τ.hom g y
  have htt_surj : Function.Surjective (τ.hom.app ⊤) := fun z => ⟨τ.inv.app ⊤ z, by
    change (τ.inv.app ⊤ ≫ τ.hom.app ⊤) z = z
    rw [← Scheme.Modules.Hom.comp_app, τ.inv_hom_id, Scheme.Modules.Hom.id_app]; rfl⟩

  have hΩ' : Scheme.Modules.IsFrameOn (N.presheaf.map (homOfLE hi).op Ω) (U.1.ι ''ᵁ ⊤) :=
    (hΩ.map (homOfLE hi)).mono hi
  let u : Γ((U.1 : Scheme.{u}), ⊤) := Scheme.Modules.ofUnitSection ⊤ (τ.hom.app ⊤ Ω')
  have hu : IsUnit u := by
    obtain ⟨y, hy⟩ := htt_surj (Scheme.Modules.toUnitSection ⊤ 1)
    obtain ⟨g, hg⟩ := (hΩ' le_rfl le_rfl).2 (show Γ(N, U.1.ι ''ᵁ ⊤) from y)

    have hg' : (show Γ((U.1 : Scheme.{u}), ⊤) from g) • Ω' = y := by
      rw [Scheme.Modules.restrict_smul_eq]
      simp at hg
      exact hg
    refine isUnit_iff_exists_inv'.mpr ⟨g, ?_⟩
    have h1 := congrArg (fun m => Scheme.Modules.ofUnitSection ⊤ (τ.hom.app ⊤ m)) hg'
    simp only at h1
    rw [htt_smul, Scheme.Modules.ofUnitSection_smul, hy, Scheme.Modules.ofUnitSection_toUnitSection] at h1
    exact h1

  have hcoeff : Scheme.Modules.coeff σ U.1 τ.hom = U.1.topIso.hom (c' * u) := by
    unfold Scheme.Modules.coeff
    rw [hres, htt_smul, Scheme.Modules.ofUnitSection_smul]
  rw [hcoeff, map_mul, Ideal.span_singleton_mul_right_unit (hu.map _)]

  congr 2
  change U.1.topIso.hom (X.presheaf.map (homOfLE hi).op c) = _
  rw [Scheme.Opens.topIso_hom]
  exact presheaf_map_map (homOfLE hi) _ (homOfLE hUV) c
end S_AlgebraicGeometry_Scheme_Modules_IsInvertible_ideal_zeroSchemeIdeal_eq_span_of_app_eq_smul_monoidalV2
end FermatProofs
end
section
attribute [-instance] SheafOfModules.isIso_ihomModelToIhom
attribute [-simp] PresheafOfModules.InternalHom.IsSheafAux.appAt_toPresheafHom SheafOfModules.ihomSectionsEquivFamily_unit AlgebraicGeometry.Scheme.Modules.restrictHomEquivFamily_apply SheafOfModules.ihomEval_unit_app AlgebraicGeometry.Scheme.Modules.ihomEval_zero_right AlgebraicGeometry.Scheme.Modules.ihomEval_zero_left AlgebraicGeometry.Scheme.Modules.homOfFamily_app_apply SheafOfModules.unit_ihomSectionsEquivFamily AlgebraicGeometry.Scheme.Modules.familyOfHom_app AlgebraicGeometry.Scheme.Modules.restrictUnitIso_hom_app_apply AlgebraicGeometry.Scheme.Modules.restrictUnitIso_inv_app_apply AlgebraicGeometry.Scheme.Modules.restrictHomOfFamily_app_apply AlgebraicGeometry.Scheme.Modules.restrictHomEquivFamily_symm_apply

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry

theorem AlgebraicGeometry.Scheme.Modules.IsInvertible.ideal_zeroSchemeIdeal_eq_span_of_app_eq_smul_monoidalV2
    {X : Scheme.{u}} {N : X.Modules} (hN : Scheme.Modules.IsInvertible N)
    {V : X.Opens} (Ω : Γ(N, V)) (hΩ : Scheme.Modules.IsFrameOn Ω V)
    (σ : 𝟙_ X.Modules ⟶ N) (c : Γ(X, V))
    (hσ : σ.app V (Scheme.Modules.toUnitSection V 1) = c • Ω)
    (U : X.affineOpens) (hUV : U.1 ≤ V) :
    (Scheme.Modules.zeroSchemeIdeal σ).ideal U = Ideal.span {X.presheaf.map (homOfLE hUV).op c} := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_ideal_zeroSchemeIdeal_eq_span_of_app_eq_smul_monoidalV2.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_nonempty_iso_of_zeroSchemeIdeal_eq
attribute [-instance] SheafOfModules.isIso_ihomModelToIhom
attribute [-simp] PresheafOfModules.InternalHom.IsSheafAux.appAt_toPresheafHom SheafOfModules.ihomSectionsEquivFamily_unit AlgebraicGeometry.Scheme.Modules.restrictHomEquivFamily_apply SheafOfModules.ihomEval_unit_app AlgebraicGeometry.Scheme.Modules.ihomEval_zero_right AlgebraicGeometry.Scheme.Modules.ihomEval_zero_left AlgebraicGeometry.Scheme.Modules.homOfFamily_app_apply SheafOfModules.unit_ihomSectionsEquivFamily AlgebraicGeometry.Scheme.Modules.familyOfHom_app AlgebraicGeometry.Scheme.Modules.restrictUnitIso_hom_app_apply AlgebraicGeometry.Scheme.Modules.restrictUnitIso_inv_app_apply AlgebraicGeometry.Scheme.Modules.restrictHomOfFamily_app_apply AlgebraicGeometry.Scheme.Modules.restrictHomEquivFamily_symm_apply

set_option autoImplicit false

universe u

p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry"

namespace B1Aux

variable {X : Scheme.{u}}

lemma app_map {M N : X.Modules} (φ : M ⟶ N) {U V : X.Opens} (i : V ⟶ U) (x : Γ(M, U)) :
    φ.app V (M.presheaf.map i.op x) = N.presheaf.map i.op (φ.app U x) := by
  simpa using ConcreteCategory.congr_hom (φ.mapPresheaf.naturality i.op) x

lemma map_toUnitSection_one {U V : X.Opens} (i : V ⟶ U) :
    (𝟙_ X.Modules).presheaf.map i.op (Scheme.Modules.toUnitSection U 1) =
      Scheme.Modules.toUnitSection V 1 := by
  apply Scheme.Modules.ofUnitSection_injective
  rw [Scheme.Modules.ofUnitSection_map, Scheme.Modules.ofUnitSection_toUnitSection,
    Scheme.Modules.ofUnitSection_toUnitSection, map_one]

lemma mod_map_map (M : X.Modules) {A B C : X.Opens} (f : B ⟶ A) (g : C ⟶ B) (k : C ⟶ A)
    (x : Γ(M, A)) :
    M.presheaf.map g.op (M.presheaf.map f.op x) = M.presheaf.map k.op x := by
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, Subsingleton.elim (g ≫ f) k]

lemma ring_map_map {A B C : X.Opens} (f : B ⟶ A) (g : C ⟶ B) (k : C ⟶ A) (x : Γ(X, A)) :
    X.presheaf.map g.op (X.presheaf.map f.op x) = X.presheaf.map k.op x := by
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, Subsingleton.elim (g ≫ f) k]

lemma mod_map_id (M : X.Modules) {A : X.Opens} (f : A ⟶ A) (x : Γ(M, A)) :
    M.presheaf.map f.op x = x := by
  rw [Subsingleton.elim f (𝟙 A), op_id, CategoryTheory.Functor.map_id]; rfl

lemma ring_map_id {A : X.Opens} (f : A ⟶ A) (x : Γ(X, A)) : X.presheaf.map f.op x = x := by
  rw [Subsingleton.elim f (𝟙 A), op_id, CategoryTheory.Functor.map_id]; rfl

lemma app_one_eq_map {M : X.Modules} (s : 𝟙_ X.Modules ⟶ M) {U W : X.Opens} (i : W ⟶ U) :
    s.app W (Scheme.Modules.toUnitSection W 1) =
      M.presheaf.map i.op (s.app U (Scheme.Modules.toUnitSection U 1)) := by
  rw [← map_toUnitSection_one i, app_map]

lemma isFrameOn_smul {M : X.Modules} {U V : X.Opens} {e : Γ(M, U)} (he : Scheme.Modules.IsFrameOn e V)
    {u : Γ(X, U)} (hu : IsUnit u) : Scheme.Modules.IsFrameOn (u • e) V := by
  intro W hWU hWV
  have hb := he hWU hWV
  rw [Scheme.Modules.map_smul]
  obtain ⟨v, rfl⟩ := hu
  let uW : (Γ(X, W))ˣ := Units.map (X.presheaf.map (homOfLE hWU).op).hom.toMonoidHom v
  have : (fun g : Γ(X, W) => g • ((X.presheaf.map (homOfLE hWU).op (v : Γ(X, U))) •
      M.presheaf.map (homOfLE hWU).op e)) =
      (fun g : Γ(X, W) => g • M.presheaf.map (homOfLE hWU).op e) ∘ (fun g => g * (uW : Γ(X, W))) := by
    funext g
    simp only [Function.comp_apply, smul_smul]
    rfl
  rw [this]
  exact hb.comp (uW.mulRight_bijective)

lemma exists_chart {M M' : X.Modules} (hM : Scheme.Modules.IsInvertible M)
    (hM' : Scheme.Modules.IsInvertible M') (x : X) :
    ∃ (V : X.affineOpens) (e : Γ(M, V.1)) (e' : Γ(M', V.1)),
      x ∈ V.1 ∧ Scheme.Modules.IsFrameOn e V.1 ∧ Scheme.Modules.IsFrameOn e' V.1 := by
  obtain ⟨U, f, hxU, hf⟩ := hM.exists_isFrameOn_monoidalV2 x
  obtain ⟨U', f', hxU', hf'⟩ := hM'.exists_isFrameOn_monoidalV2 x
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVle⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (show x ∈ U ⊓ U' from ⟨hxU, hxU'⟩)
      (U ⊓ U').isOpen
  have h1 : V ≤ U := fun y hy => (hVle hy).1
  have h2 : V ≤ U' := fun y hy => (hVle hy).2
  exact ⟨⟨V, hV⟩, M.presheaf.map (homOfLE h1).op f, M'.presheaf.map (homOfLE h2).op f', hxV,
    (hf.map (homOfLE h1)).mono h1, (hf'.map (homOfLE h2)).mono h2⟩

lemma exists_coord {M : X.Modules} {V : X.Opens} {e : Γ(M, V)} (he : Scheme.Modules.IsFrameOn e V)
    (s : 𝟙_ X.Modules ⟶ M) :
    ∃ a : Γ(X, V), s.app V (Scheme.Modules.toUnitSection V 1) = a • e := by
  obtain ⟨a, ha⟩ := (he le_rfl le_rfl).2 (s.app V (Scheme.Modules.toUnitSection V 1))
  refine ⟨a, ?_⟩
  rw [← ha, mod_map_id]

noncomputable def frameEquiv {M : X.Modules} {V : X.Opens} (e : Γ(M, V))
    (he : Scheme.Modules.IsFrameOn e V) {W : X.Opens} (hW : W ≤ V) :
    Γ(X, W) ≃ₗ[Γ(X, W)] Γ(M, W) :=
  LinearEquiv.ofBijective
    ((LinearMap.id : Γ(X, W) →ₗ[Γ(X, W)] Γ(X, W)).smulRight (M.presheaf.map (homOfLE hW).op e)) (by
    have h : ⇑((LinearMap.id : Γ(X, W) →ₗ[Γ(X, W)] Γ(X, W)).smulRight
          (M.presheaf.map (homOfLE hW).op e))
        = fun g : Γ(X, W) => g • M.presheaf.map (homOfLE hW).op e := by
      funext g; simp [LinearMap.smulRight_apply]
    rw [h]; exact he hW hW)

lemma frameEquiv_apply {M : X.Modules} {V : X.Opens} (e : Γ(M, V))
    (he : Scheme.Modules.IsFrameOn e V) {W : X.Opens} (hW : W ≤ V) (g : Γ(X, W)) :
    frameEquiv e he hW g = g • M.presheaf.map (homOfLE hW).op e := by
  simp [frameEquiv, LinearMap.smulRight_apply]

lemma frameEquiv_symm_smul {M : X.Modules} {V : X.Opens} (e : Γ(M, V))
    (he : Scheme.Modules.IsFrameOn e V) {W : X.Opens} (hW : W ≤ V) (g : Γ(X, W)) :
    (frameEquiv e he hW).symm (g • M.presheaf.map (homOfLE hW).op e) = g := by
  rw [LinearEquiv.symm_apply_eq, frameEquiv_apply]

noncomputable def localMap {M M' : X.Modules} {V : X.Opens} (e : Γ(M, V))
    (he : Scheme.Modules.IsFrameOn e V) (e' : Γ(M', V)) (u : Γ(X, V)) {W : X.Opens} (hW : W ≤ V) :
    Γ(M, W) →ₗ[Γ(X, W)] Γ(M', W) :=
  ((LinearMap.id : Γ(X, W) →ₗ[Γ(X, W)] Γ(X, W)).smulRight
      (X.presheaf.map (homOfLE hW).op u • M'.presheaf.map (homOfLE hW).op e')).comp
    (frameEquiv e he hW).symm.toLinearMap

lemma localMap_smul {M M' : X.Modules} {V : X.Opens} (e : Γ(M, V))
    (he : Scheme.Modules.IsFrameOn e V) (e' : Γ(M', V)) (u : Γ(X, V)) {W : X.Opens} (hW : W ≤ V)
    (g : Γ(X, W)) :
    localMap e he e' u hW (g • M.presheaf.map (homOfLE hW).op e) =
      (g * X.presheaf.map (homOfLE hW).op u) • M'.presheaf.map (homOfLE hW).op e' := by
  simp only [localMap, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, frameEquiv_symm_smul,
    LinearMap.smulRight_apply, LinearMap.id_apply, smul_smul]

lemma app_one_eq_smul {M : X.Modules} (s : 𝟙_ X.Modules ⟶ M) {V W : X.Opens} (hW : W ≤ V)
    {e : Γ(M, V)} {a : Γ(X, V)} (hs : s.app V (Scheme.Modules.toUnitSection V 1) = a • e) :
    s.app W (Scheme.Modules.toUnitSection W 1) =
      X.presheaf.map (homOfLE hW).op a • M.presheaf.map (homOfLE hW).op e := by
  rw [app_one_eq_map s (homOfLE hW), hs, Scheme.Modules.map_smul]

lemma localMap_app_one {M M' : X.Modules} (s : 𝟙_ X.Modules ⟶ M) (s' : 𝟙_ X.Modules ⟶ M')
    {V : X.Opens} (e : Γ(M, V)) (he : Scheme.Modules.IsFrameOn e V) (e' : Γ(M', V))
    (u a : Γ(X, V))
    (hs : s.app V (Scheme.Modules.toUnitSection V 1) = a • e)
    (hs' : s'.app V (Scheme.Modules.toUnitSection V 1) = (u * a) • e')
    {W : X.Opens} (hW : W ≤ V) :
    localMap e he e' u hW (s.app W (Scheme.Modules.toUnitSection W 1)) =
      s'.app W (Scheme.Modules.toUnitSection W 1) := by
  rw [app_one_eq_smul s hW hs, localMap_smul, app_one_eq_smul s' hW hs', map_mul, mul_comm]

lemma localMap_eq [IsIntegral X] {M M' : X.Modules} (s : 𝟙_ X.Modules ⟶ M) (s' : 𝟙_ X.Modules ⟶ M')
    {V₁ : X.Opens} (e₁ : Γ(M, V₁)) (he₁ : Scheme.Modules.IsFrameOn e₁ V₁) (e₁' : Γ(M', V₁))
    (he₁' : Scheme.Modules.IsFrameOn e₁' V₁) (u₁ a₁ : Γ(X, V₁))
    (hs₁ : s.app V₁ (Scheme.Modules.toUnitSection V₁ 1) = a₁ • e₁)
    (hs₁' : s'.app V₁ (Scheme.Modules.toUnitSection V₁ 1) = (u₁ * a₁) • e₁') (ha₁ : a₁ ≠ 0)
    {V₂ : X.Opens} (e₂ : Γ(M, V₂)) (he₂ : Scheme.Modules.IsFrameOn e₂ V₂) (e₂' : Γ(M', V₂))
    (u₂ a₂ : Γ(X, V₂))
    (hs₂ : s.app V₂ (Scheme.Modules.toUnitSection V₂ 1) = a₂ • e₂)
    (hs₂' : s'.app V₂ (Scheme.Modules.toUnitSection V₂ 1) = (u₂ * a₂) • e₂')
    {W : X.Opens} (h₁ : W ≤ V₁) (h₂ : W ≤ V₂) :
    localMap e₁ he₁ e₁' u₁ h₁ = localMap e₂ he₂ e₂' u₂ h₂ := by

  have k₁ := localMap_app_one s s' e₁ he₁ e₁' u₁ a₁ hs₁ hs₁' h₁
  have k₂ := localMap_app_one s s' e₂ he₂ e₂' u₂ a₂ hs₂ hs₂' h₂
  set sW := s.app W (Scheme.Modules.toUnitSection W 1) with hsW
  set aW := X.presheaf.map (homOfLE h₁).op a₁ with haW
  set eW := M.presheaf.map (homOfLE h₁).op e₁ with heW
  set eW' := M'.presheaf.map (homOfLE h₁).op e₁' with heW'
  have hsW' : sW = aW • eW := app_one_eq_smul s h₁ hs₁
  apply LinearMap.ext
  intro m
  obtain ⟨g, rfl⟩ := (he₁ h₁ h₁).2 m

  have hm : aW • (g • eW) = g • sW := by rw [hsW', smul_smul, smul_smul, mul_comm]
  have key : ∀ (L : Γ(M, W) →ₗ[Γ(X, W)] Γ(M', W)),
      L sW = s'.app W (Scheme.Modules.toUnitSection W 1) →
      aW • L (g • eW) = g • s'.app W (Scheme.Modules.toUnitSection W 1) := by
    intro L hL
    rw [← L.map_smul, hm, L.map_smul, hL]
  have hdiff : aW • (localMap e₁ he₁ e₁' u₁ h₁ (g • eW) - localMap e₂ he₂ e₂' u₂ h₂ (g • eW)) = 0 := by
    rw [smul_sub, key _ k₁, key _ k₂, sub_self]
  obtain ⟨d, hd⟩ := (he₁' h₁ h₁).2
    (localMap e₁ he₁ e₁' u₁ h₁ (g • eW) - localMap e₂ he₂ e₂' u₂ h₂ (g • eW))
  change d • eW' = _ at hd
  rw [← hd, smul_smul, he₁'.smul_eq_zero_iff h₁ h₁] at hdiff

  have hd0 : d = 0 := by
    rcases (W : Set X).eq_empty_or_nonempty with hW | hW
    · obtain rfl : W = ⊥ := SetLike.ext' hW
      exact Subsingleton.elim _ _
    · haveI : Nonempty W := hW.to_subtype
      have haW0 : aW ≠ 0 := fun h0 =>
        ha₁ (map_injective_of_isIntegral X (homOfLE h₁) (by rw [map_zero]; exact h0))
      exact (mul_eq_zero.mp hdiff).resolve_left haW0
  rw [hd0, zero_smul] at hd
  exact (sub_eq_zero.mp hd.symm)

end B1Aux

open B1Aux in
theorem solution
    {X : Scheme.{u}} [IsIntegral X] {M M' : X.Modules}
    (hM : Scheme.Modules.IsInvertible M) (hM' : Scheme.Modules.IsInvertible M')
    (s : 𝟙_ X.Modules ⟶ M) (s' : 𝟙_ X.Modules ⟶ M') (hs : s ≠ 0)
    (h : Scheme.Modules.zeroSchemeIdeal s = Scheme.Modules.zeroSchemeIdeal s') :
    Nonempty (M ≅ M') := by
  classical

  choose V e e' hxV he he' using fun x : X => exists_chart hM hM' x
  choose a ha using fun x : X => exists_coord (he x) s
  choose a' ha' using fun x : X => exists_coord (he' x) s'
  have hne : ∀ x : X, Nonempty ((V x).1) := fun x => ⟨⟨x, hxV x⟩⟩

  have hZ : ∀ x : X, (Scheme.Modules.zeroSchemeIdeal s).ideal (V x) = Ideal.span {a x} := by
    intro x
    have := hM.ideal_zeroSchemeIdeal_eq_span_of_app_eq_smul_monoidalV2 (e x) (he x) s (a x) (ha x)
      (V x) le_rfl
    rwa [ring_map_id] at this
  have hZ' : ∀ x : X, (Scheme.Modules.zeroSchemeIdeal s').ideal (V x) = Ideal.span {a' x} := by
    intro x
    have := hM'.ideal_zeroSchemeIdeal_eq_span_of_app_eq_smul_monoidalV2 (e' x) (he' x) s' (a' x)
      (ha' x) (V x) le_rfl
    rwa [ring_map_id] at this

  have ha0 : ∀ x : X, a x ≠ 0 := by
    intro x hax
    apply hM.genericPoint_notMem_support_zeroSchemeIdeal_monoidalV2 s hs
    have hη : genericPoint X ∈ (V x).1 :=
      ((genericPoint_spec X).mem_open_set_iff (V x).1.isOpen).mpr ⟨x, trivial, hxV x⟩
    rw [Scheme.IdealSheafData.mem_support_iff_of_mem (U := V x) hη, hZ x, hax,
      Scheme.mem_zeroLocus_iff]
    intro f hf
    have hf0 : f = 0 := by simpa using hf
    rw [hf0, Scheme.basicOpen_zero]
    exact fun hbot => hbot

  have hu : ∀ x : X, ∃ u : Γ(X, (V x).1), IsUnit u ∧ a' x = u * a x := by
    intro x
    haveI := hne x
    have hsp : Ideal.span {a x} = Ideal.span {a' x} := by rw [← hZ x, ← hZ' x, h]
    obtain ⟨v, hv⟩ := Ideal.span_singleton_eq_span_singleton.mp hsp
    exact ⟨v, v.isUnit, by rw [← hv, mul_comm]⟩
  choose u hu hau using hu
  have ha'' : ∀ x : X, s'.app (V x).1 (Scheme.Modules.toUnitSection (V x).1 1) = (u x * a x) • e' x :=
    fun x => by rw [ha' x, hau x]

  have hcov : (⨆ x : X, (V x).1) = ⊤ :=
    eq_top_iff.mpr fun y _ => TopologicalSpace.Opens.mem_iSup.mpr ⟨y, hxV y⟩

  let f : ∀ W : X.Opens, (∃ x : X, W ≤ (V x).1) → (Γ(M, W) →ₗ[Γ(X, W)] Γ(M', W)) :=
    fun W hW => localMap (e hW.choose) (he hW.choose) (e' hW.choose) (u hW.choose) hW.choose_spec
  have hf : ∀ (W : X.Opens) (hW : ∃ x : X, W ≤ (V x).1) (y : X) (hy : W ≤ (V y).1),
      f W hW = localMap (e y) (he y) (e' y) (u y) hy := fun W hW y hy =>
    localMap_eq s s' (e hW.choose) (he hW.choose) (e' hW.choose) (he' hW.choose) (u hW.choose)
      (a hW.choose) (ha hW.choose) (ha'' hW.choose) (ha0 hW.choose)
      (e y) (he y) (e' y) (u y) (a y) (ha y) (ha'' y) hW.choose_spec hy

  obtain ⟨F, hF, -⟩ := Scheme.Modules.existsUnique_hom_app_eq_of_iSup_eq_top M M'
    (fun x : X => (V x).1) hcov f (by
      intro W W' hW hle m
      obtain ⟨x, hx⟩ := hW
      have hW : (∃ x : X, W ≤ (V x).1) := ⟨x, hx⟩
      show M'.presheaf.map (homOfLE hle).op (f W hW m) = f W' _ (M.presheaf.map (homOfLE hle).op m)
      rw [hf W hW x hx, hf W' _ x (hle.trans hx)]
      obtain ⟨g, rfl⟩ := ((he x) hx hx).2 m
      change M'.presheaf.map (homOfLE hle).op
          (localMap (e x) (he x) (e' x) (u x) hx (g • M.presheaf.map (homOfLE hx).op (e x))) = _
      rw [localMap_smul, Scheme.Modules.map_smul, Scheme.Modules.map_smul, map_mul, mod_map_map,
        mod_map_map, ring_map_map, localMap_smul])

  have hFe : ∀ x : X, F.app (V x).1 (e x) = u x • e' x := by
    intro x
    rw [hF (V x).1 ⟨x, le_rfl⟩ (e x), hf (V x).1 ⟨x, le_rfl⟩ x le_rfl]
    have key := localMap_smul (e x) (he x) (e' x) (u x) (le_refl _) (1 : Γ(X, (V x).1))
    simp only [one_smul, one_mul, mod_map_id, ring_map_id] at key
    exact key
  haveI : IsIso F := Scheme.Modules.isIso_of_isFrameOn_of_iSup_eq_top_monoidalV2 F
    (fun x : X => (V x).1) hcov (fun x => e x) (fun x => u x • e' x) (fun x => he x)
    (fun x => isFrameOn_smul (he' x) (hu x)) hFe
  exact ⟨asIso F⟩
end S_AlgebraicGeometry_Scheme_Modules_IsInvertible_nonempty_iso_of_zeroSchemeIdeal_eq
end FermatProofs
end
section
attribute [-instance] SheafOfModules.isIso_ihomModelToIhom
attribute [-simp] AlgebraicGeometry.Scheme.Modules.tensorPow_zero AlgebraicGeometry.Scheme.Modules.tensorPow_succ AlgebraicGeometry.Scheme.Modules.tensorSections_zero_right AlgebraicGeometry.Scheme.Modules.map_unitSection AlgebraicGeometry.Scheme.Modules.tensorSectionsBilin_apply AlgebraicGeometry.Scheme.Modules.tensorPowSection_zero AlgebraicGeometry.Scheme.Modules.tensorSections_zero_left PresheafOfModules.InternalHom.IsSheafAux.appAt_toPresheafHom SheafOfModules.ihomSectionsEquivFamily_unit AlgebraicGeometry.Scheme.Modules.restrictHomEquivFamily_apply SheafOfModules.ihomEval_unit_app AlgebraicGeometry.Scheme.Modules.ihomEval_zero_right AlgebraicGeometry.Scheme.Modules.ihomEval_zero_left AlgebraicGeometry.Scheme.Modules.homOfFamily_app_apply SheafOfModules.unit_ihomSectionsEquivFamily AlgebraicGeometry.Scheme.Modules.familyOfHom_app AlgebraicGeometry.Scheme.Modules.restrictUnitIso_hom_app_apply AlgebraicGeometry.Scheme.Modules.restrictUnitIso_inv_app_apply AlgebraicGeometry.Scheme.Modules.restrictHomOfFamily_app_apply AlgebraicGeometry.Scheme.Modules.restrictHomEquivFamily_symm_apply

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry

theorem AlgebraicGeometry.Scheme.Modules.IsInvertible.nonempty_iso_of_zeroSchemeIdeal_eq
    {X : Scheme.{u}} [IsIntegral X] {M M' : X.Modules}
    (hM : Scheme.Modules.IsInvertible M) (hM' : Scheme.Modules.IsInvertible M')
    (s : 𝟙_ X.Modules ⟶ M) (s' : 𝟙_ X.Modules ⟶ M') (hs : s ≠ 0)
    (h : Scheme.Modules.zeroSchemeIdeal s = Scheme.Modules.zeroSchemeIdeal s') :
    Nonempty (M ≅ M') := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_nonempty_iso_of_zeroSchemeIdeal_eq.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_IdealSheafData_map_germ_ideal_comap_eq_of_base_eq_of_ringKrullDim_le_one

set_option autoImplicit false

universe u

p2m_open "CategoryTheory CategoryTheory.Limits AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_Scheme_IdealSheafData_map_germ_ideal_comap_eq_of_base_eq_of_ringKrullDim_le_one.AlgebraicGeometry TopologicalSpace"

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "Surjective Scheme.Hom Scheme Scheme.Hom.appIso_hom Scheme.Hom.preimage_image_eq Scheme.Hom.germ_stalkMap Scheme.IdealSheafData Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion"
namespace StalkComapFixed
p2m_open "AlgebraicGeometry"

theorem ideal_map_ringEquiv_eq {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [IsDomain R]
    [IsIntegrallyClosed R] (hdim : ringKrullDim R ≤ 1) (e : R ≃+* R) (J : Ideal R) :
    J.map (e : R →+* R) = J := by
  classical
  by_cases hJ : J = ⊥
  · subst hJ; exact Ideal.map_bot

  have hm : (IsLocalRing.maximalIdeal R).map (e : R →+* R) = IsLocalRing.maximalIdeal R := by
    haveI : (IsLocalRing.maximalIdeal R).IsMaximal := IsLocalRing.maximalIdeal.isMaximal R
    exact IsLocalRing.eq_maximalIdeal (Ideal.map_isMaximal_of_equiv e)
  by_cases hf : IsField R
  ·
    haveI := (Ring.isField_iff_isSimpleOrder_ideal.mp hf)
    rcases eq_bot_or_eq_top J with h | h
    · exact absurd h hJ
    · subst h; exact Ideal.map_top _
  ·
    haveI : Ring.KrullDimLE 1 R := Ring.krullDimLE_iff.mpr hdim
    have hmne : IsLocalRing.maximalIdeal R ≠ ⊥ := fun h =>
      hf (IsLocalRing.isField_iff_maximalIdeal_eq.mpr h)
    have hex : ∃! P : Ideal R, P ≠ ⊥ ∧ P.IsPrime :=
      ⟨IsLocalRing.maximalIdeal R, ⟨hmne, inferInstance⟩,
        fun Q hQ => IsLocalRing.eq_maximalIdeal (hQ.2.isMaximal_of_ne_bot hQ.1)⟩
    have t36 := (IsDiscreteValuationRing.TFAE R hf).out 4 7
    have key : ∀ (I : Ideal R), I ≠ ⊥ → ∃ n : ℕ, I = IsLocalRing.maximalIdeal R ^ n :=
      t36.mp ⟨‹IsIntegrallyClosed R›, hex⟩
    obtain ⟨n, rfl⟩ := key J hJ
    rw [Ideal.map_pow, hm]

variable {X : Scheme.{u}}

noncomputable def stalkIdeal (I : X.IdealSheafData) (U : X.affineOpens) (x : X) (hxU : x ∈ (U : X.Opens)) :
    Ideal (X.presheaf.stalk x) :=
  Ideal.map (X.presheaf.germ U x hxU).hom (I.ideal U)

theorem stalkIdeal_eq_of_le (I : X.IdealSheafData) {U V : X.affineOpens} (h : U ≤ V) (x : X)
    (hxU : x ∈ (U : X.Opens)) :
    stalkIdeal I U x hxU = stalkIdeal I V x (h hxU) := by
  unfold stalkIdeal
  have e := X.presheaf.germ_res (homOfLE (show (U : X.Opens) ≤ V from h)) x hxU
  rw [← I.map_ideal' (homOfLE (show (U : X.Opens) ≤ V from h)).op, Ideal.map_map, ← CommRingCat.hom_comp, e]

theorem stalkIdeal_eq (I : X.IdealSheafData) (U V : X.affineOpens) (x : X)
    (hxU : x ∈ (U : X.Opens)) (hxV : x ∈ (V : X.Opens)) :
    stalkIdeal I U x hxU = stalkIdeal I V x hxV := by
  obtain ⟨_, ⟨W, hW, rfl⟩, hxW, hWle⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (show x ∈ (U : X.Opens) ⊓ V from ⟨hxU, hxV⟩)
      ((U : X.Opens) ⊓ V).isOpen
  have hWU : (⟨W, hW⟩ : X.affineOpens) ≤ U := fun y hy => (hWle hy).1
  have hWV : (⟨W, hW⟩ : X.affineOpens) ≤ V := fun y hy => (hWle hy).2
  rw [← stalkIdeal_eq_of_le I hWU x hxW, ← stalkIdeal_eq_of_le I hWV x hxW]

theorem map_eqToHom_stalkIdeal (I : X.IdealSheafData) (U : X.affineOpens) {y x : X} (e : y = x)
    (hyU : y ∈ (U : X.Opens)) :
    Ideal.map (eqToHom (congrArg X.presheaf.stalk e) : X.presheaf.stalk y ⟶ X.presheaf.stalk x).hom
      (stalkIdeal I U y hyU) = stalkIdeal I U x (e ▸ hyU) := by
  subst e
  simp [Ideal.map_id]

theorem comap_inv_eq_map {A B : CommRingCat.{u}} (f : A ≅ B) (J : Ideal A) :
    J.comap f.inv.hom = J.map f.hom.hom := by
  ext b
  constructor
  · intro hb
    have : b = f.hom.hom (f.inv.hom b) := by
      rw [← CommRingCat.comp_apply, f.inv_hom_id]; rfl
    rw [this]
    exact Ideal.mem_map_of_mem _ hb
  · intro hb
    rw [Ideal.mem_comap]
    have hsurj : Function.Surjective f.hom.hom := fun c => ⟨f.inv.hom c, by
      rw [← CommRingCat.comp_apply, f.inv_hom_id]; rfl⟩
    obtain ⟨a, ha, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ hsurj).mp hb
    rw [← CommRingCat.comp_apply, f.hom_inv_id]
    exact ha

theorem stalkIdeal_comap (I : X.IdealSheafData) (σ : X ≅ X) (U : X.affineOpens) (x : X)
    (hxU : x ∈ (U : X.Opens)) :
    stalkIdeal (I.comap σ.hom) U x hxU =
      Ideal.map (σ.hom.stalkMap x).hom
        (stalkIdeal I ⟨σ.hom ''ᵁ U, U.2.image_of_isOpenImmersion σ.hom⟩ (σ.hom.base x) ⟨x, hxU, rfl⟩) := by
  unfold stalkIdeal
  rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion, comap_inv_eq_map, Ideal.map_map, Ideal.map_map,
    ← CommRingCat.hom_comp, ← CommRingCat.hom_comp]
  congr 2

  rw [Scheme.Hom.appIso_hom, Category.assoc,
    X.presheaf.germ_res (eqToHom (Scheme.Hom.preimage_image_eq σ.hom U).symm) x hxU,
    Scheme.Hom.germ_stalkMap]

end AlgebraicGeometry.StalkComapFixed

open AlgebraicGeometry.StalkComapFixed in
theorem solution
    {X : Scheme.{u}} (I : X.IdealSheafData) (σ : X ≅ X) (x : X) (hx : σ.hom.base x = x)
    [IsNoetherianRing (X.presheaf.stalk x)] [IsDomain (X.presheaf.stalk x)]
    [IsIntegrallyClosed (X.presheaf.stalk x)] (hdim : ringKrullDim (X.presheaf.stalk x) ≤ 1)
    (U : X.affineOpens) (hxU : x ∈ (U : X.Opens)) :
    Ideal.map (X.presheaf.germ U x hxU).hom ((I.comap σ.hom).ideal U) =
      Ideal.map (X.presheaf.germ U x hxU).hom (I.ideal U) := by
  change stalkIdeal (I.comap σ.hom) U x hxU = stalkIdeal I U x hxU
  rw [stalkIdeal_comap]

  set V : X.affineOpens := ⟨σ.hom ''ᵁ U, U.2.image_of_isOpenImmersion σ.hom⟩ with hV
  have hxV : x ∈ (V : X.Opens) := hx ▸ (⟨x, hxU, rfl⟩ : σ.hom.base x ∈ (V : X.Opens))
  have ht := map_eqToHom_stalkIdeal I V hx.symm hxV

  have hproof : (hx.symm ▸ hxV : σ.hom.base x ∈ (V : X.Opens)) = ⟨x, hxU, rfl⟩ := rfl
  rw [← ht, Ideal.map_map, ← CommRingCat.hom_comp, stalkIdeal_eq I V U x hxV hxU]

  set φ : X.presheaf.stalk x ⟶ X.presheaf.stalk x :=
    eqToHom (congrArg X.presheaf.stalk hx.symm) ≫ σ.hom.stalkMap x with hφ
  haveI : IsIso (σ.hom.stalkMap x) := inferInstance
  haveI : IsIso φ := by rw [hφ]; infer_instance
  have := ideal_map_ringEquiv_eq hdim (asIso φ).commRingCatIsoToRingEquiv (stalkIdeal I U x hxU)
  exact this
end S_AlgebraicGeometry_Scheme_IdealSheafData_map_germ_ideal_comap_eq_of_base_eq_of_ringKrullDim_le_one
end FermatProofs
end
section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem AlgebraicGeometry.Scheme.IdealSheafData.map_germ_ideal_comap_eq_of_base_eq_of_ringKrullDim_le_one
    {X : Scheme.{u}} (I : X.IdealSheafData) (σ : X ≅ X) (x : X) (hx : σ.hom.base x = x)
    [IsNoetherianRing (X.presheaf.stalk x)] [IsDomain (X.presheaf.stalk x)]
    [IsIntegrallyClosed (X.presheaf.stalk x)] (hdim : ringKrullDim (X.presheaf.stalk x) ≤ 1)
    (U : X.affineOpens) (hxU : x ∈ (U : X.Opens)) :
    Ideal.map (X.presheaf.germ U x hxU).hom ((I.comap σ.hom).ideal U) =
      Ideal.map (X.presheaf.germ U x hxU).hom (I.ideal U) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_IdealSheafData_map_germ_ideal_comap_eq_of_base_eq_of_ringKrullDim_le_one.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_zeroSchemeIdeal_eq_of_forall_ringKrullDim_le_one_map_germ_ideal_eq

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry"

namespace ZeroSchemeCodimensionOne

theorem span_singleton_le_of_forall_height_eq_one {A : Type*} [CommRing A] [IsDomain A] [IsNoetherianRing A]
    [IsIntegrallyClosed A] {g g' : A} (hg' : g' ≠ 0)
    (h : ∀ (p : Ideal A) [p.IsPrime], p.height = 1 → ∃ r t : A, t ∉ p ∧ g * t = r * g') :
    Ideal.span {g} ≤ Ideal.span {g'} := by
  classical
  let K := FractionRing A
  have hK : (algebraMap A K g') ≠ 0 := fun h0 => hg' ((IsFractionRing.injective A K) (by rw [h0, map_zero]))
  obtain ⟨r₀, hr₀⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_forall_height_eq_one K (algebraMap A K g / algebraMap A K g')
    (fun p _ hp => by
      obtain ⟨r, t, ht, hrt⟩ := h p hp
      refine ⟨r, t, ht, ?_⟩
      rw [div_mul_eq_mul_div, ← map_mul, hrt, map_mul, mul_div_assoc, div_self hK, mul_one])
  rw [Ideal.span_singleton_le_span_singleton]
  refine ⟨r₀, IsFractionRing.injective A K ?_⟩
  rw [map_mul, hr₀, mul_div_cancel₀ _ hK]

variable {X : Scheme.{u}}

theorem exists_mul_eq_mul_of_span_map_eq {A : Type*} [CommRing A] (p : Ideal A) [p.IsPrime] (S : Type*) [CommRing S]
    [Algebra A S] [IsLocalization.AtPrime S p] (g g' : A)
    (h : Ideal.span {algebraMap A S g} = Ideal.span {algebraMap A S g'}) :
    ∃ r t : A, t ∉ p ∧ g * t = r * g' := by
  have hmem : algebraMap A S g ∈ Ideal.span {algebraMap A S g'} := h ▸ Ideal.mem_span_singleton_self _
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp hmem
  obtain ⟨⟨r, t⟩, rfl⟩ := IsLocalization.mk'_surjective p.primeCompl a
  have h1 : algebraMap A S (g * (t : A)) = algebraMap A S (r * g') := by
    rw [map_mul, map_mul, ← ha, mul_assoc, mul_comm (algebraMap A S g') (algebraMap A S (t : A)), ← mul_assoc,
      IsLocalization.mk'_spec]
  obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists p.primeCompl S).mp h1
  refine ⟨(c : A) * r, (c : A) * (t : A), fun hmem' => ?_, ?_⟩
  · rcases (Ideal.IsPrime.mem_or_mem ‹p.IsPrime› hmem') with hc' | ht'
    · exact c.2 hc'
    · exact t.2 ht'
  · calc g * ((c : A) * (t : A)) = (c : A) * (g * (t : A)) := by ring
      _ = (c : A) * (r * g') := hc
      _ = (c : A) * r * g' := by ring

end ZeroSchemeCodimensionOne

open ZeroSchemeCodimensionOne in
theorem solution
    {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
    (hX : ∀ x : X, IsDomain (X.presheaf.stalk x) ∧ IsIntegrallyClosed (X.presheaf.stalk x))
    {M M' : X.Modules} (hM : Scheme.Modules.IsInvertible M) (hM' : Scheme.Modules.IsInvertible M')
    (s : 𝟙_ X.Modules ⟶ M) (s' : 𝟙_ X.Modules ⟶ M') (hs : s ≠ 0)
    (h : ∀ x : X, ringKrullDim (X.presheaf.stalk x) ≤ 1 → ∀ (U : X.affineOpens) (hxU : x ∈ (U : X.Opens)),
      Ideal.map (X.presheaf.germ U x hxU).hom ((Scheme.Modules.zeroSchemeIdeal s).ideal U) =
        Ideal.map (X.presheaf.germ U x hxU).hom ((Scheme.Modules.zeroSchemeIdeal s').ideal U)) :
    Scheme.Modules.zeroSchemeIdeal s = Scheme.Modules.zeroSchemeIdeal s' := by
  classical

  have affine : ∀ (U : X.affineOpens) (x₀ : X) (_ : x₀ ∈ (U : X.Opens))
      (τ : M.restrict U.1.ι ≅ 𝟙_ (U.1 : Scheme.{u}).Modules) (τ' : M'.restrict U.1.ι ≅ 𝟙_ (U.1 : Scheme.{u}).Modules),
      (Scheme.Modules.zeroSchemeIdeal s).ideal U = (Scheme.Modules.zeroSchemeIdeal s').ideal U := by
    intro U x₀ hx₀ τ τ'
    have hU : IsAffineOpen (U : X.Opens) := U.2
    haveI : Nonempty (U : X.Opens) := ⟨⟨x₀, hx₀⟩⟩
    haveI : IsDomain Γ(X, U) := IsIntegral.component_integral (U : X.Opens)
    haveI : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian U

    have hmemU : ∀ P : PrimeSpectrum Γ(X, U), hU.fromSpec.base P ∈ (U : X.Opens) := fun P => by
      have : hU.fromSpec.base P ∈ Set.range hU.fromSpec.base := ⟨P, rfl⟩
      rwa [hU.range_fromSpec] at this

    haveI : IsIntegrallyClosed Γ(X, U) := by
      apply IsIntegrallyClosed.of_localization_maximal
      intro p _ hp
      let P : PrimeSpectrum Γ(X, U) := ⟨p, hp.isPrime⟩
      let y : X := hU.fromSpec.base P
      have hy : y ∈ (U : X.Opens) := hmemU P
      letI : Algebra Γ(X, U) (X.presheaf.stalk y) := TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨y, hy⟩
      haveI : IsLocalization.AtPrime (X.presheaf.stalk y) p := hU.isLocalization_stalk' P hy
      haveI := (hX y).1
      haveI := (hX y).2
      exact IsIntegrallyClosed.of_equiv
        (IsLocalization.algEquiv p.primeCompl (X.presheaf.stalk y) (Localization.AtPrime p)).toRingEquiv

    obtain ⟨hg, -⟩ := (hM.coeffIdeal_le_and_ideal_zeroSchemeIdeal_eq_monoidalV2 s).2 U τ
    obtain ⟨hg', -⟩ := (hM'.coeffIdeal_le_and_ideal_zeroSchemeIdeal_eq_monoidalV2 s').2 U τ'
    set g := Scheme.Modules.coeff s U.1 τ.hom with hgdef
    set g' := Scheme.Modules.coeff s' U.1 τ'.hom with hg'def
    rw [hg, hg']

    have hξ : genericPoint X ∈ (U : X.Opens) :=
      ((genericPoint_spec X).mem_open_set_iff U.1.isOpen).mpr ⟨x₀, Set.mem_univ _, hx₀⟩

    have hg0 : g ≠ 0 := by
      intro h0
      apply hM.genericPoint_notMem_support_zeroSchemeIdeal_monoidalV2 s hs
      rw [Scheme.IdealSheafData.mem_support_iff_of_mem (U := U) hξ, hg, h0, Scheme.mem_zeroLocus_iff]
      intro f hf
      rw [SetLike.mem_coe, Ideal.mem_span_singleton] at hf
      obtain ⟨c, rfl⟩ := hf
      simp

    have cross : ∀ (p : Ideal Γ(X, U)) [p.IsPrime], p.height ≤ 1 →
        (∃ r t : Γ(X, U), t ∉ p ∧ g * t = r * g') ∧ (∃ r t : Γ(X, U), t ∉ p ∧ g' * t = r * g) := by
      intro p _ hp
      let P : PrimeSpectrum Γ(X, U) := ⟨p, ‹_›⟩
      let y : X := hU.fromSpec.base P
      have hy : y ∈ (U : X.Opens) := hmemU P
      letI : Algebra Γ(X, U) (X.presheaf.stalk y) := TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨y, hy⟩
      haveI : IsLocalization.AtPrime (X.presheaf.stalk y) p := hU.isLocalization_stalk' P hy
      have hdim : ringKrullDim (X.presheaf.stalk y) ≤ 1 := by
        rw [IsLocalization.AtPrime.ringKrullDim_eq_height p (X.presheaf.stalk y)]
        exact_mod_cast hp
      have hh := h y hdim U hy
      rw [hg, hg', Ideal.map_span, Ideal.map_span, Set.image_singleton, Set.image_singleton] at hh
      exact ⟨exists_mul_eq_mul_of_span_map_eq p (X.presheaf.stalk y) g g' hh,
        exists_mul_eq_mul_of_span_map_eq p (X.presheaf.stalk y) g' g hh.symm⟩

    have hg'0 : g' ≠ 0 := by
      intro h0
      obtain ⟨⟨r, t, ht, hrt⟩, -⟩ := cross (⊥ : Ideal Γ(X, U)) (by rw [Ideal.height_bot]; exact zero_le_one)
      rw [h0, mul_zero] at hrt
      rcases mul_eq_zero.mp hrt with h1 | h1
      · exact hg0 h1
      · exact ht (by rw [h1]; exact Submodule.zero_mem _)
    apply le_antisymm
    · exact span_singleton_le_of_forall_height_eq_one hg'0 (fun p _ hp => (cross p hp.le).1)
    · exact span_singleton_le_of_forall_height_eq_one hg0 (fun p _ hp => (cross p hp.le).2)

  let ι : Type u := {U : X.affineOpens // ∃ x₀ : X, x₀ ∈ (U : X.Opens) ∧
    Nonempty (M.restrict U.1.ι ≅ 𝟙_ (U.1 : Scheme.{u}).Modules) ∧ Nonempty (M'.restrict U.1.ι ≅ 𝟙_ (U.1 : Scheme.{u}).Modules)}
  have key : ∀ x : X, ∃ i : ι, x ∈ (i.1 : X.Opens) := by
    intro x
    obtain ⟨U₀, hxU₀, ⟨e⟩⟩ := hM.exists_trivialization x
    obtain ⟨U₀', hxU₀', ⟨e'⟩⟩ := hM'.exists_trivialization x
    obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVle⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open (show x ∈ U₀ ⊓ U₀' from ⟨hxU₀, hxU₀'⟩) (U₀ ⊓ U₀').isOpen
    exact ⟨⟨⟨V, hV⟩, x, hxV, ⟨Scheme.Modules.restrictIsoOfLE (fun y hy => (hVle hy).1) e⟩,
      ⟨Scheme.Modules.restrictIsoOfLE (fun y hy => (hVle hy).2) e'⟩⟩, hxV⟩
  refine Scheme.IdealSheafData.ext_of_iSup_eq_top (fun i : ι => i.1) ?_ ?_
  · rw [eq_top_iff]
    rintro x -
    obtain ⟨i, hi⟩ := key x
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨i, hi⟩
  · intro i
    obtain ⟨x₀, hx₀, ⟨τ⟩, ⟨τ'⟩⟩ := i.2
    exact affine i.1 x₀ hx₀ τ τ'
end S_AlgebraicGeometry_Scheme_Modules_IsInvertible_zeroSchemeIdeal_eq_of_forall_ringKrullDim_le_one_map_germ_ideal_eq
end FermatProofs
end
section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry

theorem AlgebraicGeometry.Scheme.Modules.IsInvertible.zeroSchemeIdeal_eq_of_forall_ringKrullDim_le_one_map_germ_ideal_eq
    {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
    (hX : ∀ x : X, IsDomain (X.presheaf.stalk x) ∧ IsIntegrallyClosed (X.presheaf.stalk x))
    {M M' : X.Modules} (hM : Scheme.Modules.IsInvertible M) (hM' : Scheme.Modules.IsInvertible M')
    (s : 𝟙_ X.Modules ⟶ M) (s' : 𝟙_ X.Modules ⟶ M') (hs : s ≠ 0)
    (h : ∀ x : X, ringKrullDim (X.presheaf.stalk x) ≤ 1 → ∀ (U : X.affineOpens) (hxU : x ∈ (U : X.Opens)),
      Ideal.map (X.presheaf.germ U x hxU).hom ((Scheme.Modules.zeroSchemeIdeal s).ideal U) =
        Ideal.map (X.presheaf.germ U x hxU).hom ((Scheme.Modules.zeroSchemeIdeal s').ideal U)) :
    Scheme.Modules.zeroSchemeIdeal s = Scheme.Modules.zeroSchemeIdeal s' := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_zeroSchemeIdeal_eq_of_forall_ringKrullDim_le_one_map_germ_ideal_eq.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_maximal_isIrreducible_closure_singleton_of_mem_support_of_ringKrullDim_le_one

set_option autoImplicit false

universe u

p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry TopologicalSpace"

namespace SupportIrreducibleComponent

theorem eq_genericPoint_of_specializes_of_ne {X : Scheme.{u}} [IsIntegral X] {η x : X}
    (hηx : η ⤳ x) (hne : η ≠ x) (hdim : ringKrullDim (X.presheaf.stalk x) ≤ 1) :
    η = genericPoint X := by

  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  have hηU : η ∈ (U : Set X) := hηx.mem_open U.isOpen hxU

  let px := hU.primeIdealOf ⟨x, hxU⟩
  let pη := hU.primeIdealOf ⟨η, hηU⟩
  have hfx : hU.fromSpec px = x := hU.fromSpec_primeIdealOf ⟨x, hxU⟩
  have hfη : hU.fromSpec pη = η := hU.fromSpec_primeIdealOf ⟨η, hηU⟩

  have hsp : pη ⤳ px := by
    have key := (hU.fromSpec).isOpenEmbedding.isInducing.specializes_iff (x := pη) (y := px)
    rw [hfx, hfη] at key
    exact key.mp hηx
  have hle : pη.asIdeal ≤ px.asIdeal := (PrimeSpectrum.le_iff_specializes pη px).mpr hsp
  have hne' : pη ≠ px := by
    intro h; apply hne; rw [← hfx, ← hfη, h]
  have hlt : pη.asIdeal < px.asIdeal := lt_of_le_of_ne hle (fun h => hne' (PrimeSpectrum.ext h))

  letI := X.presheaf.algebra_section_stalk (⟨x, hxU⟩ : U)
  haveI : IsLocalization.AtPrime (X.presheaf.stalk x) px.asIdeal := hU.isLocalization_stalk ⟨x, hxU⟩
  haveI : Nonempty U := ⟨⟨x, hxU⟩⟩
  have hhx : ringKrullDim (X.presheaf.stalk x) = px.asIdeal.height :=
    IsLocalization.AtPrime.ringKrullDim_eq_height px.asIdeal (X.presheaf.stalk x)
  have hpx1 : px.asIdeal.height ≤ 1 := by
    have := hdim; rw [hhx] at this; exact_mod_cast this
  haveI : px.asIdeal.FiniteHeight :=
    Ideal.finiteHeight_iff_lt.mpr (Or.inr (lt_of_le_of_lt hpx1 (by simp)))
  have hpη : pη.asIdeal.height < 1 := lt_of_lt_of_le (Ideal.height_strict_mono_of_isPrime_of_isPrime hlt) hpx1
  have hpη0 : pη.asIdeal.height = 0 := ENat.lt_one_iff_eq_zero.mp hpη
  have hmin : pη.asIdeal ∈ minimalPrimes Γ(X, U) := Ideal.height_eq_zero_iff.mp hpη0
  rw [IsDomain.minimalPrimes_eq_singleton_bot, Set.mem_singleton_iff] at hmin
  have hpηbot : pη = ⊥ := PrimeSpectrum.ext hmin

  rw [← hfη, hpηbot, ← genericPoint_eq_bot_of_affine]
  exact genericPoint_eq_of_isOpenImmersion hU.fromSpec

end SupportIrreducibleComponent

open SupportIrreducibleComponent in
theorem solution
    {X : Scheme.{u}} [IsIntegral X] {M : X.Modules} (hM : Scheme.Modules.IsInvertible M)
    (s : 𝟙_ X.Modules ⟶ M) (hs : s ≠ 0) (x : X)
    (hx : x ∈ (Scheme.Modules.zeroSchemeIdeal s).support) (hdim : ringKrullDim (X.presheaf.stalk x) ≤ 1) :
    Maximal (fun C' : Set X => IsIrreducible C' ∧ C' ⊆ (Scheme.Modules.zeroSchemeIdeal s).support) (closure {x}) := by
  set D := (Scheme.Modules.zeroSchemeIdeal s).support with hD
  have hξ : genericPoint X ∉ D := hD ▸ hM.genericPoint_notMem_support_zeroSchemeIdeal_monoidalV2 s hs
  refine ⟨⟨isIrreducible_singleton.closure, closure_minimal (Set.singleton_subset_iff.2 hx) D.isClosed⟩, ?_⟩
  intro C hC hxC

  have hη := hC.1.isGenericPoint_genericPoint_closure
  set η := hC.1.genericPoint with hηdef
  have hCD : closure C ⊆ (D : Set X) := closure_minimal hC.2 D.isClosed
  have hηD : η ∈ (D : Set X) := hCD hη.mem
  have hxC' : x ∈ closure C := subset_closure (hxC (subset_closure (Set.mem_singleton x)))
  have hηx : η ⤳ x := hη.specializes hxC'

  have hηeq : η = x := by
    by_contra hne
    have := eq_genericPoint_of_specializes_of_ne hηx hne hdim
    exact hξ (this ▸ hηD)

  intro c hc
  have : c ∈ closure C := subset_closure hc
  rw [← hη.def, hηeq] at this
  exact this
end S_AlgebraicGeometry_Scheme_Modules_IsInvertible_maximal_isIrreducible_closure_singleton_of_mem_support_of_ringKrullDim_le_one
end FermatProofs
end
section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry

theorem AlgebraicGeometry.Scheme.Modules.IsInvertible.maximal_isIrreducible_closure_singleton_of_mem_support_of_ringKrullDim_le_one
    {X : Scheme.{u}} [IsIntegral X] {M : X.Modules} (hM : Scheme.Modules.IsInvertible M)
    (s : 𝟙_ X.Modules ⟶ M) (hs : s ≠ 0) (x : X)
    (hx : x ∈ (Scheme.Modules.zeroSchemeIdeal s).support) (hdim : ringKrullDim (X.presheaf.stalk x) ≤ 1) :
    Maximal (fun C' : Set X => IsIrreducible C' ∧ C' ⊆ (Scheme.Modules.zeroSchemeIdeal s).support) (closure {x}) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_maximal_isIrreducible_closure_singleton_of_mem_support_of_ringKrullDim_le_one.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_comap_zeroSchemeIdeal_eq_of_forall_maximal_isIrreducible_image_eq

set_option autoImplicit false

universe u

p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry"

namespace B2Sol

theorem exists_maximal_isIrreducible_subset {α : Type*} [TopologicalSpace α] {D T : Set α}
    (hT : IsIrreducible T) (hTD : T ⊆ D) :
    ∃ C : Set α, T ⊆ C ∧ Maximal (fun C' : Set α => IsIrreducible C' ∧ C' ⊆ D) C := by
  obtain ⟨m, hTm, hm⟩ :=
    zorn_subset_nonempty { t : Set α | IsPreirreducible t ∧ t ⊆ D }
      (fun c hc hcc _ =>
        ⟨⋃₀ c,
          ⟨fun u v hu hv ⟨y, hy, hyu⟩ ⟨x, hx, hxv⟩ =>
            let ⟨p, hpc, hyp⟩ := Set.mem_sUnion.1 hy
            let ⟨q, hqc, hxq⟩ := Set.mem_sUnion.1 hx
            Or.casesOn (hcc.total hpc hqc)
              (fun hpq : p ⊆ q =>
                let ⟨z, hzp, hzuv⟩ := (hc hqc).1 u v hu hv ⟨y, hpq hyp, hyu⟩ ⟨x, hxq, hxv⟩
                ⟨z, Set.mem_sUnion_of_mem hzp hqc, hzuv⟩)
              fun hqp : q ⊆ p =>
              let ⟨z, hzp, hzuv⟩ := (hc hpc).1 u v hu hv ⟨y, hyp, hyu⟩ ⟨x, hqp hxq, hxv⟩
              ⟨z, Set.mem_sUnion_of_mem hzp hpc, hzuv⟩,
            Set.sUnion_subset fun t ht => (hc ht).2⟩,
          fun _ hxc => Set.subset_sUnion_of_mem hxc⟩)
      T ⟨hT.isPreirreducible, hTD⟩
  refine ⟨m, hTm, ⟨⟨hT.nonempty.mono hTm, hm.prop.1⟩, hm.prop.2⟩, ?_⟩
  intro u hu hmu
  exact (hm.eq_of_subset ⟨hu.1.isPreirreducible, hu.2⟩ hmu).symm.le

theorem map_germ_ideal_eq_top_of_notMem_support {X : Scheme.{u}} (I : X.IdealSheafData) (x : X)
    (hx : x ∉ I.support) (U : X.affineOpens) (hxU : x ∈ (U : X.Opens)) :
    Ideal.map (X.presheaf.germ U x hxU).hom (I.ideal U) = ⊤ := by
  rw [Scheme.IdealSheafData.mem_support_iff_of_mem hxU, Scheme.mem_zeroLocus_iff] at hx
  push Not at hx
  obtain ⟨f, hfI, hxf⟩ := hx
  rw [Ideal.eq_top_iff_one]
  have hu : IsUnit ((X.presheaf.germ U x hxU).hom f) := by
    rwa [X.mem_basicOpen] at hxf
  obtain ⟨v, hv⟩ := hu.exists_left_inv
  have hmem : (X.presheaf.germ U x hxU).hom f ∈ Ideal.map (X.presheaf.germ U x hxU).hom (I.ideal U) :=
    Ideal.mem_map_of_mem _ hfI
  have := Ideal.mul_mem_left _ v hmem
  rwa [hv] at this

theorem eq_of_closure_singleton_eq {X : Scheme.{u}} {x y : X} (h : closure ({x} : Set X) = closure {y}) : x = y := by
  have h1 : x ⤳ y := specializes_iff_closure_subset.mpr h.ge
  have h2 : y ⤳ x := specializes_iff_closure_subset.mpr h.le
  exact (h1.antisymm h2).eq

end B2Sol

open B2Sol in
theorem solution
    {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
    (hX : ∀ x : X, IsDomain (X.presheaf.stalk x) ∧ IsIntegrallyClosed (X.presheaf.stalk x))
    {M : X.Modules} (hM : Scheme.Modules.IsInvertible M) (s : 𝟙_ X.Modules ⟶ M) (hs : s ≠ 0)
    (σ : X ≅ X)
    (hσ : ∀ C : Set X,
      Maximal (fun C' : Set X => IsIrreducible C' ∧ C' ⊆ (Scheme.Modules.zeroSchemeIdeal s).support) C →
        σ.hom.base '' C = C) :
    (Scheme.Modules.zeroSchemeIdeal s).comap σ.hom = Scheme.Modules.zeroSchemeIdeal s := by
  set I := Scheme.Modules.zeroSchemeIdeal s with hI

  have hσD : ∀ y : X, y ∈ (I.support : Set X) → σ.hom.base y ∈ (I.support : Set X) := by
    intro y hy
    obtain ⟨C, hyC, hC⟩ := exists_maximal_isIrreducible_subset (isIrreducible_singleton (x := y)).closure
      (closure_minimal (Set.singleton_subset_iff.mpr hy) I.support.isClosed)
    have h1 := hσ C (hI ▸ hC)
    have : σ.hom.base y ∈ σ.hom.base '' C := ⟨y, hyC (subset_closure (Set.mem_singleton y)), rfl⟩
    rw [h1] at this
    exact hC.1.2 this
  have hσD' : ∀ y : X, y ∈ (I.support : Set X) → σ.inv.base y ∈ (I.support : Set X) := by
    intro y hy
    obtain ⟨C, hyC, hC⟩ := exists_maximal_isIrreducible_subset (isIrreducible_singleton (x := y)).closure
      (closure_minimal (Set.singleton_subset_iff.mpr hy) I.support.isClosed)
    have h1 := hσ C (hI ▸ hC)
    have hyC' : y ∈ C := hyC (subset_closure (Set.mem_singleton y))
    rw [← h1] at hyC'
    obtain ⟨z, hzC, hzy⟩ := hyC'
    have : σ.inv.base y = z := by
      rw [← hzy, ← Scheme.Hom.comp_apply, Iso.hom_inv_id]
      rfl
    rw [this]
    exact hC.1.2 hzC

  have hM' : Scheme.Modules.IsInvertible ((Scheme.Modules.pullback σ.hom).obj M) := hM.pullback σ.hom
  have hZ' : Scheme.Modules.zeroSchemeIdeal (Scheme.Modules.pullbackSection σ.hom s) = I.comap σ.hom := by
    rw [hI]; exact (hM.comap_zeroSchemeIdeal_monoidalV2 σ.hom s).symm
  symm
  rw [← hZ']
  refine AlgebraicGeometry.Scheme.Modules.IsInvertible.zeroSchemeIdeal_eq_of_forall_ringKrullDim_le_one_map_germ_ideal_eq
    hX hM hM' s (Scheme.Modules.pullbackSection σ.hom s) hs ?_
  intro x hdim U hxU
  rw [hZ']
  by_cases hxD : x ∈ I.support
  ·
    have hmax := AlgebraicGeometry.Scheme.Modules.IsInvertible.maximal_isIrreducible_closure_singleton_of_mem_support_of_ringKrullDim_le_one
      hM s hs x (hI ▸ hxD) hdim
    have hfix : σ.hom.base x = x := by
      have h1 := hσ (closure {x}) (hI ▸ hmax)
      have h2 : σ.hom.base '' closure {x} = closure {σ.hom.base x} := by
        have e : ((Scheme.homeoOfIso σ) : X → X) = σ.hom.base := funext fun _ => rfl
        have := (Scheme.homeoOfIso σ).image_closure {x}
        rw [e, Set.image_singleton] at this
        exact this
      rw [h2] at h1
      exact eq_of_closure_singleton_eq h1
    haveI : IsNoetherianRing (X.presheaf.stalk x) := inferInstance
    haveI : IsDomain (X.presheaf.stalk x) := (hX x).1
    haveI : IsIntegrallyClosed (X.presheaf.stalk x) := (hX x).2
    exact (AlgebraicGeometry.Scheme.IdealSheafData.map_germ_ideal_comap_eq_of_base_eq_of_ringKrullDim_le_one
      I σ x hfix hdim U hxU).symm
  · have hxD' : x ∉ (I.comap σ.hom).support := by
      intro hx'
      rw [Scheme.IdealSheafData.support_comap] at hx'
      have hx'' : σ.hom.base x ∈ (I.support : Set X) := hx'
      have := hσD' _ hx''
      rw [← Scheme.Hom.comp_apply, Iso.hom_inv_id] at this
      exact hxD this
    rw [map_germ_ideal_eq_top_of_notMem_support I x hxD U hxU,
      map_germ_ideal_eq_top_of_notMem_support (I.comap σ.hom) x hxD' U hxU]
end S_AlgebraicGeometry_Scheme_Modules_IsInvertible_comap_zeroSchemeIdeal_eq_of_forall_maximal_isIrreducible_image_eq
end FermatProofs
end
section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry

theorem AlgebraicGeometry.Scheme.Modules.IsInvertible.comap_zeroSchemeIdeal_eq_of_forall_maximal_isIrreducible_image_eq
    {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
    (hX : ∀ x : X, IsDomain (X.presheaf.stalk x) ∧ IsIntegrallyClosed (X.presheaf.stalk x))
    {M : X.Modules} (hM : Scheme.Modules.IsInvertible M) (s : 𝟙_ X.Modules ⟶ M) (hs : s ≠ 0)
    (σ : X ≅ X)
    (hσ : ∀ C : Set X,
      Maximal (fun C' : Set X => IsIrreducible C' ∧ C' ⊆ (Scheme.Modules.zeroSchemeIdeal s).support) C →
        σ.hom.base '' C = C) :
    (Scheme.Modules.zeroSchemeIdeal s).comap σ.hom = Scheme.Modules.zeroSchemeIdeal s := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_comap_zeroSchemeIdeal_eq_of_forall_maximal_isIrreducible_image_eq.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_nonempty_pullback_iso_of_forall_maximal_isIrreducible_image_eq
attribute [-instance] SheafOfModules.isIso_ihomModelToIhom
attribute [-simp] AlgebraicGeometry.Scheme.Modules.tensorPow_zero AlgebraicGeometry.Scheme.Modules.tensorPow_succ AlgebraicGeometry.Scheme.Modules.tensorSections_zero_right AlgebraicGeometry.Scheme.Modules.map_unitSection AlgebraicGeometry.Scheme.Modules.tensorSectionsBilin_apply AlgebraicGeometry.Scheme.Modules.tensorPowSection_zero AlgebraicGeometry.Scheme.Modules.tensorSections_zero_left PresheafOfModules.InternalHom.IsSheafAux.appAt_toPresheafHom SheafOfModules.ihomSectionsEquivFamily_unit AlgebraicGeometry.Scheme.Modules.restrictHomEquivFamily_apply SheafOfModules.ihomEval_unit_app AlgebraicGeometry.Scheme.Modules.ihomEval_zero_right AlgebraicGeometry.Scheme.Modules.ihomEval_zero_left AlgebraicGeometry.Scheme.Modules.homOfFamily_app_apply SheafOfModules.unit_ihomSectionsEquivFamily AlgebraicGeometry.Scheme.Modules.familyOfHom_app AlgebraicGeometry.Scheme.Modules.restrictUnitIso_hom_app_apply AlgebraicGeometry.Scheme.Modules.restrictUnitIso_inv_app_apply AlgebraicGeometry.Scheme.Modules.restrictHomOfFamily_app_apply AlgebraicGeometry.Scheme.Modules.restrictHomEquivFamily_symm_apply

set_option autoImplicit false

universe u

p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry"

theorem solution
    {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
    (hX : ∀ x : X, IsDomain (X.presheaf.stalk x) ∧ IsIntegrallyClosed (X.presheaf.stalk x))
    {M : X.Modules} (hM : Scheme.Modules.IsInvertible M) (s : 𝟙_ X.Modules ⟶ M) (hs : s ≠ 0)
    (σ : X ≅ X)
    (hσ : ∀ C : Set X,
      Maximal (fun C' : Set X => IsIrreducible C' ∧ C' ⊆ (Scheme.Modules.zeroSchemeIdeal s).support) C →
        σ.hom.base '' C = C) :
    Nonempty ((Scheme.Modules.pullback σ.hom).obj M ≅ M) := by
  have hM' : Scheme.Modules.IsInvertible ((Scheme.Modules.pullback σ.hom).obj M) := hM.pullback σ.hom
  have hZ : Scheme.Modules.zeroSchemeIdeal (Scheme.Modules.pullbackSection σ.hom s) = Scheme.Modules.zeroSchemeIdeal s := by
    rw [← hM.comap_zeroSchemeIdeal_monoidalV2 σ.hom s]
    exact AlgebraicGeometry.Scheme.Modules.IsInvertible.comap_zeroSchemeIdeal_eq_of_forall_maximal_isIrreducible_image_eq hX hM s hs σ hσ
  obtain ⟨e⟩ := AlgebraicGeometry.Scheme.Modules.IsInvertible.nonempty_iso_of_zeroSchemeIdeal_eq hM hM' s
    (Scheme.Modules.pullbackSection σ.hom s) hs hZ.symm
  exact ⟨e.symm⟩
end S_AlgebraicGeometry_Scheme_Modules_IsInvertible_nonempty_pullback_iso_of_forall_maximal_isIrreducible_image_eq
end FermatProofs
end
section
attribute [-instance] SheafOfModules.isIso_ihomModelToIhom
attribute [-simp] AlgebraicGeometry.Scheme.Modules.tensorPow_zero AlgebraicGeometry.Scheme.Modules.tensorPow_succ AlgebraicGeometry.Scheme.Modules.tensorSections_zero_right AlgebraicGeometry.Scheme.Modules.map_unitSection AlgebraicGeometry.Scheme.Modules.tensorSectionsBilin_apply AlgebraicGeometry.Scheme.Modules.tensorPowSection_zero AlgebraicGeometry.Scheme.Modules.tensorSections_zero_left PresheafOfModules.InternalHom.IsSheafAux.appAt_toPresheafHom SheafOfModules.ihomSectionsEquivFamily_unit AlgebraicGeometry.Scheme.Modules.restrictHomEquivFamily_apply SheafOfModules.ihomEval_unit_app AlgebraicGeometry.Scheme.Modules.ihomEval_zero_right AlgebraicGeometry.Scheme.Modules.ihomEval_zero_left AlgebraicGeometry.Scheme.Modules.homOfFamily_app_apply SheafOfModules.unit_ihomSectionsEquivFamily AlgebraicGeometry.Scheme.Modules.familyOfHom_app AlgebraicGeometry.Scheme.Modules.restrictUnitIso_hom_app_apply AlgebraicGeometry.Scheme.Modules.restrictUnitIso_inv_app_apply AlgebraicGeometry.Scheme.Modules.restrictHomOfFamily_app_apply AlgebraicGeometry.Scheme.Modules.restrictHomEquivFamily_symm_apply

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry

theorem AlgebraicGeometry.Scheme.Modules.IsInvertible.nonempty_pullback_iso_of_forall_maximal_isIrreducible_image_eq
    {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
    (hX : ∀ x : X, IsDomain (X.presheaf.stalk x) ∧ IsIntegrallyClosed (X.presheaf.stalk x))
    {M : X.Modules} (hM : Scheme.Modules.IsInvertible M) (s : 𝟙_ X.Modules ⟶ M) (hs : s ≠ 0)
    (σ : X ≅ X)
    (hσ : ∀ C : Set X,
      Maximal (fun C' : Set X => IsIrreducible C' ∧ C' ⊆ (Scheme.Modules.zeroSchemeIdeal s).support) C →
        σ.hom.base '' C = C) :
    Nonempty ((Scheme.Modules.pullback σ.hom).obj M ≅ M) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_nonempty_pullback_iso_of_forall_maximal_isIrreducible_image_eq.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_Polarisation_finite_setOf_forall_pullbackSection_eq_zero_iff_of_finite_kernelPts
attribute [-instance] SheafOfModules.isIso_ihomModelToIhom
attribute [-simp] RegularLocalRingQuotientAscent.dualNumberFst_apply AlgebraicGeometry.Scheme.Modules.tensorPow_zero AlgebraicGeometry.Scheme.Modules.tensorPow_succ AlgebraicGeometry.Scheme.Modules.tensorSections_zero_right AlgebraicGeometry.Scheme.Modules.map_unitSection AlgebraicGeometry.Scheme.Modules.tensorSectionsBilin_apply AlgebraicGeometry.Scheme.Modules.tensorPowSection_zero AlgebraicGeometry.Scheme.Modules.tensorSections_zero_left PresheafOfModules.InternalHom.IsSheafAux.appAt_toPresheafHom SheafOfModules.ihomSectionsEquivFamily_unit AlgebraicGeometry.Scheme.Modules.restrictHomEquivFamily_apply SheafOfModules.ihomEval_unit_app AlgebraicGeometry.Scheme.Modules.ihomEval_zero_right AlgebraicGeometry.Scheme.Modules.ihomEval_zero_left AlgebraicGeometry.Scheme.Modules.homOfFamily_app_apply SheafOfModules.unit_ihomSectionsEquivFamily AlgebraicGeometry.Scheme.Modules.familyOfHom_app AlgebraicGeometry.Scheme.Modules.restrictUnitIso_hom_app_apply AlgebraicGeometry.Scheme.Modules.restrictUnitIso_inv_app_apply AlgebraicGeometry.Scheme.Modules.restrictHomOfFamily_app_apply AlgebraicGeometry.Scheme.Modules.restrictHomEquivFamily_symm_apply

set_option autoImplicit false

p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation TopologicalSpace"

open scoped CategoryTheory.MonObj

universe u

namespace FiniteDivisorStabilizer

section grp
variable {C : Type*} [Category C] [CartesianMonoidalCategory C] (G : C) [GrpObj G]

def rt (x : 𝟙_ C ⟶ G) : G ⟶ G := 𝟙 G * (CartesianMonoidalCategory.toUnit G ≫ x)

theorem rt_mul (x y : 𝟙_ C ⟶ G) : rt G (x * y) = rt G x ≫ rt G y := by
  have h1 : CartesianMonoidalCategory.toUnit G ≫ (x * y) =
      (CartesianMonoidalCategory.toUnit G ≫ x) * (CartesianMonoidalCategory.toUnit G ≫ y) :=
    MonObj.comp_mul _ _ _
  have h2 : rt G x ≫ rt G y = (rt G x ≫ 𝟙 G) * (rt G x ≫ (CartesianMonoidalCategory.toUnit G ≫ y)) :=
    MonObj.comp_mul _ _ _
  have h3 : rt G x ≫ (CartesianMonoidalCategory.toUnit G ≫ y) = CartesianMonoidalCategory.toUnit G ≫ y := by
    rw [← Category.assoc, CartesianMonoidalCategory.comp_toUnit]
  rw [h2, h3, Category.comp_id]
  unfold rt
  rw [h1, mul_assoc]

theorem rt_one : rt G (1 : 𝟙_ C ⟶ G) = 𝟙 G := by
  unfold rt
  rw [MonObj.comp_one, mul_one]

theorem comp_rightTranslation {T : C} (z : T ⟶ G) (x : 𝟙_ C ⟶ G) :
    z ≫ rt G x = z * (CartesianMonoidalCategory.toUnit T ≫ x) := by
  unfold rt
  rw [MonObj.comp_mul, Category.comp_id, ← Category.assoc, CartesianMonoidalCategory.comp_toUnit]

def rtIso (x : 𝟙_ C ⟶ G) : G ≅ G where
  hom := rt G x
  inv := rt G x⁻¹
  hom_inv_id := by rw [← rt_mul, mul_inv_cancel, rt_one]
  inv_hom_id := by rw [← rt_mul, inv_mul_cancel, rt_one]

end grp

theorem finite_maximal_irreducible_subset {α : Type*} [TopologicalSpace α] [NoetherianSpace α]
    {D : Set α} (hD : IsClosed D) :
    {C : Set α | Maximal (fun C' : Set α => IsIrreducible C' ∧ C' ⊆ D) C}.Finite := by
  obtain ⟨S, hSf, hSc, hSi, hSU⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible hD
  refine hSf.subset fun C hC => ?_
  lift S to Finset (Set α) using hSf
  rcases isIrreducible_iff_sUnion_isClosed.1 hC.1.1 S hSc (hSU ▸ hC.1.2) with ⟨t, htS, ht⟩
  have htD : t ⊆ D := hSU.symm ▸ Set.subset_sUnion_of_mem htS
  rwa [ht.antisymm (hC.2 ⟨hSi _ htS, htD⟩ ht)]

theorem maximal_image {α : Type*} [TopologicalSpace α] (e : α ≃ₜ α) {D : Set α}
    (hD : e ⁻¹' D = D) {C : Set α} (hC : Maximal (fun C' : Set α => IsIrreducible C' ∧ C' ⊆ D) C) :
    Maximal (fun C' : Set α => IsIrreducible C' ∧ C' ⊆ D) (e '' C) := by
  have hD' : e '' D = D := by
    calc e '' D = e '' (e ⁻¹' D) := by rw [hD]
      _ = D := Set.image_preimage_eq D e.surjective
  have hDs : e.symm '' D = D := by
    rw [e.image_symm]; exact hD
  refine ⟨⟨hC.1.1.image e e.continuous.continuousOn, (Set.image_mono hC.1.2).trans hD'.le⟩, ?_⟩
  intro C' hC' hle
  have h1 : IsIrreducible (e.symm '' C') := hC'.1.image e.symm e.symm.continuous.continuousOn
  have h2 : e.symm '' C' ⊆ D := (Set.image_mono hC'.2).trans hDs.le
  have h3 : C ⊆ e.symm '' C' := by
    intro c hc
    refine ⟨e c, hle ⟨c, hc, rfl⟩, e.symm_apply_apply c⟩
  have h4 : e.symm '' C' ⊆ C := hC.2 ⟨h1, h2⟩ h3
  intro c' hc'
  exact ⟨e.symm c', h4 ⟨c', hc', rfl⟩, e.apply_symm_apply c'⟩

section transl
variable {k : Type} [Field k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))

theorem left_rightTranslation_mul [GrpObj (Over.mk f)] (x y : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Over.mk f) :
    (rt (Over.mk f) (x * y)).left = (rt (Over.mk f) x).left ≫ (rt (Over.mk f) y).left := by
  have h := congrArg (fun φ : Over.mk f ⟶ Over.mk f => φ.left) (rt_mul (Over.mk f) x y)
  exact h

theorem left_rightTranslation_one [GrpObj (Over.mk f)] :
    (rt (Over.mk f) (1 : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Over.mk f)).left = 𝟙 A := by
  have h := congrArg (fun φ : Over.mk f ⟶ Over.mk f => φ.left) (rt_one (Over.mk f))
  exact h

theorem mul_left [GrpObj (Over.mk f)] (z x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Over.mk f) :
    (z * x).left = z.left ≫ (rt (Over.mk f) x).left := by
  have h0' : CartesianMonoidalCategory.toUnit (Over.mk (𝟙 (Spec (CommRingCat.of k)))) =
      𝟙 (𝟙_ (Over (Spec (CommRingCat.of k)))) :=
    CartesianMonoidalCategory.toUnit_unique _ _
  have h0 : CartesianMonoidalCategory.toUnit (Over.mk (𝟙 (Spec (CommRingCat.of k)))) ≫ x = x := by
    rw [h0']
    exact Category.id_comp x
  have h : z ≫ rt (Over.mk f) x = z * x := by
    rw [comp_rightTranslation, h0]
  have h2 := congrArg (fun φ : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Over.mk f => φ.left) h
  simp only [Over.comp_left] at h2
  exact h2.symm

noncomputable def TIso [GrpObj (Over.mk f)] (x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Over.mk f) : A ≅ A :=
  (Over.forget _).mapIso (rtIso (Over.mk f) x)

theorem TIso_hom [GrpObj (Over.mk f)] (x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Over.mk f) :
    (TIso f x).hom = (rt (Over.mk f) x).left := rfl

theorem TIso_inv [GrpObj (Over.mk f)] (x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Over.mk f) :
    (TIso f x).inv = (rt (Over.mk f) x⁻¹).left := rfl

theorem left_rightTranslation_eq_translate (L : RelativeGroupLaw k f) (x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Over.mk f) :
    letI : GrpObj (Over.mk f) := L.grpObjOverMk
    (rt (Over.mk f) x).left = L.translate (overHomToSchemeHomOver x) := by
  letI : GrpObj (Over.mk f) := L.grpObjOverMk
  have h := congrArg Subtype.val (L.overHomEquivSchemeHomOver_mul (Over.mk f) (𝟙 (Over.mk f))
    (CartesianMonoidalCategory.toUnit (Over.mk f) ≫ x))
  have hw : (CartesianMonoidalCategory.toUnit (Over.mk f)).left = f := by
    simpa using Over.w (CartesianMonoidalCategory.toUnit (Over.mk f))
  have hx : x.left ≫ f = 𝟙 _ := by
    simpa using Over.w x
  have e1 : overHomEquivSchemeHomOver (Over.mk f) f (𝟙 (Over.mk f)) =
      (⟨𝟙 A, by simp⟩ : SchemeHomOver f f) := Subtype.ext rfl
  have e2 : overHomEquivSchemeHomOver (Over.mk f) f (CartesianMonoidalCategory.toUnit (Over.mk f) ≫ x) =
      (⟨f ≫ x.left, by erw [Category.assoc, Over.w x]; simp⟩ : SchemeHomOver f f) := by
    apply Subtype.ext
    simp only [overHomEquivSchemeHomOver_apply_coe, Over.comp_left, hw]
    try rfl
  rw [e1, e2] at h
  exact h
end transl

end FiniteDivisorStabilizer

open FiniteDivisorStabilizer in
theorem solution
    (k : Type) [Field k] [IsAlgClosed k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f) (hA : AbelianSchemePropertyBundle k f)
    (𝓜 : A.Modules) (h𝓜 : Scheme.Modules.IsInvertible 𝓜) (hK : (kernelPts f L 𝓜).Finite)
    (θ : 𝟙_ A.Modules ⟶ 𝓜) (hθ : θ ≠ 0) :
    letI : GrpObj (Over.mk f) := L.grpObjOverMk
    Set.Finite {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Over.mk f |
        ∀ z : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Over.mk f,
          Scheme.Modules.pullbackSection z.left θ = 0 ↔ Scheme.Modules.pullbackSection (z * x).left θ = 0} := by
  letI inst : GrpObj (Over.mk f) := L.grpObjOverMk

  haveI : IsIntegral A := hA.isIntegral_of_field
  haveI hsm : Smooth f := hA.smooth
  haveI : IsProper f := hA.proper
  haveI : LocallyOfFiniteType f := inferInstance
  haveI : IsLocallyNoetherian A := LocallyOfFiniteType.isLocallyNoetherian f
  haveI : CompactSpace A := QuasiCompact.compactSpace_of_compactSpace f
  haveI : IsNoetherian A := {}
  have hX : ∀ x : A, IsDomain (A.presheaf.stalk x) ∧ IsIntegrallyClosed (A.presheaf.stalk x) := by
    have e : Γ(Spec (CommRingCat.of k), ⊤) ≃+* k := (Scheme.ΓSpecIso (CommRingCat.of k)).commRingCatIsoToRingEquiv
    have hF : IsField Γ(Spec (CommRingCat.of k), ⊤) := e.toMulEquiv.isField (Field.toIsField k)
    letI : Field Γ(Spec (CommRingCat.of k), ⊤) := hF.toField
    exact AlgebraicGeometry.Smooth.isDomain_and_isIntegrallyClosed_stalk f

  set S : Set (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Over.mk f) :=
    {x | ∀ z : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Over.mk f,
      Scheme.Modules.pullbackSection z.left θ = 0 ↔ Scheme.Modules.pullbackSection (z * x).left θ = 0} with hSdef
  set D : Set A := ((Scheme.Modules.zeroSchemeIdeal θ).support : Set A) with hDdef
  have hDc : IsClosed D := by rw [hDdef]; exact (Scheme.Modules.zeroSchemeIdeal θ).support.isClosed

  have hpre : ∀ x ∈ S, (rt (Over.mk f) x).left.base ⁻¹' D = D := by
    intro x hx
    rw [hDdef]
    refine AlgebraicGeometry.Scheme.Modules.IsInvertible.preimage_support_zeroSchemeIdeal_eq_of_forall_pullbackSection_eq_zero_iff_comp
      f h𝓜 θ (rt (Over.mk f) x).left ?_
    intro z hz
    let z' : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Over.mk f := Over.homMk z (by simpa using hz)
    have h2 := hx z'
    rw [mul_left f z' x] at h2
    exact h2

  set Comp : Set (Set A) := {C | Maximal (fun C' : Set A => IsIrreducible C' ∧ C' ⊆ D) C} with hCompdef
  have hCompfin : Comp.Finite := by rw [hCompdef]; exact finite_maximal_irreducible_subset hDc
  have hperm : ∀ x ∈ S, ∀ C ∈ Comp, (rt (Over.mk f) x).left.base '' C ∈ Comp := by
    intro x hx C hC
    rw [hCompdef] at hC ⊢
    have heq : ((Scheme.homeoOfIso (TIso f x)) : A → A) = (rt (Over.mk f) x).left.base := by
      funext a; rfl
    have hm := maximal_image (Scheme.homeoOfIso (TIso f x)) (D := D) (by rw [heq]; exact hpre x hx) hC
    rwa [heq] at hm

  by_contra hinf
  haveI : Infinite S := Set.infinite_coe_iff.mpr hinf
  haveI : Finite Comp := hCompfin.to_subtype
  let Φ : S → (Comp → Comp) := fun x C => ⟨(rt (Over.mk f) x.1).left.base '' C.1, hperm x.1 x.2 C.1 C.2⟩
  obtain ⟨π, hπ⟩ := Finite.exists_infinite_fiber Φ
  obtain ⟨x₀, hx₀⟩ := (Set.infinite_coe_iff.mp hπ).nonempty
  haveI : Finite (kernelPts f L 𝓜) := hK.to_subtype

  have key : ∀ x : S, Φ x = π → overHomToSchemeHomOver (x.1 * x₀.1⁻¹) ∈ kernelPts f L 𝓜 := by
    intro x hxπ
    have hcomp : ∀ (g h : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Over.mk f) (C : Set A),
        (rt (Over.mk f) (g * h)).left.base '' C = (rt (Over.mk f) h).left.base '' ((rt (Over.mk f) g).left.base '' C) := by
      intro g h C
      rw [left_rightTranslation_mul, Set.image_image]
      congr 1
    have hfix : ∀ C : Set A,
        Maximal (fun C' : Set A => IsIrreducible C' ∧ C' ⊆ (Scheme.Modules.zeroSchemeIdeal θ).support) C →
          (TIso f (x.1 * x₀.1⁻¹)).hom.base '' C = C := by
      intro C hC
      have hC' : C ∈ Comp := by rw [hCompdef, hDdef]; exact hC
      have h1 : (rt (Over.mk f) x.1).left.base '' C = (rt (Over.mk f) x₀.1).left.base '' C := by
        have := congrFun (hxπ.trans (Set.mem_preimage.mp hx₀).symm) ⟨C, hC'⟩
        exact congrArg Subtype.val this
      rw [TIso_hom]
      erw [hcomp, h1, ← hcomp, mul_inv_cancel, left_rightTranslation_one]
      ext a
      constructor
      · rintro ⟨b, hb, rfl⟩; exact hb
      · intro ha; exact ⟨a, ha, rfl⟩
    obtain ⟨e⟩ := AlgebraicGeometry.Scheme.Modules.IsInvertible.nonempty_pullback_iso_of_forall_maximal_isIrreducible_image_eq
      hX h𝓜 θ hθ (TIso f (x.1 * x₀.1⁻¹)) hfix
    rw [AlgebraicGeometry.Polarisation.mem_kernelPts_iff_nonempty_pullback_translate_iso, ← left_rightTranslation_eq_translate]
    exact ⟨e⟩
  have hfin : Finite (Φ ⁻¹' {π}) := by
    refine Finite.of_injective
      (fun x : Φ ⁻¹' {π} => (⟨overHomToSchemeHomOver (x.1.1 * x₀.1⁻¹), key x.1 x.2⟩ : kernelPts f L 𝓜)) ?_
    intro x y hxy
    have h1 : overHomToSchemeHomOver (x.1.1 * x₀.1⁻¹) = overHomToSchemeHomOver (y.1.1 * x₀.1⁻¹) :=
      congrArg Subtype.val hxy
    have h2 := congrArg schemeHomOverToOverHom h1
    simp only [schemeHomOverToOverHom_overHomToSchemeHomOver] at h2
    exact Subtype.ext (Subtype.ext (mul_right_cancel h2))
  exact @not_finite _ hπ hfin
end S_AlgebraicGeometry_Polarisation_finite_setOf_forall_pullbackSection_eq_zero_iff_of_finite_kernelPts
end FermatProofs
end
section
attribute [-instance] SheafOfModules.isIso_ihomModelToIhom
attribute [-simp] RegularLocalRingQuotientAscent.dualNumberFst_apply AlgebraicGeometry.Scheme.Modules.tensorPow_zero AlgebraicGeometry.Scheme.Modules.tensorPow_succ AlgebraicGeometry.Scheme.Modules.tensorSections_zero_right AlgebraicGeometry.Scheme.Modules.map_unitSection AlgebraicGeometry.Scheme.Modules.tensorSectionsBilin_apply AlgebraicGeometry.Scheme.Modules.tensorPowSection_zero AlgebraicGeometry.Scheme.Modules.tensorSections_zero_left PresheafOfModules.InternalHom.IsSheafAux.appAt_toPresheafHom SheafOfModules.ihomSectionsEquivFamily_unit AlgebraicGeometry.Scheme.Modules.restrictHomEquivFamily_apply SheafOfModules.ihomEval_unit_app AlgebraicGeometry.Scheme.Modules.ihomEval_zero_right AlgebraicGeometry.Scheme.Modules.ihomEval_zero_left AlgebraicGeometry.Scheme.Modules.homOfFamily_app_apply SheafOfModules.unit_ihomSectionsEquivFamily AlgebraicGeometry.Scheme.Modules.familyOfHom_app AlgebraicGeometry.Scheme.Modules.restrictUnitIso_hom_app_apply AlgebraicGeometry.Scheme.Modules.restrictUnitIso_inv_app_apply AlgebraicGeometry.Scheme.Modules.restrictHomOfFamily_app_apply AlgebraicGeometry.Scheme.Modules.restrictHomEquivFamily_symm_apply

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian
  AlgebraicGeometry.Polarisation

open scoped CategoryTheory.MonObj

theorem AlgebraicGeometry.Polarisation.finite_setOf_forall_pullbackSection_eq_zero_iff_of_finite_kernelPts
    (k : Type) [Field k] [IsAlgClosed k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f) (hA : AbelianSchemePropertyBundle k f)
    (𝓜 : A.Modules) (h𝓜 : Scheme.Modules.IsInvertible 𝓜) (hK : (kernelPts f L 𝓜).Finite)
    (θ : 𝟙_ A.Modules ⟶ 𝓜) (hθ : θ ≠ 0) :
    letI : GrpObj (Over.mk f) := L.grpObjOverMk
    Set.Finite {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Over.mk f |
        ∀ z : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Over.mk f,
          Scheme.Modules.pullbackSection z.left θ = 0 ↔ Scheme.Modules.pullbackSection (z * x).left θ = 0} := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Polarisation_finite_setOf_forall_pullbackSection_eq_zero_iff_of_finite_kernelPts.solution
end
