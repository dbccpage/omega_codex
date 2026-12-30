import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.RelativePicard.Functor
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.CechCohomology.TwoAffineOpenCover
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.BaseChange.AffineSectionsTensor
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheavesOfModules.SectionsTensor
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheavesOfModules.PullbackLocalSection
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Frames.IsomorphismOfCoveringFrames
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Frames.Pullback
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Frames.FrameOfTrivialisation
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheavesOfModules.GluingOfCocycle
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Frames.GluingOfCocycle
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Frames.UnitCocycle
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Frames.Trivialisation
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AbelianSchemes.PolarisedAbelianScheme
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AbelianSchemes.PolarisationRosati
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Smooth.StalkRegularDiscreteValuation
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.RegularRings.UniqueFactorization
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.RegularRings.IsDomain
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.IntegralReduced.IntegralOfDomainStalks
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_isRegularRing_stalk_of_forall_isRegularLocalRing_stalk

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite

universe u

theorem solution
    {X : Scheme.{u}} (hX : ∀ x : X, IsRegularLocalRing (X.presheaf.stalk x)) (x : X) :
    IsRegularRing (X.presheaf.stalk x) := by

  obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset (X := X) (x := x) (U := ⊤) trivial

  letI algx : Algebra Γ(X, U) (X.presheaf.stalk x) := TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨x, hxU⟩
  haveI hlocx : IsLocalization.AtPrime (X.presheaf.stalk x) (hU.primeIdealOf ⟨x, hxU⟩).asIdeal :=
    hU.isLocalization_stalk ⟨x, hxU⟩
  haveI : IsRegularLocalRing (X.presheaf.stalk x) := hX x
  rw [isRegularRing_iff]
  intro q hq

  set T := Localization.AtPrime q with hT
  set q' : Ideal Γ(X, U) := q.comap (algebraMap Γ(X, U) (X.presheaf.stalk x)) with hq'
  haveI hq'p : q'.IsPrime := Ideal.comap_isPrime _ q
  have hlocT : IsLocalization.AtPrime T q' :=
    IsLocalization.isLocalization_isLocalization_atPrime_isLocalization
      ((hU.primeIdealOf ⟨x, hxU⟩).asIdeal.primeCompl) (T := T) q

  set y : PrimeSpectrum Γ(X, U) := ⟨q', hq'p⟩ with hy
  have hyU : hU.fromSpec y ∈ U := by
    have : hU.fromSpec y ∈ Set.range hU.fromSpec := ⟨y, rfl⟩
    rwa [hU.range_fromSpec] at this
  have hlocy := hU.isLocalization_stalk' y hyU
  letI algy : Algebra Γ(X, U) (X.presheaf.stalk (hU.fromSpec y)) :=
    TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨hU.fromSpec y, hyU⟩
  haveI : IsRegularLocalRing (X.presheaf.stalk (hU.fromSpec y)) := hX _

  have e : X.presheaf.stalk (hU.fromSpec y) ≃ₐ[Γ(X, U)] T :=
    @IsLocalization.algEquiv Γ(X, U) _ y.asIdeal.primeCompl (X.presheaf.stalk (hU.fromSpec y)) _ algy hlocy T _ _
      hlocT
  exact IsRegularLocalRing.of_ringEquiv e.toRingEquiv
end S_AlgebraicGeometry_Scheme_isRegularRing_stalk_of_forall_isRegularLocalRing_stalk
end FermatProofs
end
section

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite

universe u

theorem AlgebraicGeometry.Scheme.isRegularRing_stalk_of_forall_isRegularLocalRing_stalk
    {X : Scheme.{u}} (hX : ∀ x : X, IsRegularLocalRing (X.presheaf.stalk x)) (x : X) :
    IsRegularRing (X.presheaf.stalk x) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_isRegularRing_stalk_of_forall_isRegularLocalRing_stalk.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_exists_locallyTrivial_opensRange_nonempty_pullback_iso

set_option autoImplicit false

universe u

open CategoryTheory AlgebraicGeometry

namespace P0PushforwardStart

noncomputable def pullbackPushforwardIso {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j]
    (M : U.Modules) :
    (Scheme.Modules.pullback j).obj ((Scheme.Modules.pushforward j).obj M) ≅ M :=
  ((Scheme.Modules.restrictFunctorIsoPullback j).symm.app _) ≪≫
    (Scheme.Modules.restrictFunctorAdjCounitIso j).app M

noncomputable def pullbackImageIsoUnit {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j]
    (M : U.Modules) (V : U.Opens)
    (eV : (Scheme.Modules.pullback V.ι).obj M ≅ SheafOfModules.unit V.toScheme.ringCatSheaf) :
    (Scheme.Modules.pullback (j ''ᵁ V).ι).obj ((Scheme.Modules.pushforward j).obj M) ≅
      SheafOfModules.unit (j ''ᵁ V).toScheme.ringCatSheaf :=
  let φ := j.isoImage V
  have hfact : (j ''ᵁ V).ι = φ.inv ≫ (V.ι ≫ j) := (Scheme.Hom.isoImage_inv_ι j V).symm
  (Scheme.Modules.pullbackCongr hfact).app _ ≪≫
    ((Scheme.Modules.pullbackComp φ.inv (V.ι ≫ j)).app _).symm ≪≫
    (Scheme.Modules.pullback φ.inv).mapIso
      (((Scheme.Modules.pullbackComp V.ι j).app _).symm ≪≫
        (Scheme.Modules.pullback V.ι).mapIso (pullbackPushforwardIso j M) ≪≫ eV) ≪≫
    Scheme.Modules.pullbackUnitIso φ.inv

end P0PushforwardStart

theorem solution
    {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j]
    {M : U.Modules} (hM : Scheme.Modules.IsInvertible M) :
    ∃ 𝓛 : X.Modules,
      (∀ x ∈ Scheme.Hom.opensRange j, ∃ U : X.Opens, x ∈ U ∧ U ≤ Scheme.Hom.opensRange j ∧
        Nonempty ((Scheme.Modules.pullback U.ι).obj 𝓛 ≅ SheafOfModules.unit (U : Scheme.{u}).ringCatSheaf)) ∧
      Nonempty ((Scheme.Modules.pullback j).obj 𝓛 ≅ M) := by
  refine ⟨(Scheme.Modules.pushforward j).obj M, ?_,
    ⟨P0PushforwardStart.pullbackPushforwardIso j M⟩⟩
  intro x hx
  obtain ⟨u, rfl⟩ := Scheme.Hom.mem_opensRange.mp hx
  obtain ⟨V, huV, ⟨eV⟩⟩ := hM.exists_trivialization u
  exact ⟨j ''ᵁ V, ⟨u, huV, rfl⟩, Scheme.Hom.image_le_opensRange j V,
    ⟨P0PushforwardStart.pullbackImageIsoUnit j M V eV⟩⟩
end S_AlgebraicGeometry_Scheme_Modules_IsInvertible_exists_locallyTrivial_opensRange_nonempty_pullback_iso
end FermatProofs
end
section

set_option autoImplicit false

universe u

open CategoryTheory AlgebraicGeometry

theorem AlgebraicGeometry.Scheme.Modules.IsInvertible.exists_locallyTrivial_opensRange_nonempty_pullback_iso
    {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j]
    {M : U.Modules} (hM : Scheme.Modules.IsInvertible M) :
    ∃ 𝓛 : X.Modules,
      (∀ x ∈ Scheme.Hom.opensRange j, ∃ U : X.Opens, x ∈ U ∧ U ≤ Scheme.Hom.opensRange j ∧
        Nonempty ((Scheme.Modules.pullback U.ι).obj 𝓛 ≅ SheafOfModules.unit (U : Scheme.{u}).ringCatSheaf)) ∧
      Nonempty ((Scheme.Modules.pullback j).obj 𝓛 ≅ M) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_exists_locallyTrivial_opensRange_nonempty_pullback_iso.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_isLocalization_map_app_pullback_fst_preimage_of_isAffineOpen

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open TensorProduct

universe u

theorem solution
    {R : Type u} [CommRing R] (M : Submonoid R) (T : Type u) [CommRing T] [Algebra R T] [IsLocalization M T]
    {B : Scheme.{u}} (q : B ⟶ Spec (CommRingCat.of R)) (V : B.Opens) (hV : IsAffineOpen V) :
    letI := ((pullback.fst q (Spec.map (CommRingCat.ofHom (algebraMap R T)))).app V).hom.toAlgebra
    IsLocalization
      (M.map (((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ q.appTop ≫
          B.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op).hom : R →* Γ(B, V)))
      Γ(pullback q (Spec.map (CommRingCat.ofHom (algebraMap R T))),
        pullback.fst q (Spec.map (CommRingCat.ofHom (algebraMap R T))) ⁻¹ᵁ V) := by

  let ι : Spec (CommRingCat.of T) ⟶ Spec (CommRingCat.of R) := Spec.map (CommRingCat.ofHom (algebraMap R T))
  letI algB : Algebra R Γ(B, V) := Scheme.TwoAffineOpenCover.algebraOfHom q V
  letI algP : Algebra Γ(B, V) Γ(pullback q ι, pullback.fst q ι ⁻¹ᵁ V) :=
    ((pullback.fst q ι).app V).hom.toAlgebra

  letI algRP : Algebra R Γ(pullback q ι, pullback.fst q ι ⁻¹ᵁ V) :=
    Scheme.TwoAffineOpenCover.algebraOfHom (pullback.fst q ι ≫ q) (pullback.fst q ι ⁻¹ᵁ V)
  show IsLocalization (Algebra.algebraMapSubmonoid Γ(B, V) M) Γ(pullback q ι, pullback.fst q ι ⁻¹ᵁ V)

  haveI hT : IsLocalization (Algebra.algebraMapSubmonoid Γ(B, V) M) (Γ(B, V) ⊗[R] T) :=
    IsLocalization.tensor T M

  obtain ⟨ε, -, hε, -, -⟩ :=
    AlgebraicGeometry.exists_algEquiv_sections_pullback_fst_preimage_tensor_of_isAffineOpen R q T
  let e : Γ(pullback q ι, pullback.fst q ι ⁻¹ᵁ V) ≃ₐ[Γ(B, V)] (Γ(B, V) ⊗[R] T) :=
    AlgEquiv.ofRingEquiv (f := (ε V hV).toRingEquiv) (fun a => by
      change ε V hV (((pullback.fst q ι).app V).hom a) = a ⊗ₜ[R] (1 : T)
      exact hε V hV a)

  exact IsLocalization.isLocalization_of_algEquiv _ e.symm
end S_AlgebraicGeometry_isLocalization_map_app_pullback_fst_preimage_of_isAffineOpen
end FermatProofs
end
section
attribute [-instance] TwoChartCech.Sections.M0_moduleA TwoChartCech.Sections.M1_module TwoChartCech.Cover.A01_algebra TwoChartCech.Cover.A0_algebra TwoChartCech.Cover.A1_commRing TwoChartCech.Cover.A1_algebra TwoChartCech.Sections.M01_module TwoChartCech.Sections.M0_addCommGroup TwoChartCech.Sections.M0_tower TwoChartCech.Sections.M01_addCommGroup TwoChartCech.Cover.A0_commRing TwoChartCech.Sections.M1_tower TwoChartCech.Sections.M01_moduleA TwoChartCech.Sections.M0_module TwoChartCech.Sections.M1_moduleA TwoChartCech.Sections.M1_addCommGroup TwoChartCech.Cover.A01_commRing TwoChartCech.Sections.M01_tower CoherentBaseChange.TwoTermComplex.C0_module CoherentBaseChange.TwoTermComplex.C0_addCommGroup CoherentBaseChange.TwoTermComplex.C1_module CoherentBaseChange.TwoTermComplex.C1_addCommGroup CoherentBaseChange.TwoTermComplex.C0_free CoherentBaseChange.TwoTermComplex.C1_finite CoherentBaseChange.TwoTermComplex.C0_finite CoherentBaseChange.TwoTermComplex.C1_free
attribute [-simp] AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.sizeOf_spec AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U1 AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U0 TwoChartCech.Sections.mk.injEq TwoChartCech.Cover.mk.injEq TwoChartCech.GrothendieckComplex.mk.injEq TwoChartCech.Sections.mk.sizeOf_spec TwoChartCech.Cover.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r0_apply TwoChartCech.GrothendieckComplex.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r1_apply CoherentBaseChange.TwoTermComplex.mk.sizeOf_spec CoherentBaseChange.TwoTermComplex.mk.injEq

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

universe u

theorem AlgebraicGeometry.isLocalization_map_app_pullback_fst_preimage_of_isAffineOpen
    {R : Type u} [CommRing R] (M : Submonoid R) (T : Type u) [CommRing T] [Algebra R T] [IsLocalization M T]
    {B : Scheme.{u}} (q : B ⟶ Spec (CommRingCat.of R)) (V : B.Opens) (hV : IsAffineOpen V) :
    letI := ((pullback.fst q (Spec.map (CommRingCat.ofHom (algebraMap R T)))).app V).hom.toAlgebra
    IsLocalization
      (M.map (((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ q.appTop ≫
          B.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op).hom : R →* Γ(B, V)))
      Γ(pullback q (Spec.map (CommRingCat.ofHom (algebraMap R T))),
        pullback.fst q (Spec.map (CommRingCat.ofHom (algebraMap R T))) ⁻¹ᵁ V) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_isLocalization_map_app_pullback_fst_preimage_of_isAffineOpen.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_Modules_exists_nonempty_iso_pullback_away_of_nonempty_iso_pullback_atPrime
attribute [-instance] SheafOfModules.isIso_ihomModelToIhom PresheafOfModules.PullbackMonoidal.pullback_monoidal PresheafOfModules.PullbackMonoidal.isIso_δ PresheafOfModules.pushforward_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_η PresheafOfModules.free_monoidal PresheafOfModules.restrictScalars_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_pullback_oplax_tensorator PresheafOfModules.pullback_oplaxMonoidal PresheafOfModules.PullbackMonoidal.instPreservesColimitsOfSizeCompOppositeCommRingCatRingCatForget₂RingHomCarrierCarrierPb PresheafOfModules.pullback_monoidal' AlgebraicGeometry.Scheme.Modules.preservesBinaryProducts_opensMap AlgebraicGeometry.Scheme.Modules.pullback_monoidal AlgebraicGeometry.Scheme.Modules.sheafify_isLocalization' AlgebraicGeometry.Scheme.Modules.preservesTerminal_opensMap AlgebraicGeometry.Scheme.Modules.pullback₀_monoidal AlgebraicGeometry.Scheme.Modules.preservesFiniteProducts_opensMap AlgebraicGeometry.Scheme.Modules.instLiftingPresheafOfModulesSheafifyPresheafWOpensCarrierCarrierCommRingCatGrothendieckTopologyObjFunctorOppositeIsSheafSheafCompPullback₀Pullback TwoChartCech.Sections.M0_moduleA TwoChartCech.Sections.M1_module TwoChartCech.Cover.A01_algebra TwoChartCech.Cover.A0_algebra TwoChartCech.Cover.A1_commRing TwoChartCech.Cover.A1_algebra TwoChartCech.Sections.M01_module TwoChartCech.Sections.M0_addCommGroup TwoChartCech.Sections.M0_tower TwoChartCech.Sections.M01_addCommGroup TwoChartCech.Cover.A0_commRing TwoChartCech.Sections.M1_tower TwoChartCech.Sections.M01_moduleA TwoChartCech.Sections.M0_module TwoChartCech.Sections.M1_moduleA TwoChartCech.Sections.M1_addCommGroup TwoChartCech.Cover.A01_commRing TwoChartCech.Sections.M01_tower CoherentBaseChange.TwoTermComplex.C0_module CoherentBaseChange.TwoTermComplex.C0_addCommGroup CoherentBaseChange.TwoTermComplex.C1_module CoherentBaseChange.TwoTermComplex.C1_addCommGroup
attribute [-instance] CoherentBaseChange.TwoTermComplex.C0_free CoherentBaseChange.TwoTermComplex.C1_finite CoherentBaseChange.TwoTermComplex.C0_finite CoherentBaseChange.TwoTermComplex.C1_free
attribute [-simp] PresheafOfModules.InternalHom.IsSheafAux.appAt_toPresheafHom SheafOfModules.ihomSectionsEquivFamily_unit AlgebraicGeometry.Scheme.Modules.restrictHomEquivFamily_apply SheafOfModules.ihomEval_unit_app AlgebraicGeometry.Scheme.Modules.ihomEval_zero_right AlgebraicGeometry.Scheme.Modules.ihomEval_zero_left AlgebraicGeometry.Scheme.Modules.homOfFamily_app_apply SheafOfModules.unit_ihomSectionsEquivFamily AlgebraicGeometry.Scheme.Modules.familyOfHom_app AlgebraicGeometry.Scheme.Modules.restrictUnitIso_hom_app_apply AlgebraicGeometry.Scheme.Modules.restrictUnitIso_inv_app_apply AlgebraicGeometry.Scheme.Modules.restrictHomOfFamily_app_apply AlgebraicGeometry.Scheme.Modules.restrictHomEquivFamily_symm_apply PresheafOfModules.freeεIso_hom_app PresheafOfModules.freeμIso_hom_app AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.sizeOf_spec AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U1 AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U0 TwoChartCech.Sections.mk.injEq TwoChartCech.Cover.mk.injEq TwoChartCech.GrothendieckComplex.mk.injEq TwoChartCech.Sections.mk.sizeOf_spec TwoChartCech.Cover.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r0_apply TwoChartCech.GrothendieckComplex.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r1_apply CoherentBaseChange.TwoTermComplex.mk.sizeOf_spec CoherentBaseChange.TwoTermComplex.mk.injEq

set_option autoImplicit false

p2m_open "CategoryTheory CategoryTheory.Limits AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_Scheme_Modules_exists_nonempty_iso_pullback_away_of_nonempty_iso_pullback_atPrime.AlgebraicGeometry TopologicalSpace Opposite"

universe u

noncomputable section

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "Spec.map_comp Scheme.Modules.pullback Scheme.Hom QuasiCompact Spec Spec.map Scheme.ΓSpecIso_inv_naturality Scheme QuasiCompact.compactSpace_of_compactSpace Scheme.Hom.comp_appTop Scheme.Modules.pullbackCongr IsAffineOpen isCompact_iff_finite_and_eq_biUnion_affineOpens Scheme.Modules QuasiSeparated Scheme.Modules.map_smul quasiSeparated_iff_quasiSeparatedSpace Scheme.Modules.pullbackComp Scheme.ΓSpecIso Scheme.Modules.IsInvertible isLocalization_map_app_pullback_fst_preimage_of_isAffineOpen Scheme.Hom.appInf Scheme.Hom.appInf_apply Scheme.Hom.appInf_map_left Scheme.Hom.appInf_map_right"
namespace Scheme
p2m_export "AlgebraicGeometry.Scheme" "Modules.pullback Hom.id_app Hom Γ ΓSpecIso_inv_naturality Hom.comp_appTop affineOpens Hom.comp_app Modules.pullbackCongr isBasis_affineOpens Modules Opens Modules.map_smul Modules.pullbackComp ΓSpecIso Modules.IsInvertible Modules.pullbackLocalSection Hom.appInf Hom.appInf_apply Hom.appInf_map_left Hom.appInf_map_right"
namespace Modules
p2m_export "AlgebraicGeometry.Scheme.Modules" "hom_ext Hom.app_smul Hom.mapPresheaf pullback presheaf Hom.comp_app Hom Hom.id_app pullbackCongr map_smul pullbackComp IsInvertible IsFrameOn pullbackLocalSection pullbackLocalSection_smul map_homOfLE_pullbackLocalSection exists_iso_app_eq_of_iSup_eq_top_of_forall_smul_eq exists_isFrameOn_of_pullback_iso_unit"
p2m_open "AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme AlgebraicGeometry"

variable {X : Scheme.{u}}

lemma presheaf_map_homOfLE_refl' {U : X.Opens} (s : Γ(X, U)) :
    X.presheaf.map (homOfLE (le_refl U)).op s = s := by
  have : homOfLE (le_refl U) = 𝟙 U := rfl
  rw [this, op_id, X.presheaf.map_id]; rfl

namespace Hom p2m_export "AlgebraicGeometry.Scheme.Modules.Hom" "app_smul mapPresheaf comp_app id_app app" end Hom
p2m_open_scoped "AlgebraicGeometry.Scheme.Modules.Hom" in

lemma Hom.app_map_homOfLE {M N : X.Modules} (φ : M ⟶ N) {U W : X.Opens} (h : W ≤ U) (s : Γ(M, U)) :
    φ.app W (M.presheaf.map (homOfLE h).op s) = N.presheaf.map (homOfLE h).op (φ.app U s) := by
  have := (Hom.mapPresheaf φ).naturality (homOfLE h).op
  exact (congrFun (congrArg (fun f => (ConcreteCategory.hom f : Γ(M, U) → Γ(N, W))) this) s)

private def _root_.AlgebraicGeometry.Scheme.Hom.appInf {Y : Scheme.{u}} (π : Y ⟶ X) (V W : X.Opens) :
    Γ(X, V ⊓ W) ⟶ Γ(Y, π ⁻¹ᵁ V ⊓ π ⁻¹ᵁ W) :=
  π.app (V ⊓ W)

p2m_alias "FermatProofs.S_AlgebraicGeometry_Scheme_Modules_exists_nonempty_iso_pullback_away_of_nonempty_iso_pullback_atPrime.AlgebraicGeometry.Scheme.Hom.appInf" "AlgebraicGeometry.Scheme.Hom.appInf"
private lemma _root_.AlgebraicGeometry.Scheme.Hom.appInf_apply {Y : Scheme.{u}} (π : Y ⟶ X) (V W : X.Opens) (t : Γ(X, V ⊓ W)) :
    π.appInf V W t = π.app (V ⊓ W) t := rfl

p2m_alias "FermatProofs.S_AlgebraicGeometry_Scheme_Modules_exists_nonempty_iso_pullback_away_of_nonempty_iso_pullback_atPrime.AlgebraicGeometry.Scheme.Hom.appInf_apply" "AlgebraicGeometry.Scheme.Hom.appInf_apply"

private lemma _root_.AlgebraicGeometry.Scheme.Hom.appInf_map_left {Y : Scheme.{u}} (π : Y ⟶ X) (V W : X.Opens) (y : Γ(X, V)) :
    π.appInf V W (X.presheaf.map (homOfLE inf_le_left).op y) =
      Y.presheaf.map (homOfLE (inf_le_left : π ⁻¹ᵁ V ⊓ π ⁻¹ᵁ W ≤ π ⁻¹ᵁ V)).op (π.app V y) := by
  have h := congrArg (fun k => (ConcreteCategory.hom k) y) (π.naturality (homOfLE (inf_le_left : V ⊓ W ≤ V)).op)
  simp only [CategoryTheory.comp_apply] at h
  exact h

p2m_alias "FermatProofs.S_AlgebraicGeometry_Scheme_Modules_exists_nonempty_iso_pullback_away_of_nonempty_iso_pullback_atPrime.AlgebraicGeometry.Scheme.Hom.appInf_map_left" "AlgebraicGeometry.Scheme.Hom.appInf_map_left"

private lemma _root_.AlgebraicGeometry.Scheme.Hom.appInf_map_right {Y : Scheme.{u}} (π : Y ⟶ X) (V W : X.Opens) (y : Γ(X, W)) :
    π.appInf V W (X.presheaf.map (homOfLE inf_le_right).op y) =
      Y.presheaf.map (homOfLE (inf_le_right : π ⁻¹ᵁ V ⊓ π ⁻¹ᵁ W ≤ π ⁻¹ᵁ W)).op (π.app W y) := by
  have h := congrArg (fun k => (ConcreteCategory.hom k) y) (π.naturality (homOfLE (inf_le_right : V ⊓ W ≤ W)).op)
  simp only [CategoryTheory.comp_apply] at h
  exact h

p2m_alias "FermatProofs.S_AlgebraicGeometry_Scheme_Modules_exists_nonempty_iso_pullback_away_of_nonempty_iso_pullback_atPrime.AlgebraicGeometry.Scheme.Hom.appInf_map_right" "AlgebraicGeometry.Scheme.Hom.appInf_map_right"
namespace IsFrameOn p2m_export "AlgebraicGeometry.Scheme.Modules.IsFrameOn" "mono map existsUnique pullbackLocalSection" end IsFrameOn
namespace IsFrameOn
p2m_open_scoped "AlgebraicGeometry.Scheme.Modules.IsFrameOn" in

private lemma _root_.AlgebraicGeometry.Scheme.Modules.IsFrameOn.unit_smul {M : X.Modules} {U V : X.Opens} {s : Γ(M, U)} (hs : IsFrameOn s V)
    {v : Γ(X, U)} (hv : IsUnit v) : IsFrameOn (v • s) V := by
  intro W hWU hWV
  have e : (fun g : Γ(X, W) => g • M.presheaf.map (homOfLE hWU).op (v • s)) =
      (fun g : Γ(X, W) => g • M.presheaf.map (homOfLE hWU).op s) ∘
        (fun g : Γ(X, W) => g * X.presheaf.map (homOfLE hWU).op v) := by
    funext g
    simp only [Function.comp_apply, Scheme.Modules.map_smul, mul_smul]
  rw [e]
  exact (hs hWU hWV).comp (Units.mulRight_bijective (hv.map (X.presheaf.map (homOfLE hWU).op).hom).unit)

end IsFrameOn
p2m_export "AlgebraicGeometry.Scheme.Modules" "IsFrameOn.unit_smul"
lemma presheaf_map_homOfLE_refl {M : X.Modules} {U : X.Opens} (s : Γ(M, U)) :
    M.presheaf.map (homOfLE (le_refl U)).op s = s := by
  have : homOfLE (le_refl U) = 𝟙 U := rfl
  rw [this, op_id, M.presheaf.map_id]; rfl

namespace IsFrameOn
p2m_open_scoped "AlgebraicGeometry.Scheme.Modules.IsFrameOn" in

private lemma _root_.AlgebraicGeometry.Scheme.Modules.IsFrameOn.existsUnique_self {M : X.Modules} {U : X.Opens} {s : Γ(M, U)} (hs : IsFrameOn s U)
    (x : Γ(M, U)) : ∃! g : Γ(X, U), g • s = x := by
  have := hs.existsUnique le_rfl le_rfl x
  simpa only [presheaf_map_homOfLE_refl] using this

end IsFrameOn
p2m_export "AlgebraicGeometry.Scheme.Modules" "IsFrameOn.existsUnique_self"
namespace IsFrameOn
p2m_open_scoped "AlgebraicGeometry.Scheme.Modules.IsFrameOn" in
private lemma _root_.AlgebraicGeometry.Scheme.Modules.IsFrameOn.smul_left_cancel {M : X.Modules} {U : X.Opens} {s : Γ(M, U)} (hs : IsFrameOn s U)
    {g g' : Γ(X, U)} (h : g • s = g' • s) : g = g' :=
  (hs.existsUnique_self (g' • s)).unique h rfl

end IsFrameOn
p2m_export "AlgebraicGeometry.Scheme.Modules" "IsFrameOn.smul_left_cancel"
namespace IsFrameOn
p2m_open_scoped "AlgebraicGeometry.Scheme.Modules.IsFrameOn" in

private lemma _root_.AlgebraicGeometry.Scheme.Modules.IsFrameOn.smul_left_cancel' {M : X.Modules} {U V W : X.Opens} {s : Γ(M, U)} (hs : IsFrameOn s V)
    (hWU : W ≤ U) (hWV : W ≤ V) {g g' : Γ(X, W)}
    (h : g • M.presheaf.map (homOfLE hWU).op s = g' • M.presheaf.map (homOfLE hWU).op s) : g = g' :=
  (hs.existsUnique hWU hWV _).unique h rfl

end IsFrameOn
p2m_export "AlgebraicGeometry.Scheme.Modules" "IsFrameOn.smul_left_cancel'"
section Trans

variable {L : X.Modules} {ι : Type*} {U : ι → X.Opens} {s : ∀ k, Γ(L, U k)}

namespace IsFrameOn
p2m_open_scoped "AlgebraicGeometry.Scheme.Modules.IsFrameOn" in

private def _root_.AlgebraicGeometry.Scheme.Modules.IsFrameOn.trans (hs : ∀ k, IsFrameOn (s k) (U k)) (i j : ι) : Γ(X, U i ⊓ U j) :=
  ((hs i).existsUnique (inf_le_left : U i ⊓ U j ≤ U i) inf_le_left
    (L.presheaf.map (homOfLE (inf_le_right : U i ⊓ U j ≤ U j)).op (s j))).exists.choose

end IsFrameOn
p2m_export "AlgebraicGeometry.Scheme.Modules" "IsFrameOn.trans"
p2m_open_scoped "AlgebraicGeometry.Scheme.Modules.IsFrameOn" in
lemma IsFrameOn.trans_spec (hs : ∀ k, IsFrameOn (s k) (U k)) (i j : ι) :
    IsFrameOn.trans hs i j • L.presheaf.map (homOfLE (inf_le_left : U i ⊓ U j ≤ U i)).op (s i) =
      L.presheaf.map (homOfLE (inf_le_right : U i ⊓ U j ≤ U j)).op (s j) :=
  ((hs i).existsUnique (inf_le_left : U i ⊓ U j ≤ U i) inf_le_left
    (L.presheaf.map (homOfLE (inf_le_right : U i ⊓ U j ≤ U j)).op (s j))).exists.choose_spec

p2m_open_scoped "AlgebraicGeometry.Scheme.Modules.IsFrameOn" in

lemma IsFrameOn.app_trans_smul_pullbackLocalSection {Y : Scheme.{u}} (π : Y ⟶ X)
    (hs : ∀ k, IsFrameOn (s k) (U k)) (i j : ι) :
    π.appInf (U i) (U j) (IsFrameOn.trans hs i j) •
        ((Scheme.Modules.pullback π).obj L).presheaf.map
          (homOfLE (inf_le_left : π ⁻¹ᵁ U i ⊓ π ⁻¹ᵁ U j ≤ π ⁻¹ᵁ U i)).op (Modules.pullbackLocalSection π (s i)) =
      ((Scheme.Modules.pullback π).obj L).presheaf.map
          (homOfLE (inf_le_right : π ⁻¹ᵁ U i ⊓ π ⁻¹ᵁ U j ≤ π ⁻¹ᵁ U j)).op (Modules.pullbackLocalSection π (s j)) := by
  have h₁ := map_homOfLE_pullbackLocalSection π (inf_le_left : U i ⊓ U j ≤ U i) (s i)
  have h₂ := map_homOfLE_pullbackLocalSection π (inf_le_right : U i ⊓ U j ≤ U j) (s j)
  change π.app (U i ⊓ U j) (IsFrameOn.trans hs i j) •
      ((Scheme.Modules.pullback π).obj L).presheaf.map
        (homOfLE (π.preimage_mono (inf_le_left : U i ⊓ U j ≤ U i))).op (Modules.pullbackLocalSection π (s i)) =
    ((Scheme.Modules.pullback π).obj L).presheaf.map
        (homOfLE (π.preimage_mono (inf_le_right : U i ⊓ U j ≤ U j))).op (Modules.pullbackLocalSection π (s j))
  rw [h₁, h₂, ← pullbackLocalSection_smul, IsFrameOn.trans_spec]

end Trans

lemma exists_units_of_iso {Y : Scheme.{u}} (π : Y ⟶ X) {L₁ L₂ : X.Modules} {ι : Type*} {U : ι → X.Opens}
    {a : ∀ k, Γ(L₁, U k)} {b : ∀ k, Γ(L₂, U k)}
    (ha : ∀ k, IsFrameOn (a k) (U k)) (hb : ∀ k, IsFrameOn (b k) (U k))
    (e : (Scheme.Modules.pullback π).obj L₁ ≅ (Scheme.Modules.pullback π).obj L₂) :
    ∃ u : ∀ k, Γ(Y, π ⁻¹ᵁ U k), (∀ k, IsUnit (u k)) ∧
      ∀ i j, π.appInf (U i) (U j) (IsFrameOn.trans ha i j) *
          Y.presheaf.map (homOfLE (inf_le_left : π ⁻¹ᵁ U i ⊓ π ⁻¹ᵁ U j ≤ π ⁻¹ᵁ U i)).op (u i) =
        Y.presheaf.map (homOfLE (inf_le_right : π ⁻¹ᵁ U i ⊓ π ⁻¹ᵁ U j ≤ π ⁻¹ᵁ U j)).op (u j) *
          π.appInf (U i) (U j) (IsFrameOn.trans hb i j) := by
  classical
  have hA : ∀ k, IsFrameOn (Modules.pullbackLocalSection π (a k)) (π ⁻¹ᵁ U k) :=
    fun k => (ha k).pullbackLocalSection π
  have hB : ∀ k, IsFrameOn (Modules.pullbackLocalSection π (b k)) (π ⁻¹ᵁ U k) :=
    fun k => (hb k).pullbackLocalSection π
  have hu := fun k => (hB k).existsUnique_self (e.hom.app _ (Modules.pullbackLocalSection π (a k)))
  choose u hu₁ _hu₂ using hu
  have hw := fun k => (hA k).existsUnique_self (e.inv.app _ (Modules.pullbackLocalSection π (b k)))
  choose w hw₁ _hw₂ using hw
  refine ⟨u, fun k => ?_, fun i j => ?_⟩
  · refine IsUnit.of_mul_eq_one (w k) ?_
    apply (hA k).smul_left_cancel
    rw [one_smul, mul_smul, hw₁ k, ← Hom.app_smul, hu₁ k, ← CategoryTheory.comp_apply, ← Hom.comp_app,
      e.hom_inv_id, Hom.id_app]
    rfl
  · apply (hB i).smul_left_cancel' inf_le_left inf_le_left
    rw [mul_smul, mul_smul, IsFrameOn.app_trans_smul_pullbackLocalSection π hb i j,
      ← Scheme.Modules.map_smul, ← Scheme.Modules.map_smul, hu₁ i, hu₁ j,
      ← Hom.app_map_homOfLE, ← Hom.app_map_homOfLE, ← Hom.app_smul]
    erw [IsFrameOn.app_trans_smul_pullbackLocalSection π ha i j]

lemma nonempty_iso_of_units {Y : Scheme.{u}} (π : Y ⟶ X) {L₁ L₂ : X.Modules} {ι : Type u} [LinearOrder ι]
    {U : ι → X.Opens} (hU : ⨆ k, U k = ⊤)
    {a : ∀ k, Γ(L₁, U k)} {b : ∀ k, Γ(L₂, U k)}
    (ha : ∀ k, IsFrameOn (a k) (U k)) (hb : ∀ k, IsFrameOn (b k) (U k))
    (v : ∀ k, Γ(Y, π ⁻¹ᵁ U k)) (hv : ∀ k, IsUnit (v k))
    (hcoc : ∀ i j, π.appInf (U i) (U j) (IsFrameOn.trans ha i j) *
          Y.presheaf.map (homOfLE (inf_le_left : π ⁻¹ᵁ U i ⊓ π ⁻¹ᵁ U j ≤ π ⁻¹ᵁ U i)).op (v i) =
        Y.presheaf.map (homOfLE (inf_le_right : π ⁻¹ᵁ U i ⊓ π ⁻¹ᵁ U j ≤ π ⁻¹ᵁ U j)).op (v j) *
          π.appInf (U i) (U j) (IsFrameOn.trans hb i j)) :
    Nonempty ((Scheme.Modules.pullback π).obj L₁ ≅ (Scheme.Modules.pullback π).obj L₂) := by
  have hA : ∀ k, IsFrameOn (Modules.pullbackLocalSection π (a k)) (π ⁻¹ᵁ U k) :=
    fun k => (ha k).pullbackLocalSection π
  have hB : ∀ k, IsFrameOn (v k • Modules.pullbackLocalSection π (b k)) (π ⁻¹ᵁ U k) :=
    fun k => ((hb k).pullbackLocalSection π).unit_smul (hv k)
  obtain ⟨e, -⟩ := exists_iso_app_eq_of_iSup_eq_top_of_forall_smul_eq (fun k => π ⁻¹ᵁ U k)
    (π.iSup_preimage_eq_top hU) _ _ hA hB (fun i j _ g hg => by
      have hg' : g = π.appInf (U i) (U j) (IsFrameOn.trans ha i j) :=
        (hA i).smul_left_cancel' inf_le_left inf_le_left
          (hg.trans (IsFrameOn.app_trans_smul_pullbackLocalSection π ha i j).symm)
      rw [hg', Scheme.Modules.map_smul, Scheme.Modules.map_smul, smul_smul, hcoc i j, mul_smul,
        IsFrameOn.app_trans_smul_pullbackLocalSection π hb i j])
  exact ⟨e⟩

namespace IsInvertible p2m_export "AlgebraicGeometry.Scheme.Modules.IsInvertible" "pullback exists_trivialization" end IsInvertible
namespace IsInvertible
p2m_open_scoped "AlgebraicGeometry.Scheme.Modules.IsInvertible" in

private lemma _root_.AlgebraicGeometry.Scheme.Modules.IsInvertible.exists_fin_affine_cover_isFrameOn₂ [CompactSpace X] {L₁ L₂ : X.Modules}
    (h₁ : IsInvertible L₁) (h₂ : IsInvertible L₂) :
    ∃ (n : ℕ) (U : Fin n → X.Opens), (∀ k, IsAffineOpen (U k)) ∧ ⨆ k, U k = ⊤ ∧
      ∃ (a : ∀ k, Γ(L₁, U k)) (b : ∀ k, Γ(L₂, U k)),
        (∀ k, IsFrameOn (a k) (U k)) ∧ (∀ k, IsFrameOn (b k) (U k)) := by
  classical
  have key : ∀ x : X, ∃ (W : X.Opens), IsAffineOpen W ∧ x ∈ W ∧
      (∃ s : Γ(L₁, W), IsFrameOn s W) ∧ ∃ s : Γ(L₂, W), IsFrameOn s W := by
    intro x
    obtain ⟨V₁, hx₁, ⟨e₁⟩⟩ := h₁.exists_trivialization x
    obtain ⟨V₂, hx₂, ⟨e₂⟩⟩ := h₂.exists_trivialization x
    obtain ⟨s₁, hs₁⟩ := exists_isFrameOn_of_pullback_iso_unit V₁ e₁
    obtain ⟨s₂, hs₂⟩ := exists_isFrameOn_of_pullback_iso_unit V₂ e₂
    obtain ⟨_, ⟨W, hW, rfl⟩, hxW, hWV⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
      (show x ∈ ((V₁ ⊓ V₂ : X.Opens) : Set X) from ⟨hx₁, hx₂⟩) (V₁ ⊓ V₂).isOpen
    have h1 : W ≤ V₁ := fun y hy => (hWV hy).1
    have h2 : W ≤ V₂ := fun y hy => (hWV hy).2
    exact ⟨W, hW, hxW, ⟨L₁.presheaf.map (homOfLE h1).op s₁, (hs₁.map _).mono h1⟩,
      ⟨L₂.presheaf.map (homOfLE h2).op s₂, (hs₂.map _).mono h2⟩⟩
  choose W hWaff hxW hfr₁ hfr₂ using key
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x => (W x : Set X)) (fun x => (W x).isOpen)
    (fun x _ => Set.mem_iUnion.2 ⟨x, hxW x⟩)
  refine ⟨t.card, fun k => W (t.equivFin.symm k), fun k => hWaff _, ?_, fun k => (hfr₁ _).choose,
    fun k => (hfr₂ _).choose, fun k => (hfr₁ _).choose_spec, fun k => (hfr₂ _).choose_spec⟩
  refine top_le_iff.mp fun x _ => ?_
  obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ x))
  exact Opens.mem_iSup.2 ⟨t.equivFin ⟨y, hy⟩, by simpa using hxy⟩

end IsInvertible
p2m_export "AlgebraicGeometry.Scheme.Modules" "IsInvertible.exists_fin_affine_cover_isFrameOn₂"
end AlgebraicGeometry.Scheme.Modules

namespace LimitIso

p2m_open "AlgebraicGeometry.Scheme.Modules FermatProofs.S_AlgebraicGeometry_Scheme_Modules_exists_nonempty_iso_pullback_away_of_nonempty_iso_pullback_atPrime.AlgebraicGeometry.Scheme.Modules"

section BaseFun

variable {R : Type u} [CommRing R] {B : Scheme.{u}} (q : B ⟶ Spec (.of R))

def baseFun (V : B.Opens) : R →+* Γ(B, V) :=
  ((Scheme.ΓSpecIso (.of R)).inv ≫ q.appTop ≫ B.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op).hom

lemma baseFun_apply (V : B.Opens) (r : R) :
    baseFun q V r = B.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op (q.appTop ((Scheme.ΓSpecIso (.of R)).inv r)) :=
  rfl

lemma map_baseFun {V W : B.Opens} (h : W ≤ V) (r : R) :
    B.presheaf.map (homOfLE h).op (baseFun q V r) = baseFun q W r := by
  rw [baseFun_apply, baseFun_apply, ← CategoryTheory.comp_apply, ← Functor.map_comp]
  rfl

lemma app_baseFun {B' : Scheme.{u}} (p : B' ⟶ B) (V : B.Opens) (r : R) :
    p.app V (baseFun q V r) = baseFun (p ≫ q) (p ⁻¹ᵁ V) r := by
  rw [baseFun_apply, baseFun_apply, Scheme.Hom.comp_appTop, CategoryTheory.comp_apply]
  have h2 := congrArg (fun k => (ConcreteCategory.hom k) (q.appTop ((Scheme.ΓSpecIso (.of R)).inv r)))
    (p.naturality (homOfLE (le_top : V ≤ ⊤)).op)
  simp only [CategoryTheory.comp_apply] at h2
  rw [h2]
  rfl

lemma isUnit_baseFun {T : Type u} [CommRing T] [Algebra R T]
    (s : B ⟶ Spec (.of T)) (hs : s ≫ Spec.map (CommRingCat.ofHom (algebraMap R T)) = q) (W : B.Opens)
    (r : R) (hr : IsUnit (algebraMap R T r)) : IsUnit (baseFun q W r) := by
  subst hs
  rw [baseFun_apply, Scheme.Hom.comp_appTop, CategoryTheory.comp_apply]
  have h2 := congrArg (fun k => (ConcreteCategory.hom k) r)
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap R T)))
  simp only [CategoryTheory.comp_apply] at h2
  rw [← h2]
  exact ((hr.map _).map _).map _

end BaseFun

section IsStrongBaseChange

variable {R : Type u} [CommRing R] (M : Submonoid R) (T : Type u) [CommRing T] [Algebra R T] [IsLocalization M T]
  {B : Scheme.{u}} (q : B ⟶ Spec (.of R))

abbrev BC : Scheme.{u} := pullback q (Spec.map (CommRingCat.ofHom (algebraMap R T)))

abbrev pr : BC T q ⟶ B := pullback.fst q (Spec.map (CommRingCat.ofHom (algebraMap R T)))

theorem isLocalization_sections (V : B.Opens) (hV : IsAffineOpen V) :
    letI := ((pr T q).app V).hom.toAlgebra
    IsLocalization (M.map (baseFun q V : R →* Γ(B, V))) Γ(BC T q, pr T q ⁻¹ᵁ V) :=
  AlgebraicGeometry.isLocalization_map_app_pullback_fst_preimage_of_isAffineOpen M T q V hV

lemma isUnit_baseFun_baseChangeProjection (W : (BC T q).Opens) (m : M) : IsUnit (baseFun (pr T q ≫ q) W m) :=
  isUnit_baseFun (pr T q ≫ q) (pullback.snd _ _) pullback.condition.symm W m (IsLocalization.map_units T m)

lemma baseChange_sections_exists_mul_baseFun_eq_app (V : B.Opens) (hV : IsAffineOpen V) (x : Γ(BC T q, pr T q ⁻¹ᵁ V)) :
    ∃ (y : Γ(B, V)) (m : M), x * baseFun (pr T q ≫ q) (pr T q ⁻¹ᵁ V) m = (pr T q).app V y := by
  letI := ((pr T q).app V).hom.toAlgebra
  haveI := isLocalization_sections M T q V hV
  obtain ⟨⟨y, ⟨_, ⟨m, hm, rfl⟩⟩⟩, h⟩ := IsLocalization.surj (M.map (baseFun q V : R →* Γ(B, V))) x
  refine ⟨y, ⟨m, hm⟩, ?_⟩
  rw [← app_baseFun]
  exact h

lemma baseChange_sections_exists_mul_eq_of_app_eq (V : B.Opens) (hV : IsAffineOpen V) (y y' : Γ(B, V))
    (h : (pr T q).app V y = (pr T q).app V y') :
    ∃ m : M, baseFun q V m * y = baseFun q V m * y' := by
  letI := ((pr T q).app V).hom.toAlgebra
  haveI := isLocalization_sections M T q V hV
  obtain ⟨⟨_, ⟨m, hm, rfl⟩⟩, hc⟩ := (IsLocalization.eq_iff_exists (M.map (baseFun q V : R →* Γ(B, V))) _).1 h
  exact ⟨⟨m, hm⟩, hc⟩

lemma exists_of_eq_of_isCompact [QuasiSeparatedSpace B] (W : B.Opens) (hW : IsCompact (W : Set B))
    (y y' : Γ(B, W)) (h : (pr T q).app W y = (pr T q).app W y') :
    ∃ m : M, baseFun q W m * y = baseFun q W m * y' := by
  classical
  obtain ⟨S, hSfin, hWS⟩ := (isCompact_iff_finite_and_eq_biUnion_affineOpens (U := W)).1 hW
  haveI : Fintype S := hSfin.fintype
  have hle : ∀ V : S, ((V : B.affineOpens) : B.Opens) ≤ W := fun V => by
    rw [hWS]; exact le_iSup₂ (f := fun (i : B.affineOpens) (_ : i ∈ S) => (i : B.Opens)) V.1 V.2
  have key : ∀ V : S, ∃ m : M,
      baseFun q V m * B.presheaf.map (homOfLE (hle V)).op y = baseFun q V m * B.presheaf.map (homOfLE (hle V)).op y' := by
    intro V
    apply baseChange_sections_exists_mul_eq_of_app_eq M T q _ V.1.2
    have nat := fun z => congrArg (fun k => (ConcreteCategory.hom k) z) ((pr T q).naturality (homOfLE (hle V)).op)
    simp only [CategoryTheory.comp_apply] at nat
    rw [nat, nat, h]
  choose m hm using key
  refine ⟨∏ V : S, m V, ?_⟩
  apply TopCat.Sheaf.eq_of_locally_eq' B.sheaf (fun V : S => ((V : B.affineOpens) : B.Opens)) W
    (fun V => homOfLE (hle V))
  · rw [hWS]; exact iSup₂_le fun V hV => le_iSup (fun V : S => ((V : B.affineOpens) : B.Opens)) ⟨V, hV⟩
  · intro V
    change B.presheaf.map (homOfLE (hle V)).op (baseFun q W ↑(∏ V : S, m V) * y) =
      B.presheaf.map (homOfLE (hle V)).op (baseFun q W ↑(∏ V : S, m V) * y')
    rw [map_mul, map_mul, map_baseFun, ← Finset.mul_prod_erase Finset.univ m (Finset.mem_univ V),
      Submonoid.coe_mul, map_mul, mul_comm (baseFun q _ _) _, mul_assoc, mul_assoc, hm V]

end IsStrongBaseChange

section Spread

variable {R : Type u} [CommRing R] (M : Submonoid R) (T : Type u) [CommRing T] [Algebra R T] [IsLocalization M T]
  {B : Scheme.{u}} (q : B ⟶ Spec (.of R))

lemma spread [QuasiSeparatedSpace B] {ι : Type} [Finite ι] {U : ι → B.Opens} (hUaff : ∀ k, IsAffineOpen (U k))
    (t₁ t₂ : ∀ i j : ι, Γ(B, U i ⊓ U j))
    (u : ∀ k, Γ(BC T q, pr T q ⁻¹ᵁ U k)) (hu : ∀ k, IsUnit (u k))
    (hcoc : ∀ i j, (pr T q).appInf (U i) (U j) (t₁ i j) *
          (BC T q).presheaf.map (homOfLE (inf_le_left : pr T q ⁻¹ᵁ U i ⊓ pr T q ⁻¹ᵁ U j ≤ _)).op (u i) =
        (BC T q).presheaf.map (homOfLE (inf_le_right : pr T q ⁻¹ᵁ U i ⊓ pr T q ⁻¹ᵁ U j ≤ _)).op (u j) *
          (pr T q).appInf (U i) (U j) (t₂ i j)) :
    ∃ m ∈ M, ∀ (T' : Type u) [CommRing T'] [Algebra R T'], IsUnit (algebraMap R T' m) →
      ∃ v : ∀ k, Γ(BC T' q, pr T' q ⁻¹ᵁ U k), (∀ k, IsUnit (v k)) ∧
        ∀ i j, (pr T' q).appInf (U i) (U j) (t₁ i j) *
            (BC T' q).presheaf.map (homOfLE (inf_le_left : pr T' q ⁻¹ᵁ U i ⊓ pr T' q ⁻¹ᵁ U j ≤ _)).op (v i) =
          (BC T' q).presheaf.map (homOfLE (inf_le_right : pr T' q ⁻¹ᵁ U i ⊓ pr T' q ⁻¹ᵁ U j ≤ _)).op (v j) *
            (pr T' q).appInf (U i) (U j) (t₂ i j) := by
  classical
  haveI := Fintype.ofFinite ι

  have hsurj := fun k => baseChange_sections_exists_mul_baseFun_eq_app M T q (U k) (hUaff k) (u k)
  choose y m hy using hsurj
  have hsurj' := fun k => baseChange_sections_exists_mul_baseFun_eq_app M T q (U k) (hUaff k) (↑(hu k).unit⁻¹ : Γ(BC T q, (pr T q) ⁻¹ᵁ U k))
  choose y' m' hy' using hsurj'
  have hyy : ∀ k, (pr T q).app (U k) (y k * y' k) = (pr T q).app (U k) (baseFun q (U k) ((m k * m' k : M) : R)) := by
    intro k
    rw [map_mul, ← hy, ← hy', app_baseFun, Submonoid.coe_mul, map_mul]
    calc u k * baseFun ((pr T q) ≫ q) ((pr T q) ⁻¹ᵁ U k) (m k) * (↑(hu k).unit⁻¹ * baseFun ((pr T q) ≫ q) ((pr T q) ⁻¹ᵁ U k) (m' k))
        = (u k * ↑(hu k).unit⁻¹) * (baseFun ((pr T q) ≫ q) ((pr T q) ⁻¹ᵁ U k) (m k) * baseFun ((pr T q) ≫ q) ((pr T q) ⁻¹ᵁ U k) (m' k)) := by
          ring
      _ = baseFun ((pr T q) ≫ q) ((pr T q) ⁻¹ᵁ U k) (m k) * baseFun ((pr T q) ≫ q) ((pr T q) ⁻¹ᵁ U k) (m' k) := by
          rw [(hu k).mul_val_inv, one_mul]
  have hm'' := fun k => baseChange_sections_exists_mul_eq_of_app_eq M T q (U k) (hUaff k) _ _ (hyy k)
  choose m'' hm'' using hm''

  have hF : ∀ i j, (pr T q).appInf (U i) (U j)
        (t₁ i j * B.presheaf.map (homOfLE inf_le_left).op (y i) * baseFun q _ (m j)) =
      (pr T q).appInf (U i) (U j)
        (B.presheaf.map (homOfLE inf_le_right).op (y j) * t₂ i j * baseFun q _ (m i)) := by
    intro i j
    have hc := hcoc i j
    have nb : ∀ r : R, (pr T q).appInf (U i) (U j) (baseFun q (U i ⊓ U j) r) =
        baseFun ((pr T q) ≫ q) ((pr T q) ⁻¹ᵁ U i ⊓ (pr T q) ⁻¹ᵁ U j) r := fun r => app_baseFun q (pr T q) (U i ⊓ U j) r
    have ri : (BC T q).presheaf.map (homOfLE (inf_le_left : (pr T q) ⁻¹ᵁ U i ⊓ (pr T q) ⁻¹ᵁ U j ≤ (pr T q) ⁻¹ᵁ U i)).op ((pr T q).app (U i) (y i)) =
        (BC T q).presheaf.map (homOfLE inf_le_left).op (u i) * baseFun ((pr T q) ≫ q) ((pr T q) ⁻¹ᵁ U i ⊓ (pr T q) ⁻¹ᵁ U j) (m i) := by
      rw [← hy, map_mul, map_baseFun]
    have rj : (BC T q).presheaf.map (homOfLE (inf_le_right : (pr T q) ⁻¹ᵁ U i ⊓ (pr T q) ⁻¹ᵁ U j ≤ (pr T q) ⁻¹ᵁ U j)).op ((pr T q).app (U j) (y j)) =
        (BC T q).presheaf.map (homOfLE inf_le_right).op (u j) * baseFun ((pr T q) ≫ q) ((pr T q) ⁻¹ᵁ U i ⊓ (pr T q) ⁻¹ᵁ U j) (m j) := by
      rw [← hy, map_mul, map_baseFun]
    simp only [map_mul]
    rw [Scheme.Hom.appInf_map_left, Scheme.Hom.appInf_map_right, nb, nb, ri, rj]
    linear_combination (baseFun ((pr T q) ≫ q) ((pr T q) ⁻¹ᵁ U i ⊓ (pr T q) ⁻¹ᵁ U j) (m i) *
      baseFun ((pr T q) ≫ q) ((pr T q) ⁻¹ᵁ U i ⊓ (pr T q) ⁻¹ᵁ U j) (m j)) * hc
  have hWc : ∀ i j, IsCompact ((U i ⊓ U j : B.Opens) : Set B) := fun i j =>
    QuasiSeparatedSpace.inter_isCompact _ _ (U i).isOpen (hUaff i).isCompact (U j).isOpen (hUaff j).isCompact
  have hmij := fun i j => exists_of_eq_of_isCompact M T q (U i ⊓ U j) (hWc i j) _ _ (hF i j)
  choose mij hmij using hmij

  let P : R := (∏ k, ((m k : R) * (m' k : R) * (m'' k : R))) * ∏ i, ∏ j, (mij i j : R)
  have hP : P ∈ M :=
    M.mul_mem (M.prod_mem fun k _ => M.mul_mem (M.mul_mem (m k).2 (m' k).2) (m'' k).2)
      (M.prod_mem fun i _ => M.prod_mem fun j _ => (mij i j).2)
  refine ⟨P, hP, ?_⟩
  intro T' _ _ hunit
  have dv : ∀ x : R, x ∣ P → IsUnit (algebraMap R T' x) := fun x hx => isUnit_of_dvd_unit (map_dvd _ hx) hunit
  have hprod : ∀ k, (m k : R) * (m' k : R) * (m'' k : R) ∣ P := fun k =>
    Dvd.dvd.mul_right (Finset.dvd_prod_of_mem (fun k => (m k : R) * (m' k : R) * (m'' k : R)) (Finset.mem_univ k)) _
  have hmU : ∀ k, IsUnit (algebraMap R T' (m k)) := fun k =>
    dv _ (dvd_trans (Dvd.dvd.mul_right (dvd_mul_right _ _) _) (hprod k))
  have hm'U : ∀ k, IsUnit (algebraMap R T' (m' k)) := fun k =>
    dv _ (dvd_trans (Dvd.dvd.mul_right (dvd_mul_left _ _) _) (hprod k))
  have hm''U : ∀ k, IsUnit (algebraMap R T' (m'' k)) := fun k =>
    dv _ (dvd_trans (dvd_mul_left _ _) (hprod k))
  have hmijU : ∀ i j, IsUnit (algebraMap R T' (mij i j)) := fun i j =>
    dv _ (Dvd.dvd.mul_left (dvd_trans (Finset.dvd_prod_of_mem (fun j => (mij i j : R)) (Finset.mem_univ j))
      (Finset.dvd_prod_of_mem (fun i => ∏ j, (mij i j : R)) (Finset.mem_univ i))) _)
  have cU : ∀ (W : (BC T' q).Opens) (r : R), IsUnit (algebraMap R T' r) → IsUnit (baseFun ((pr T' q) ≫ q) W r) :=
    fun W r hr => isUnit_baseFun _ _ pullback.condition.symm W r hr

  refine ⟨fun k => (pr T' q).app (U k) (y k) * ↑(cU ((pr T' q) ⁻¹ᵁ U k) (m k) (hmU k)).unit⁻¹, fun k => ?_, fun i j => ?_⟩
  · refine IsUnit.of_mul_eq_one ((pr T' q).app (U k) (y' k) * ↑(cU ((pr T' q) ⁻¹ᵁ U k) (m' k) (hm'U k)).unit⁻¹) ?_
    have h3 := congrArg ((pr T' q).app (U k)) (hm'' k)
    simp only [map_mul, app_baseFun, Submonoid.coe_mul] at h3
    have h4 := (cU _ (m'' k) (hm''U k)).mul_left_cancel h3
    calc (pr T' q).app (U k) (y k) * ↑(cU ((pr T' q) ⁻¹ᵁ U k) (m k) (hmU k)).unit⁻¹ *
          ((pr T' q).app (U k) (y' k) * ↑(cU ((pr T' q) ⁻¹ᵁ U k) (m' k) (hm'U k)).unit⁻¹)
        = ((pr T' q).app (U k) (y k) * (pr T' q).app (U k) (y' k)) *
          (↑(cU ((pr T' q) ⁻¹ᵁ U k) (m k) (hmU k)).unit⁻¹ * ↑(cU ((pr T' q) ⁻¹ᵁ U k) (m' k) (hm'U k)).unit⁻¹) := by ring
      _ = (baseFun ((pr T' q) ≫ q) ((pr T' q) ⁻¹ᵁ U k) (m k) * baseFun ((pr T' q) ≫ q) ((pr T' q) ⁻¹ᵁ U k) (m' k)) *
          (↑(cU ((pr T' q) ⁻¹ᵁ U k) (m k) (hmU k)).unit⁻¹ * ↑(cU ((pr T' q) ⁻¹ᵁ U k) (m' k) (hm'U k)).unit⁻¹) := by rw [h4]
      _ = (baseFun ((pr T' q) ≫ q) ((pr T' q) ⁻¹ᵁ U k) (m k) * ↑(cU ((pr T' q) ⁻¹ᵁ U k) (m k) (hmU k)).unit⁻¹) *
          (baseFun ((pr T' q) ≫ q) ((pr T' q) ⁻¹ᵁ U k) (m' k) * ↑(cU ((pr T' q) ⁻¹ᵁ U k) (m' k) (hm'U k)).unit⁻¹) := by ring
      _ = 1 := by rw [IsUnit.mul_val_inv, IsUnit.mul_val_inv, one_mul]
  ·
    have h5 := congrArg ((pr T' q).appInf (U i) (U j)) (hmij i j)
    have nb' : ∀ r : R, (pr T' q).appInf (U i) (U j) (baseFun q (U i ⊓ U j) r) =
        baseFun ((pr T' q) ≫ q) ((pr T' q) ⁻¹ᵁ U i ⊓ (pr T' q) ⁻¹ᵁ U j) r := fun r => app_baseFun q (pr T' q) (U i ⊓ U j) r
    simp only [map_mul, nb', Scheme.Hom.appInf_map_left, Scheme.Hom.appInf_map_right] at h5
    have h6 := (cU _ (mij i j) (hmijU i j)).mul_left_cancel h5

    have vi : (BC T' q).presheaf.map (homOfLE (inf_le_left : (pr T' q) ⁻¹ᵁ U i ⊓ (pr T' q) ⁻¹ᵁ U j ≤ (pr T' q) ⁻¹ᵁ U i)).op
          ((pr T' q).app (U i) (y i) * ↑(cU ((pr T' q) ⁻¹ᵁ U i) (m i) (hmU i)).unit⁻¹) *
        baseFun ((pr T' q) ≫ q) ((pr T' q) ⁻¹ᵁ U i ⊓ (pr T' q) ⁻¹ᵁ U j) (m i) =
        (BC T' q).presheaf.map (homOfLE inf_le_left).op ((pr T' q).app (U i) (y i)) := by
      rw [← map_baseFun ((pr T' q) ≫ q) (inf_le_left : (pr T' q) ⁻¹ᵁ U i ⊓ (pr T' q) ⁻¹ᵁ U j ≤ (pr T' q) ⁻¹ᵁ U i), ← map_mul,
        mul_assoc, IsUnit.val_inv_mul, mul_one]
    have vj : (BC T' q).presheaf.map (homOfLE (inf_le_right : (pr T' q) ⁻¹ᵁ U i ⊓ (pr T' q) ⁻¹ᵁ U j ≤ (pr T' q) ⁻¹ᵁ U j)).op
          ((pr T' q).app (U j) (y j) * ↑(cU ((pr T' q) ⁻¹ᵁ U j) (m j) (hmU j)).unit⁻¹) *
        baseFun ((pr T' q) ≫ q) ((pr T' q) ⁻¹ᵁ U i ⊓ (pr T' q) ⁻¹ᵁ U j) (m j) =
        (BC T' q).presheaf.map (homOfLE inf_le_right).op ((pr T' q).app (U j) (y j)) := by
      rw [← map_baseFun ((pr T' q) ≫ q) (inf_le_right : (pr T' q) ⁻¹ᵁ U i ⊓ (pr T' q) ⁻¹ᵁ U j ≤ (pr T' q) ⁻¹ᵁ U j), ← map_mul,
        mul_assoc, IsUnit.val_inv_mul, mul_one]
    have hcc : IsUnit (baseFun ((pr T' q) ≫ q) ((pr T' q) ⁻¹ᵁ U i ⊓ (pr T' q) ⁻¹ᵁ U j) (m i) *
        baseFun ((pr T' q) ≫ q) ((pr T' q) ⁻¹ᵁ U i ⊓ (pr T' q) ⁻¹ᵁ U j) (m j)) := (cU _ _ (hmU i)).mul (cU _ _ (hmU j))
    refine hcc.mul_right_cancel ?_
    linear_combination (baseFun ((pr T' q) ≫ q) ((pr T' q) ⁻¹ᵁ U i ⊓ (pr T' q) ⁻¹ᵁ U j) (m j) *
        (pr T' q).appInf (U i) (U j) (t₁ i j)) * vi -
      (baseFun ((pr T' q) ≫ q) ((pr T' q) ⁻¹ᵁ U i ⊓ (pr T' q) ⁻¹ᵁ U j) (m i) * (pr T' q).appInf (U i) (U j) (t₂ i j)) * vj + h6

end Spread

theorem core {R : Type u} [CommRing R] {B : Scheme.{u}} (q : B ⟶ Spec (.of R))
    [CompactSpace B] [QuasiSeparatedSpace B]
    (M : Submonoid R) (T : Type u) [CommRing T] [Algebra R T] [IsLocalization M T]
    (L₁ L₂ : B.Modules) (h₁ : IsInvertible L₁) (h₂ : IsInvertible L₂)
    (e : (Scheme.Modules.pullback (pr T q)).obj L₁ ≅ (Scheme.Modules.pullback (pr T q)).obj L₂) :
    ∃ m ∈ M, ∀ (T' : Type u) [CommRing T'] [Algebra R T'], IsUnit (algebraMap R T' m) →
      Nonempty ((Scheme.Modules.pullback (pr T' q)).obj L₁ ≅ (Scheme.Modules.pullback (pr T' q)).obj L₂) := by
  obtain ⟨n, U, hUaff, hUcov, a, b, ha, hb⟩ := h₁.exists_fin_affine_cover_isFrameOn₂ h₂
  obtain ⟨u, hu, hcoc⟩ := exists_units_of_iso (pr T q) ha hb e
  obtain ⟨m, hm, H⟩ := spread M T q hUaff (IsFrameOn.trans ha) (IsFrameOn.trans hb) u hu hcoc
  refine ⟨m, hm, fun T' _ _ hmT' => ?_⟩
  obtain ⟨v, hv, hvcoc⟩ := H T' hmT'

  refine nonempty_iso_of_units (pr T' q) (ι := ULift.{u} (Fin n)) (U := fun k => U k.down) ?_
    (a := fun k => a k.down) (b := fun k => b k.down) (fun k => ha k.down) (fun k => hb k.down)
    (fun k => v k.down) (fun k => hv k.down) (fun i j => hvcoc i.down j.down)
  rw [← hUcov, iSup_ulift]

lemma nonempty_iso_pullback_of_fac {X Y Z : Scheme.{u}} (h : X ⟶ Y) (π : Y ⟶ Z) (p : X ⟶ Z) (hp : h ≫ π = p)
    (L₁ L₂ : Z.Modules)
    (e : Nonempty ((Scheme.Modules.pullback π).obj L₁ ≅ (Scheme.Modules.pullback π).obj L₂)) :
    Nonempty ((Scheme.Modules.pullback p).obj L₁ ≅ (Scheme.Modules.pullback p).obj L₂) := by
  obtain ⟨e⟩ := e
  exact ⟨((Scheme.Modules.pullbackComp h π).app L₁ ≪≫ (Scheme.Modules.pullbackCongr hp).app L₁).symm ≪≫
    (Scheme.Modules.pullback h).mapIso e ≪≫
    ((Scheme.Modules.pullbackComp h π).app L₂ ≪≫ (Scheme.Modules.pullbackCongr hp).app L₂)⟩

end LimitIso

theorem solution
    {S : Type u} [CommRing S] {A : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of S))
    [QuasiCompact f] [QuasiSeparated f]
    (𝔭 : Ideal S) [𝔭.IsPrime] (r₀ : S) (hr₀ : r₀ ∉ 𝔭)
    (ψ : Localization.Away r₀ →+* Localization.AtPrime 𝔭)
    (hψ : ψ.comp (algebraMap S (Localization.Away r₀)) = algebraMap S (Localization.AtPrime 𝔭))
    (𝓛₁ 𝓛₂ : (Limits.pullback f (Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away r₀))))).Modules)
    (h₁ : Scheme.Modules.IsInvertible 𝓛₁) (h₂ : Scheme.Modules.IsInvertible 𝓛₂)
    (hiso : Nonempty
      ((Scheme.Modules.pullback
          (Limits.pullback.lift
            (Limits.pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap S (Localization.AtPrime 𝔭)))))
            (Limits.pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap S (Localization.AtPrime 𝔭)))) ≫
              Spec.map (CommRingCat.ofHom ψ))
            (by rw [Limits.pullback.condition, Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hψ]) :
            Limits.pullback f (Spec.map (CommRingCat.ofHom (algebraMap S (Localization.AtPrime 𝔭)))) ⟶
              Limits.pullback f (Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away r₀)))))).obj 𝓛₁ ≅
       (Scheme.Modules.pullback
          (Limits.pullback.lift
            (Limits.pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap S (Localization.AtPrime 𝔭)))))
            (Limits.pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap S (Localization.AtPrime 𝔭)))) ≫
              Spec.map (CommRingCat.ofHom ψ))
            (by rw [Limits.pullback.condition, Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hψ]))).obj 𝓛₂)) :
    ∃ (r : S) (_ : r ∉ 𝔭) (ψr : Localization.Away r₀ →+* Localization.Away r)
      (hψr : ψr.comp (algebraMap S (Localization.Away r₀)) = algebraMap S (Localization.Away r)),
      Nonempty
        ((Scheme.Modules.pullback
            (Limits.pullback.lift
              (Limits.pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away r)))))
              (Limits.pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away r)))) ≫
                Spec.map (CommRingCat.ofHom ψr))
              (by rw [Limits.pullback.condition, Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hψr]) :
              Limits.pullback f (Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away r)))) ⟶
                Limits.pullback f (Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away r₀)))))).obj 𝓛₁ ≅
         (Scheme.Modules.pullback
            (Limits.pullback.lift
              (Limits.pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away r)))))
              (Limits.pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away r)))) ≫
                Spec.map (CommRingCat.ofHom ψr))
              (by rw [Limits.pullback.condition, Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hψr]))).obj 𝓛₂) := by
  classical

  haveI : CompactSpace ↥(Spec (CommRingCat.of (Localization.Away r₀))) :=
    (inferInstance : CompactSpace (PrimeSpectrum (Localization.Away r₀)))
  haveI : CompactSpace
      ↑(Limits.pullback f (Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away r₀))))) :=
    QuasiCompact.compactSpace_of_compactSpace
      (Limits.pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away r₀)))))
  haveI : QuasiSeparatedSpace
      ↑(Limits.pullback f (Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away r₀))))) :=
    (quasiSeparated_iff_quasiSeparatedSpace
      (Limits.pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away r₀)))))).mp inferInstance

  letI algRT : Algebra (Localization.Away r₀) (Localization.AtPrime 𝔭) := ψ.toAlgebra
  haveI : IsScalarTower S (Localization.Away r₀) (Localization.AtPrime 𝔭) :=
    IsScalarTower.of_algebraMap_eq (fun x => (congrArg (fun g : S →+* Localization.AtPrime 𝔭 => g x) hψ).symm)
  haveI hM : IsLocalization ((𝔭.primeCompl).map (algebraMap S (Localization.Away r₀))) (Localization.AtPrime 𝔭) :=
    IsLocalization.isLocalization_of_submonoid_le (Localization.Away r₀) (Localization.AtPrime 𝔭)
      (Submonoid.powers r₀) 𝔭.primeCompl (Submonoid.powers_le.2 (show r₀ ∈ 𝔭.primeCompl from hr₀))

  let hcmp : LimitIso.BC (Localization.AtPrime 𝔭)
        (Limits.pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away r₀))))) ⟶
      Limits.pullback f (Spec.map (CommRingCat.ofHom (algebraMap S (Localization.AtPrime 𝔭)))) :=
    Limits.pullback.lift
      (LimitIso.pr (Localization.AtPrime 𝔭) (Limits.pullback.snd f _) ≫ Limits.pullback.fst f _)
      (Limits.pullback.snd _ _)
      (by
        rw [Category.assoc, Limits.pullback.condition, ← Category.assoc, Limits.pullback.condition, Category.assoc,
          ← Spec.map_comp, ← CommRingCat.ofHom_comp]
        congr 2
        exact congrArg CommRingCat.ofHom hψ)
  have hfac : hcmp ≫ Limits.pullback.lift
      (Limits.pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap S (Localization.AtPrime 𝔭)))))
      (Limits.pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap S (Localization.AtPrime 𝔭)))) ≫
        Spec.map (CommRingCat.ofHom ψ))
      (by rw [Limits.pullback.condition, Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hψ]) =
      LimitIso.pr (Localization.AtPrime 𝔭) (Limits.pullback.snd f _) := by
    apply Limits.pullback.hom_ext
    · simp only [hcmp, Category.assoc, Limits.pullback.lift_fst]
    · rw [Category.assoc, Limits.pullback.lift_snd, ← Category.assoc, Limits.pullback.lift_snd,
        Limits.pullback.condition]
  obtain ⟨e⟩ := LimitIso.nonempty_iso_pullback_of_fac hcmp _ _ hfac 𝓛₁ 𝓛₂ hiso
  obtain ⟨m, hm, H⟩ := LimitIso.core
    (Limits.pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away r₀)))))
    ((𝔭.primeCompl).map (algebraMap S (Localization.Away r₀))) (Localization.AtPrime 𝔭) 𝓛₁ 𝓛₂ h₁ h₂ e
  obtain ⟨s, hs, rfl⟩ := Submonoid.mem_map.1 hm
  have hr : r₀ * s ∉ 𝔭 := fun h => (‹𝔭.IsPrime›.mem_or_mem h).elim hr₀ hs

  have hunit₀ : IsUnit (algebraMap S (Localization.Away (r₀ * s)) r₀) :=
    IsLocalization.Away.isUnit_of_dvd (x := r₀ * s) (dvd_mul_right r₀ s)
  let ψr : Localization.Away r₀ →+* Localization.Away (r₀ * s) := IsLocalization.Away.lift r₀ hunit₀
  have hψr : ψr.comp (algebraMap S (Localization.Away r₀)) = algebraMap S (Localization.Away (r₀ * s)) :=
    IsLocalization.Away.lift_comp r₀ hunit₀
  letI algRT' : Algebra (Localization.Away r₀) (Localization.Away (r₀ * s)) := ψr.toAlgebra
  have hunit : IsUnit (algebraMap (Localization.Away r₀) (Localization.Away (r₀ * s))
      (algebraMap S (Localization.Away r₀) s)) := by
    change IsUnit (ψr (algebraMap S (Localization.Away r₀) s))
    rw [IsLocalization.Away.lift_eq]
    exact IsLocalization.Away.isUnit_of_dvd (x := r₀ * s) (dvd_mul_left s r₀)
  obtain ⟨e'⟩ := H (Localization.Away (r₀ * s)) hunit
  refine ⟨r₀ * s, hr, ψr, hψr, ?_⟩
  refine LimitIso.nonempty_iso_pullback_of_fac (Limits.pullback.lift _ (Limits.pullback.snd f _) ?_)
    (LimitIso.pr (Localization.Away (r₀ * s)) (Limits.pullback.snd f _)) _ (Limits.pullback.lift_fst _ _ _)
    𝓛₁ 𝓛₂ ⟨e'⟩
  rw [Limits.pullback.lift_snd]

end
end S_AlgebraicGeometry_Scheme_Modules_exists_nonempty_iso_pullback_away_of_nonempty_iso_pullback_atPrime
end FermatProofs
end
section
attribute [-instance] PresheafOfModules.instMonoidalClosed PresheafOfModules.InternalHom.instModuleCarrierObjOppositeCommRingCatSubtypePiFamilyMemAddSubgroupNaturalFamilies PresheafOfModules.InternalHom.instModuleCarrierObjOppositeRingCatCompCommRingCatForget₂RingHomCarrierCarrierAbPresheaf PresheafOfModules.InternalHom.instSMulCarrierObjOppositeCommRingCatSubtypePiFamilyMemAddSubgroupNaturalFamilies AlgebraicGeometry.Scheme.PresheafOfModules.symmetricCategory SheafOfModules.instFaithfulRingSheafPModToPMod SheafOfModules.symmetricCategory AlgebraicGeometry.Scheme.PresheafOfModules.monoidalCategory AlgebraicGeometry.Scheme.PresheafOfModules.monoidalClosed SheafOfModules.instFullRingSheafPModToPMod SheafOfModules.monoidalCategory AlgebraicGeometry.Scheme.Modules.symmetricCategory SheafOfModules.monoidalClosed SheafOfModules.instIsLocalizationPModRingSheafSheafifyFunctorPresheafW SheafOfModules.sheafifyFunctor_monoidal AlgebraicGeometry.Scheme.Modules.monoidalClosed AlgebraicGeometry.instMonoidalPresheafOfModulesModulesSheafify AlgebraicGeometry.Scheme.Modules.monoidalCategory SheafOfModules.isIso_ihomModelToIhom PresheafOfModules.PullbackMonoidal.pullback_monoidal PresheafOfModules.PullbackMonoidal.isIso_δ PresheafOfModules.pushforward_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_η PresheafOfModules.free_monoidal PresheafOfModules.restrictScalars_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_pullback_oplax_tensorator PresheafOfModules.pullback_oplaxMonoidal PresheafOfModules.PullbackMonoidal.instPreservesColimitsOfSizeCompOppositeCommRingCatRingCatForget₂RingHomCarrierCarrierPb PresheafOfModules.pullback_monoidal' AlgebraicGeometry.Scheme.Modules.preservesBinaryProducts_opensMap AlgebraicGeometry.Scheme.Modules.pullback_monoidal AlgebraicGeometry.Scheme.Modules.sheafify_isLocalization' AlgebraicGeometry.Scheme.Modules.preservesTerminal_opensMap AlgebraicGeometry.Scheme.Modules.pullback₀_monoidal AlgebraicGeometry.Scheme.Modules.preservesFiniteProducts_opensMap AlgebraicGeometry.Scheme.Modules.instLiftingPresheafOfModulesSheafifyPresheafWOpensCarrierCarrierCommRingCatGrothendieckTopologyObjFunctorOppositeIsSheafSheafCompPullback₀Pullback TwoChartCech.Sections.M0_moduleA TwoChartCech.Sections.M1_module TwoChartCech.Cover.A01_algebra TwoChartCech.Cover.A0_algebra
attribute [-instance] TwoChartCech.Cover.A1_commRing TwoChartCech.Cover.A1_algebra TwoChartCech.Sections.M01_module TwoChartCech.Sections.M0_addCommGroup TwoChartCech.Sections.M0_tower TwoChartCech.Sections.M01_addCommGroup TwoChartCech.Cover.A0_commRing TwoChartCech.Sections.M1_tower TwoChartCech.Sections.M01_moduleA TwoChartCech.Sections.M0_module TwoChartCech.Sections.M1_moduleA TwoChartCech.Sections.M1_addCommGroup TwoChartCech.Cover.A01_commRing TwoChartCech.Sections.M01_tower CoherentBaseChange.TwoTermComplex.C0_module CoherentBaseChange.TwoTermComplex.C0_addCommGroup CoherentBaseChange.TwoTermComplex.C1_module CoherentBaseChange.TwoTermComplex.C1_addCommGroup CoherentBaseChange.TwoTermComplex.C0_free CoherentBaseChange.TwoTermComplex.C1_finite CoherentBaseChange.TwoTermComplex.C0_finite CoherentBaseChange.TwoTermComplex.C1_free
attribute [-simp] AlgebraicGeometry.Scheme.Modules.tensorSections_zero_right AlgebraicGeometry.Scheme.Modules.map_unitSection AlgebraicGeometry.Scheme.Modules.tensorSectionsBilin_apply AlgebraicGeometry.Scheme.Modules.tensorPowSection_zero AlgebraicGeometry.Scheme.Modules.tensorSections_zero_left PresheafOfModules.InternalHom.presheaf_map_apply PresheafOfModules.InternalHom.curryFamily_app PresheafOfModules.InternalHom.add_app PresheafOfModules.InternalHom.smul_app PresheafOfModules.InternalHom.zero_app PresheafOfModules.ihomObj_map_val PresheafOfModules.ihomFunctor_map PresheafOfModules.InternalHom.restrict_app PresheafOfModules.InternalHom.postcomp_app PresheafOfModules.InternalHom.neg_app PresheafOfModules.curry'_app_val PresheafOfModules.InternalHom.presheaf_obj PresheafOfModules.ihomFunctor_obj PresheafOfModules.ihomObj_obj PresheafOfModules.InternalHom.sub_app PresheafOfModules.ihomMap_app_val SheafOfModules.tensorUnit_eq AlgebraicGeometry.Scheme.Modules.tensorUnit_eq AlgebraicGeometry.Scheme.Modules.tensorPow_zero AlgebraicGeometry.Scheme.Modules.tensorPow_succ AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_neg AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_zero AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_sub AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_add PresheafOfModules.InternalHom.IsSheafAux.appAt_toPresheafHom SheafOfModules.ihomSectionsEquivFamily_unit AlgebraicGeometry.Scheme.Modules.restrictHomEquivFamily_apply SheafOfModules.ihomEval_unit_app AlgebraicGeometry.Scheme.Modules.ihomEval_zero_right AlgebraicGeometry.Scheme.Modules.ihomEval_zero_left AlgebraicGeometry.Scheme.Modules.homOfFamily_app_apply SheafOfModules.unit_ihomSectionsEquivFamily AlgebraicGeometry.Scheme.Modules.familyOfHom_app AlgebraicGeometry.Scheme.Modules.restrictUnitIso_hom_app_apply AlgebraicGeometry.Scheme.Modules.restrictUnitIso_inv_app_apply
attribute [-simp] AlgebraicGeometry.Scheme.Modules.restrictHomOfFamily_app_apply AlgebraicGeometry.Scheme.Modules.restrictHomEquivFamily_symm_apply PresheafOfModules.freeεIso_hom_app PresheafOfModules.freeμIso_hom_app AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.sizeOf_spec AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U1 AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U0 TwoChartCech.Sections.mk.injEq TwoChartCech.Cover.mk.injEq TwoChartCech.GrothendieckComplex.mk.injEq TwoChartCech.Sections.mk.sizeOf_spec TwoChartCech.Cover.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r0_apply TwoChartCech.GrothendieckComplex.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r1_apply CoherentBaseChange.TwoTermComplex.mk.sizeOf_spec CoherentBaseChange.TwoTermComplex.mk.injEq

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

universe u

theorem AlgebraicGeometry.Scheme.Modules.exists_nonempty_iso_pullback_away_of_nonempty_iso_pullback_atPrime
    {S : Type u} [CommRing S] {A : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of S))
    [QuasiCompact f] [QuasiSeparated f]
    (𝔭 : Ideal S) [𝔭.IsPrime] (r₀ : S) (hr₀ : r₀ ∉ 𝔭)
    (ψ : Localization.Away r₀ →+* Localization.AtPrime 𝔭)
    (hψ : ψ.comp (algebraMap S (Localization.Away r₀)) = algebraMap S (Localization.AtPrime 𝔭))
    (𝓛₁ 𝓛₂ : (Limits.pullback f (Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away r₀))))).Modules)
    (h₁ : Scheme.Modules.IsInvertible 𝓛₁) (h₂ : Scheme.Modules.IsInvertible 𝓛₂)
    (hiso : Nonempty
      ((Scheme.Modules.pullback
          (Limits.pullback.lift
            (Limits.pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap S (Localization.AtPrime 𝔭)))))
            (Limits.pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap S (Localization.AtPrime 𝔭)))) ≫
              Spec.map (CommRingCat.ofHom ψ))
            (by rw [Limits.pullback.condition, Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hψ]) :
            Limits.pullback f (Spec.map (CommRingCat.ofHom (algebraMap S (Localization.AtPrime 𝔭)))) ⟶
              Limits.pullback f (Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away r₀)))))).obj 𝓛₁ ≅
       (Scheme.Modules.pullback
          (Limits.pullback.lift
            (Limits.pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap S (Localization.AtPrime 𝔭)))))
            (Limits.pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap S (Localization.AtPrime 𝔭)))) ≫
              Spec.map (CommRingCat.ofHom ψ))
            (by rw [Limits.pullback.condition, Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hψ]))).obj 𝓛₂)) :
    ∃ (r : S) (_ : r ∉ 𝔭) (ψr : Localization.Away r₀ →+* Localization.Away r)
      (hψr : ψr.comp (algebraMap S (Localization.Away r₀)) = algebraMap S (Localization.Away r)),
      Nonempty
        ((Scheme.Modules.pullback
            (Limits.pullback.lift
              (Limits.pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away r)))))
              (Limits.pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away r)))) ≫
                Spec.map (CommRingCat.ofHom ψr))
              (by rw [Limits.pullback.condition, Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hψr]) :
              Limits.pullback f (Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away r)))) ⟶
                Limits.pullback f (Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away r₀)))))).obj 𝓛₁ ≅
         (Scheme.Modules.pullback
            (Limits.pullback.lift
              (Limits.pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away r)))))
              (Limits.pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away r)))) ≫
                Spec.map (CommRingCat.ofHom ψr))
              (by rw [Limits.pullback.condition, Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hψr]))).obj 𝓛₂) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_exists_nonempty_iso_pullback_away_of_nonempty_iso_pullback_atPrime.solution
end
section
namespace FermatProofs.S_UniqueFactorizationMonoid_exists_forall_mul_eq_of_cocycle_of_injective

set_option autoImplicit false

open UniqueFactorizationMonoid

namespace UFDCocycleTrivial

variable {B : Type*} [CommRing B] [IsDomain B] [NormalizationMonoid B] [UniqueFactorizationMonoid B]
variable [DecidableEq B]

noncomputable def ν (p x : B) : ℤ := ((normalizedFactors x).count p : ℤ)

lemma ν_mul (p : B) {x y : B} (hx : x ≠ 0) (hy : y ≠ 0) :
    ν p (x * y) = ν p x + ν p y := by
  simp [ν, normalizedFactors_mul hx hy, Multiset.count_add]

lemma ν_pow (p : B) (x : B) (n : ℕ) : ν p (x ^ n) = n * ν p x := by
  simp [ν, normalizedFactors_pow, Multiset.count_nsmul]

lemma ν_eq_zero_of_not_mem {p x : B} (h : p ∉ normalizedFactors x) : ν p x = 0 := by
  simp [ν, Multiset.count_eq_zero.mpr h]

lemma ν_eq_zero_of_dvd_pow {p x c : B} {M : ℕ} (hx : x ≠ 0) (hc : c ≠ 0)
    (hdvd : x ∣ c ^ M) (hp : p ∉ normalizedFactors c) : ν p x = 0 := by
  have hle := (dvd_iff_normalizedFactors_le_normalizedFactors hx (pow_ne_zero M hc)).mp hdvd
  have := Multiset.le_iff_count.mp hle p
  rw [normalizedFactors_pow, Multiset.count_nsmul, Multiset.count_eq_zero.mpr hp, mul_zero] at this
  simp [ν, Nat.le_zero.mp this]

lemma normalizedFactors_finset_prod (S : Finset B) (g : B → B) (hg : ∀ p ∈ S, g p ≠ 0) :
    normalizedFactors (∏ p ∈ S, g p) = ∑ p ∈ S, normalizedFactors (g p) := by
  induction S using Finset.induction_on with
  | empty => simp [normalizedFactors_one]
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      normalizedFactors_mul (hg a (Finset.mem_insert_self a S))
        (Finset.prod_ne_zero_iff.mpr fun p hp => hg p (Finset.mem_insert_of_mem hp)),
      ih fun p hp => hg p (Finset.mem_insert_of_mem hp)]

lemma ν_prod_pow (s : B) (k : B → ℕ) (q : B) :
    ν q (∏ p ∈ (normalizedFactors s).toFinset, p ^ k p) =
      if q ∈ (normalizedFactors s).toFinset then (k q : ℤ) else 0 := by
  have hne : ∀ p ∈ (normalizedFactors s).toFinset, p ^ k p ≠ 0 := fun p hp =>
    pow_ne_zero _ (irreducible_of_normalized_factor p (Multiset.mem_toFinset.mp hp)).ne_zero
  have hterm : ∀ p ∈ (normalizedFactors s).toFinset,
      Multiset.count q (normalizedFactors (p ^ k p)) = if q = p then k p else 0 := by
    intro p hp
    have hp' := Multiset.mem_toFinset.mp hp
    rw [normalizedFactors_pow, Multiset.count_nsmul,
      normalizedFactors_irreducible (irreducible_of_normalized_factor p hp'),
      normalize_normalized_factor p hp', Multiset.count_singleton]
    split_ifs <;> simp
  unfold ν
  rw [normalizedFactors_finset_prod _ _ hne, Multiset.count_sum', Finset.sum_congr rfl hterm,
    Finset.sum_ite_eq]
  split_ifs <;> simp

lemma exists_mul_pow_eq {K : Type*} [Field K] (φ : B →+* K) (hφ : Function.Injective φ)
    {X Y c : B} (hX : X ≠ 0) (hY : Y ≠ 0) (hc : c ≠ 0)
    (H : ∀ p, p ∉ normalizedFactors c → ν p Y ≤ ν p X) :
    ∃ (n : ℕ) (W : B), φ X / φ Y * φ c ^ n = φ W := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = Multiset.card (normalizedFactors Y) := ⟨_, rfl⟩
  have hdvd : Y ∣ X * c ^ n := by
    rw [dvd_iff_normalizedFactors_le_normalizedFactors hY (mul_ne_zero hX (pow_ne_zero n hc)),
      normalizedFactors_mul hX (pow_ne_zero n hc), normalizedFactors_pow, Multiset.le_iff_count]
    intro p
    rw [Multiset.count_add, Multiset.count_nsmul]
    by_cases hp : p ∈ normalizedFactors c
    · calc Multiset.count p (normalizedFactors Y) ≤ n := hn ▸ Multiset.count_le_card p _
        _ ≤ n * Multiset.count p (normalizedFactors c) :=
            Nat.le_mul_of_pos_right n (Multiset.count_pos.mpr hp)
        _ ≤ _ := Nat.le_add_left _ _
    · have := H p hp
      simp only [ν, Nat.cast_le] at this
      exact this.trans (Nat.le_add_right _ _)
  obtain ⟨W, hW⟩ := hdvd
  refine ⟨n, W, ?_⟩
  have hY' : φ Y ≠ 0 := (map_ne_zero_iff φ hφ).mpr hY
  rw [div_mul_eq_mul_div, ← map_pow, ← map_mul, hW, map_mul, mul_div_cancel_left₀ _ hY']

end UFDCocycleTrivial

open UFDCocycleTrivial in
theorem solution
    {B : Type*} [CommRing B] [IsDomain B] [UniqueFactorizationMonoid B]
    {K : Type*} [Field K] (φ : B →+* K) (hφ : Function.Injective φ)
    {ι : Type*} (b : ι → B) (u : ι → ι → K)
    (hreg : ∀ i j, b i ≠ 0 → b j ≠ 0 → ∃ (n : ℕ) (x : B), u i j * φ (b i * b j) ^ n = φ x)
    (hrefl : ∀ i, b i ≠ 0 → u i i = 1)
    (hcocycle : ∀ i j k, b i ≠ 0 → b j ≠ 0 → b k ≠ 0 → u i j * u j k = u i k) :
    ∃ h : ι → K, (∀ i, b i ≠ 0 →
        h i ≠ 0 ∧ (∃ (n : ℕ) (x : B), h i * φ (b i) ^ n = φ x) ∧
          (∃ (n : ℕ) (y : B), (h i)⁻¹ * φ (b i) ^ n = φ y)) ∧
      ∀ i j, b i ≠ 0 → b j ≠ 0 → u i j * h j = h i := by
  classical
  by_cases hJ : ∃ i₀, b i₀ ≠ 0
  swap
  · exact ⟨fun _ => 1, fun i hi => absurd hi (not_exists.mp hJ i),
      fun i j hi _ => absurd hi (not_exists.mp hJ i)⟩
  obtain ⟨i₀, hs⟩ := hJ
  letI : NormalizationMonoid B := UniqueFactorizationMonoid.strongNormalizationMonoid.toNormalizationMonoid
  have hφ0 : ∀ {x : B}, x ≠ 0 → φ x ≠ 0 := fun hx => (map_ne_zero_iff φ hφ).mpr hx

  have hunit : ∀ i j, b i ≠ 0 → b j ≠ 0 → u i j * u j i = 1 := fun i j hi hj => by
    rw [hcocycle i j i hi hj hi, hrefl i hi]
  have hu0 : ∀ i j, b i ≠ 0 → b j ≠ 0 → u i j ≠ 0 := fun i j hi hj h0 => by
    have := hunit i j hi hj
    rw [h0, zero_mul] at this
    exact zero_ne_one this

  have rep : ∀ j, ∃ (n : ℕ) (x : B), b j ≠ 0 → u j i₀ * φ (b j * b i₀) ^ n = φ x := by
    intro j
    by_cases hj : b j ≠ 0
    · obtain ⟨n, x, h⟩ := hreg j i₀ hj hs
      exact ⟨n, x, fun _ => h⟩
    · exact ⟨0, 0, fun h => absurd h hj⟩
  choose N X hNX using rep

  have hXdvd : ∀ j, b j ≠ 0 → X j ≠ 0 ∧ ∃ M : ℕ, X j ∣ (b j * b i₀) ^ M := by
    intro j hj
    obtain ⟨n', x', h'⟩ := hreg i₀ j hs hj
    have key : X j * x' = (b j * b i₀) ^ (N j + n') := by
      apply hφ
      rw [map_mul, ← hNX j hj, ← h']
      simp only [map_pow, map_mul]
      linear_combination ((φ (b j) * φ (b i₀)) ^ (N j + n')) * hunit j i₀ hj hs
    refine ⟨fun h0 => ?_, N j + n', ⟨x', key.symm⟩⟩
    rw [h0, zero_mul] at key
    exact pow_ne_zero _ (mul_ne_zero hj hs) key.symm

  obtain ⟨c, hc_def⟩ : ∃ c : ι → B → ℤ, ∀ j p, c j p = ν p (X j) - N j * ν p (b j * b i₀) :=
    ⟨fun j p => ν p (X j) - N j * ν p (b j * b i₀), fun _ _ => rfl⟩

  have hc : ∀ j j' p, b j ≠ 0 → b j' ≠ 0 → p ∉ normalizedFactors (b j) →
      p ∉ normalizedFactors (b j') → c j p = c j' p := by
    intro j j' p hj hj' hpj hpj'
    obtain ⟨m, w, hw⟩ := hreg j j' hj hj'
    obtain ⟨m', w', hw'⟩ := hreg j' j hj' hj
    have hww' : w * w' = (b j * b j') ^ (m + m') := by
      apply hφ
      rw [map_mul, ← hw, ← hw']
      simp only [map_pow, map_mul]
      linear_combination ((φ (b j) * φ (b j')) ^ (m + m')) * hunit j j' hj hj'
    have hw0 : w ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hww'
      exact pow_ne_zero _ (mul_ne_zero hj hj') hww'.symm
    have hνw : ν p w = 0 := by
      refine ν_eq_zero_of_dvd_pow hw0 (mul_ne_zero hj hj') ⟨w', hww'.symm⟩ ?_
      rw [normalizedFactors_mul hj hj', Multiset.mem_add]
      exact fun h => h.elim hpj hpj'
    have hX0 := (hXdvd j hj).1
    have hX0' := (hXdvd j' hj').1
    have key : w * X j' * (b j * b i₀) ^ N j = X j * (b j * b j') ^ m * (b j' * b i₀) ^ N j' := by
      apply hφ
      simp only [map_pow, map_mul]
      rw [← hw, ← hNX j' hj', ← hNX j hj, ← hcocycle j j' i₀ hj hj' hs]
      simp only [map_pow, map_mul]
      ring
    have hν := congrArg (ν p) key
    simp only [ν_mul p (mul_ne_zero hw0 hX0') (pow_ne_zero _ (mul_ne_zero hj hs)), ν_mul p hw0 hX0',
      ν_mul p (mul_ne_zero hX0 (pow_ne_zero _ (mul_ne_zero hj hj'))) (pow_ne_zero _ (mul_ne_zero hj' hs)),
      ν_mul p hX0 (pow_ne_zero _ (mul_ne_zero hj hj')), ν_pow,
      ν_mul p hj hs, ν_mul p hj hj', ν_mul p hj' hs, hνw,
      ν_eq_zero_of_not_mem hpj, ν_eq_zero_of_not_mem hpj'] at hν
    rw [hc_def, hc_def, ν_mul p hj hs, ν_mul p hj' hs, ν_eq_zero_of_not_mem hpj,
      ν_eq_zero_of_not_mem hpj']
    linarith

  obtain ⟨e, he_def⟩ : ∃ e : B → ℤ, ∀ p, e p =
      if h : ∃ j, b j ≠ 0 ∧ p ∉ normalizedFactors (b j) then c (Classical.choose h) p else 0 :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨F₁, hF₁_def⟩ : ∃ F₁ : B,
      F₁ = ∏ p ∈ (normalizedFactors (b i₀)).toFinset, p ^ (-e p).toNat := ⟨_, rfl⟩
  obtain ⟨F₂, hF₂_def⟩ : ∃ F₂ : B,
      F₂ = ∏ p ∈ (normalizedFactors (b i₀)).toFinset, p ^ (e p).toNat := ⟨_, rfl⟩
  have hF₁0 : F₁ ≠ 0 := hF₁_def ▸ Finset.prod_ne_zero_iff.mpr fun p hp =>
    pow_ne_zero _ (irreducible_of_normalized_factor p (Multiset.mem_toFinset.mp hp)).ne_zero
  have hF₂0 : F₂ ≠ 0 := hF₂_def ▸ Finset.prod_ne_zero_iff.mpr fun p hp =>
    pow_ne_zero _ (irreducible_of_normalized_factor p (Multiset.mem_toFinset.mp hp)).ne_zero
  have hνF₁ : ∀ q, ν q F₁ =
      if q ∈ (normalizedFactors (b i₀)).toFinset then (((-e q).toNat : ℕ) : ℤ) else 0 :=
    fun q => by rw [hF₁_def]; exact ν_prod_pow (b i₀) (fun p => (-e p).toNat) q
  have hνF₂ : ∀ q, ν q F₂ =
      if q ∈ (normalizedFactors (b i₀)).toFinset then (((e q).toNat : ℕ) : ℤ) else 0 :=
    fun q => by rw [hF₂_def]; exact ν_prod_pow (b i₀) (fun p => (e p).toNat) q

  have hmain : ∀ j, b j ≠ 0 → ∀ p, p ∉ normalizedFactors (b j) →
      ν p (X j * F₁) = ν p ((b j * b i₀) ^ N j * F₂) := by
    intro j hj p hpj
    obtain ⟨hX0, M, hM⟩ := hXdvd j hj
    rw [ν_mul p hX0 hF₁0, ν_mul p (pow_ne_zero _ (mul_ne_zero hj hs)) hF₂0, ν_pow, hνF₁, hνF₂]
    by_cases hps : p ∈ normalizedFactors (b i₀)
    · have hpP : p ∈ (normalizedFactors (b i₀)).toFinset := Multiset.mem_toFinset.mpr hps
      rw [if_pos hpP, if_pos hpP]
      have hex : ∃ j, b j ≠ 0 ∧ p ∉ normalizedFactors (b j) := ⟨j, hj, hpj⟩
      have he : e p = c j p := by
        rw [he_def, dif_pos hex]
        exact hc _ _ p (Classical.choose_spec hex).1 hj (Classical.choose_spec hex).2 hpj
      have ht := (e p).toNat_sub_toNat_neg
      rw [hc_def] at he
      linarith
    · have hpP : p ∉ (normalizedFactors (b i₀)).toFinset :=
        fun h => hps (Multiset.mem_toFinset.mp h)
      rw [if_neg hpP, if_neg hpP, ν_mul p hj hs, ν_eq_zero_of_not_mem hpj,
        ν_eq_zero_of_not_mem hps]
      have hX : ν p (X j) = 0 :=
        ν_eq_zero_of_dvd_pow hX0 (mul_ne_zero hj hs) hM (by
          rw [normalizedFactors_mul hj hs, Multiset.mem_add]
          exact fun h => h.elim hpj hps)
      rw [hX]
      ring

  refine ⟨fun j => u j i₀ * (φ F₁ / φ F₂), fun j hj => ?_, fun i j hi hj => ?_⟩
  · dsimp only
    obtain ⟨hX0, -⟩ := hXdvd j hj
    have hY0 : (b j * b i₀) ^ N j * F₂ ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (mul_ne_zero hj hs)) hF₂0
    have hrepr : u j i₀ * (φ F₁ / φ F₂) = φ (X j * F₁) / φ ((b j * b i₀) ^ N j * F₂) := by
      have hu : u j i₀ = φ (X j) / φ ((b j * b i₀) ^ N j) := by
        rw [eq_div_iff (hφ0 (pow_ne_zero _ (mul_ne_zero hj hs))), ← hNX j hj, map_pow]
      rw [hu, map_mul, map_mul, div_mul_div_comm]
    refine ⟨mul_ne_zero (hu0 j i₀ hj hs) (div_ne_zero (hφ0 hF₁0) (hφ0 hF₂0)), ?_, ?_⟩
    · rw [hrepr]
      exact exists_mul_pow_eq φ hφ (mul_ne_zero hX0 hF₁0) hY0 hj
        fun p hp => (hmain j hj p hp).ge
    · rw [hrepr, inv_div]
      exact exists_mul_pow_eq φ hφ hY0 (mul_ne_zero hX0 hF₁0) hj
        fun p hp => (hmain j hj p hp).le
  · rw [← mul_assoc, hcocycle i j i₀ hi hj hs]
end S_UniqueFactorizationMonoid_exists_forall_mul_eq_of_cocycle_of_injective
end FermatProofs
end
section

set_option autoImplicit false

theorem UniqueFactorizationMonoid.exists_forall_mul_eq_of_cocycle_of_injective
    {B : Type*} [CommRing B] [IsDomain B] [UniqueFactorizationMonoid B]
    {K : Type*} [Field K] (φ : B →+* K) (hφ : Function.Injective φ)
    {ι : Type*} (b : ι → B) (u : ι → ι → K)
    (hreg : ∀ i j, b i ≠ 0 → b j ≠ 0 → ∃ (n : ℕ) (x : B), u i j * φ (b i * b j) ^ n = φ x)
    (hrefl : ∀ i, b i ≠ 0 → u i i = 1)
    (hcocycle : ∀ i j k, b i ≠ 0 → b j ≠ 0 → b k ≠ 0 → u i j * u j k = u i k) :
    ∃ h : ι → K, (∀ i, b i ≠ 0 →
        h i ≠ 0 ∧ (∃ (n : ℕ) (x : B), h i * φ (b i) ^ n = φ x) ∧
          (∃ (n : ℕ) (y : B), (h i)⁻¹ * φ (b i) ^ n = φ y)) ∧
      ∀ i j, b i ≠ 0 → b j ≠ 0 → u i j * h j = h i := by p2m_exact_reverting @_root_.FermatProofs.S_UniqueFactorizationMonoid_exists_forall_mul_eq_of_cocycle_of_injective.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_Modules_exists_glueOfCocycle_trivial_iso_tensorUnit
attribute [-instance] SheafOfModules.isIso_ihomModelToIhom
attribute [-simp] PresheafOfModules.InternalHom.IsSheafAux.appAt_toPresheafHom SheafOfModules.ihomSectionsEquivFamily_unit AlgebraicGeometry.Scheme.Modules.restrictHomEquivFamily_apply SheafOfModules.ihomEval_unit_app AlgebraicGeometry.Scheme.Modules.ihomEval_zero_right AlgebraicGeometry.Scheme.Modules.ihomEval_zero_left AlgebraicGeometry.Scheme.Modules.homOfFamily_app_apply SheafOfModules.unit_ihomSectionsEquivFamily AlgebraicGeometry.Scheme.Modules.familyOfHom_app AlgebraicGeometry.Scheme.Modules.restrictUnitIso_hom_app_apply AlgebraicGeometry.Scheme.Modules.restrictUnitIso_inv_app_apply AlgebraicGeometry.Scheme.Modules.restrictHomOfFamily_app_apply AlgebraicGeometry.Scheme.Modules.restrictHomEquivFamily_symm_apply

set_option autoImplicit false

p2m_open "CategoryTheory Opposite TopologicalSpace CategoryTheory.MonoidalCategory AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_Scheme_Modules_exists_glueOfCocycle_trivial_iso_tensorUnit.AlgebraicGeometry"

universe u

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "Scheme.Modules.Hom.comp_app Scheme.Modules.Hom Scheme Scheme.Modules.Hom.id_app Scheme.Modules Scheme.Modules.map_smul Scheme.Modules.unitSection Scheme.Modules.map_unitSection Scheme.Modules.isFrameOn_unitSection Scheme.Modules.UnitCocycle Scheme.Modules.UnitCocycle.trivial Scheme.Modules.glueOfCocycle Scheme.Modules.glueFrame Scheme.Modules.exists_iso_glueOfCocycle_app_eq_glueFrame"
namespace Scheme
p2m_export "AlgebraicGeometry.Scheme" "Hom.id_app Hom Γ Modules.Hom.comp_app Modules.Hom Modules.Hom.id_app Hom.comp_app Modules Opens Modules.map_smul Modules.unitSection Modules.map_unitSection Modules.isFrameOn_unitSection Modules.UnitCocycle Modules.UnitCocycle.trivial Modules.glueOfCocycle Modules.glueFrame Modules.exists_iso_glueOfCocycle_app_eq_glueFrame"
namespace Modules
p2m_export "AlgebraicGeometry.Scheme.Modules" "presheaf Hom.comp_app Hom Hom.id_app map_smul unitSection map_unitSection IsFrameOn isFrameOn_unitSection UnitCocycle UnitCocycle.trivial glueOfCocycle glueFrame exists_iso_glueOfCocycle_app_eq_glueFrame"
namespace GlueOfCocycleFrame
p2m_open "AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme AlgebraicGeometry"

p2m_open "AlgebraicGeometry.Scheme.Modules.GlueOfCocycle"

variable {X : Scheme.{u}} {M : X.Modules}

theorem map_smul' {A B : X.Opens} (h : B ≤ A) (r : Γ(X, A)) (m : Γ(M, A)) :
    M.presheaf.map (homOfLE h).op (r • m) = X.presheaf.map (homOfLE h).op r • M.presheaf.map (homOfLE h).op m :=
  Scheme.Modules.map_smul M _ r m

theorem map_map {A B C : X.Opens} (hBA : B ≤ A) (hCB : C ≤ B) (m : Γ(M, A)) :
    M.presheaf.map (homOfLE hCB).op (M.presheaf.map (homOfLE hBA).op m) = M.presheaf.map (homOfLE (hCB.trans hBA)).op m := by
  rw [← CategoryTheory.comp_apply, ← Functor.map_comp]; rfl

theorem map_refl {A : X.Opens} (m : Γ(M, A)) : M.presheaf.map (homOfLE (le_refl A)).op m = m := by
  rw [Subsingleton.elim (homOfLE (le_refl A)) (𝟙 A), op_id, M.presheaf.map_id]; rfl

theorem isFrameOn_unit_smul_map {A W : X.Opens} (hW : W ≤ A) {s : Γ(M, A)} (hs : IsFrameOn s A)
    (g : Γ(X, W)) (hg : IsUnit g) : IsFrameOn (g • M.presheaf.map (homOfLE hW).op s) W := by
  intro W' hW'W _
  have hg' : IsUnit (X.presheaf.map (homOfLE hW'W).op g) := hg.map _
  obtain ⟨v, hv⟩ := hg'
  have hb := hs (hW'W.trans hW) (hW'W.trans hW)
  have hcomp : (fun a : Γ(X, W') => a • M.presheaf.map (homOfLE hW'W).op (g • M.presheaf.map (homOfLE hW).op s)) =
      (fun a : Γ(X, W') => a • M.presheaf.map (homOfLE (hW'W.trans hW)).op s) ∘ (fun a => a * ↑v) := by
    funext a
    simp only [Function.comp_apply, map_smul', map_map, ← hv, smul_smul]
  rw [hcomp]
  exact hb.comp (Units.mulRight_bijective v)

end AlgebraicGeometry.Scheme.Modules.GlueOfCocycleFrame

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "Scheme.Modules.Hom.comp_app Scheme.Modules.Hom Scheme Scheme.Modules.Hom.id_app Scheme.Modules Scheme.Modules.map_smul Scheme.Modules.unitSection Scheme.Modules.map_unitSection Scheme.Modules.isFrameOn_unitSection Scheme.Modules.UnitCocycle Scheme.Modules.UnitCocycle.trivial Scheme.Modules.glueOfCocycle Scheme.Modules.glueFrame Scheme.Modules.exists_iso_glueOfCocycle_app_eq_glueFrame"
namespace Scheme
p2m_export "AlgebraicGeometry.Scheme" "Hom.id_app Hom Γ Modules.Hom.comp_app Modules.Hom Modules.Hom.id_app Hom.comp_app Modules Opens Modules.map_smul Modules.unitSection Modules.map_unitSection Modules.isFrameOn_unitSection Modules.UnitCocycle Modules.UnitCocycle.trivial Modules.glueOfCocycle Modules.glueFrame Modules.exists_iso_glueOfCocycle_app_eq_glueFrame"
namespace Modules
p2m_export "AlgebraicGeometry.Scheme.Modules" "presheaf Hom.comp_app Hom Hom.id_app map_smul unitSection map_unitSection IsFrameOn isFrameOn_unitSection UnitCocycle UnitCocycle.trivial glueOfCocycle glueFrame exists_iso_glueOfCocycle_app_eq_glueFrame"
namespace GlueOfCocycleFrame
p2m_open "AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme AlgebraicGeometry"
theorem inv_app_hom_app {X : Scheme.{u}} {M N : X.Modules} (φ : M ≅ N) (U : X.Opens) (x : Γ(M, U)) :
    φ.inv.app U (φ.hom.app U x) = x := by
  rw [← CategoryTheory.comp_apply, ← Scheme.Modules.Hom.comp_app, Iso.hom_inv_id, Scheme.Modules.Hom.id_app]
  rfl
end AlgebraicGeometry.Scheme.Modules.GlueOfCocycleFrame

open _root_.AlgebraicGeometry.Scheme.Modules _root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_exists_glueOfCocycle_trivial_iso_tensorUnit.AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme.Modules.GlueOfCocycleFrame AlgebraicGeometry.Scheme.Modules.GlueOfCocycle in
theorem solution
    {X : Scheme.{u}} {ι : Type u} {U : ι → X.Opens} (hU : ⨆ i, U i = ⊤) :
    ∃ φ : Scheme.Modules.glueOfCocycle (Scheme.Modules.UnitCocycle.trivial U) ≅ 𝟙_ X.Modules,
      ∀ i, φ.hom.app (U i) (Scheme.Modules.glueFrame (Scheme.Modules.UnitCocycle.trivial U) i) =
        Scheme.Modules.unitSection (U i) := by

  obtain ⟨φ, hφ⟩ := AlgebraicGeometry.Scheme.Modules.exists_iso_glueOfCocycle_app_eq_glueFrame hU
    (Scheme.Modules.UnitCocycle.trivial U) (M := 𝟙_ X.Modules) (fun i => Scheme.Modules.unitSection (U i))
    (fun i => Scheme.Modules.isFrameOn_unitSection (U i)) (fun i j => by
      rw [Scheme.Modules.map_unitSection, Scheme.Modules.map_unitSection]
      exact (one_smul _ _).symm)
  refine ⟨φ.symm, fun i => ?_⟩
  rw [Iso.symm_hom, ← hφ i, inv_app_hom_app]
end S_AlgebraicGeometry_Scheme_Modules_exists_glueOfCocycle_trivial_iso_tensorUnit
end FermatProofs
end
section
attribute [-instance] SheafOfModules.isIso_ihomModelToIhom
attribute [-simp] PresheafOfModules.InternalHom.IsSheafAux.appAt_toPresheafHom SheafOfModules.ihomSectionsEquivFamily_unit AlgebraicGeometry.Scheme.Modules.restrictHomEquivFamily_apply SheafOfModules.ihomEval_unit_app AlgebraicGeometry.Scheme.Modules.ihomEval_zero_right AlgebraicGeometry.Scheme.Modules.ihomEval_zero_left AlgebraicGeometry.Scheme.Modules.homOfFamily_app_apply SheafOfModules.unit_ihomSectionsEquivFamily AlgebraicGeometry.Scheme.Modules.familyOfHom_app AlgebraicGeometry.Scheme.Modules.restrictUnitIso_hom_app_apply AlgebraicGeometry.Scheme.Modules.restrictUnitIso_inv_app_apply AlgebraicGeometry.Scheme.Modules.restrictHomOfFamily_app_apply AlgebraicGeometry.Scheme.Modules.restrictHomEquivFamily_symm_apply

set_option autoImplicit false

open CategoryTheory Opposite TopologicalSpace MonoidalCategory AlgebraicGeometry

universe u

theorem AlgebraicGeometry.Scheme.Modules.exists_glueOfCocycle_trivial_iso_tensorUnit
    {X : Scheme.{u}} {ι : Type u} {U : ι → X.Opens} (hU : ⨆ i, U i = ⊤) :
    ∃ φ : Scheme.Modules.glueOfCocycle (Scheme.Modules.UnitCocycle.trivial U) ≅ 𝟙_ X.Modules,
      ∀ i, φ.hom.app (U i) (Scheme.Modules.glueFrame (Scheme.Modules.UnitCocycle.trivial U) i) =
        Scheme.Modules.unitSection (U i) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_exists_glueOfCocycle_trivial_iso_tensorUnit.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_nonempty_iso_unit_of_isOpenImmersion_of_uniqueFactorizationMonoid
attribute [-instance] SheafOfModules.isIso_ihomModelToIhom
attribute [-simp] PresheafOfModules.InternalHom.IsSheafAux.appAt_toPresheafHom SheafOfModules.ihomSectionsEquivFamily_unit AlgebraicGeometry.Scheme.Modules.restrictHomEquivFamily_apply SheafOfModules.ihomEval_unit_app AlgebraicGeometry.Scheme.Modules.ihomEval_zero_right AlgebraicGeometry.Scheme.Modules.ihomEval_zero_left AlgebraicGeometry.Scheme.Modules.homOfFamily_app_apply SheafOfModules.unit_ihomSectionsEquivFamily AlgebraicGeometry.Scheme.Modules.familyOfHom_app AlgebraicGeometry.Scheme.Modules.restrictUnitIso_hom_app_apply AlgebraicGeometry.Scheme.Modules.restrictUnitIso_inv_app_apply AlgebraicGeometry.Scheme.Modules.restrictHomOfFamily_app_apply AlgebraicGeometry.Scheme.Modules.restrictHomEquivFamily_symm_apply

set_option autoImplicit false

universe u

p2m_open "CategoryTheory AlgebraicGeometry TopologicalSpace CategoryTheory.MonoidalCategory AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme.Modules.GlueOfCocycle"

noncomputable section

namespace PicUFD

variable {B : Type u} [CommRing B] [IsDomain B] {Y : Scheme.{u}}

abbrev S (B : Type u) [CommRing B] : Scheme.{u} := Spec (CommRingCat.of B)

abbrev toΓ (b : B) : Γ(S B, ⊤) := (Scheme.ΓSpecIso (CommRingCat.of B)).inv.hom b

theorem genericPoint_mem {O : (S B).Opens} (h : (O : Set (S B)).Nonempty) : genericPoint (S B) ∈ O :=
  ((genericPoint_spec (S B)).mem_open_set_iff O.isOpen).mpr (by simpa using h)

abbrev γ (O : (S B).Opens) (h : genericPoint (S B) ∈ O) : Γ(S B, O) →+* (S B).functionField :=
  ((S B).presheaf.germ O (genericPoint (S B)) h).hom

theorem γ_injective (O : (S B).Opens) (h : genericPoint (S B) ∈ O) : Function.Injective (γ O h) :=
  germ_injective_of_isIntegral (S B) _ h

theorem γ_res {O O' : (S B).Opens} (hle : O' ≤ O) (h' : genericPoint (S B) ∈ O') (x : Γ(S B, O)) :
    γ O' h' (rO hle x) = γ O (hle h') x :=
  TopCat.Presheaf.germ_res_apply (S B).presheaf (homOfLE hle) _ h' x

abbrev ρ (g : Y ⟶ Spec (CommRingCat.of B)) [IsOpenImmersion g] (O : Y.Opens) (h : genericPoint (S B) ∈ g ''ᵁ O) : Γ(Y, O) →+* (S B).functionField :=
  (γ (g ''ᵁ O) h).comp (g.appIso O).inv.hom

theorem ρ_injective (g : Y ⟶ Spec (CommRingCat.of B)) [IsOpenImmersion g] (O : Y.Opens) (h : genericPoint (S B) ∈ g ''ᵁ O) : Function.Injective (ρ g O h) :=
  (γ_injective _ h).comp (ConcreteCategory.bijective_of_isIso (g.appIso O).inv).1

theorem ρ_res (g : Y ⟶ Spec (CommRingCat.of B)) [IsOpenImmersion g] {O O' : Y.Opens} (hle : O' ≤ O) (h' : genericPoint (S B) ∈ g ''ᵁ O') (h : genericPoint (S B) ∈ g ''ᵁ O)
    (x : Γ(Y, O)) : ρ g O' h' (rO hle x) = ρ g O h x := by
  have nat := CategoryTheory.ConcreteCategory.congr_hom (Scheme.Hom.appIso_inv_naturality g (homOfLE hle).op) x
  simp only [CategoryTheory.ConcreteCategory.comp_apply] at nat
  have nat' : (g.appIso O').inv.hom ((Y.presheaf.map (homOfLE hle).op).hom x) =
      ((S B).presheaf.map ((Scheme.Hom.opensFunctor g).op.map (homOfLE hle).op)).hom ((g.appIso O).inv.hom x) := nat
  show γ _ h' ((g.appIso O').inv.hom ((Y.presheaf.map (homOfLE hle).op).hom x)) = γ _ h ((g.appIso O).inv.hom x)
  rw [nat']
  exact TopCat.Presheaf.germ_res_apply (S B).presheaf _ _ h' _

abbrev φ (B : Type u) [CommRing B] [IsDomain B] : B →+* (S B).functionField :=
  (γ ⊤ trivial).comp (Scheme.ΓSpecIso (CommRingCat.of B)).inv.hom

theorem φ_injective : Function.Injective (φ B) :=
  (γ_injective ⊤ trivial).comp (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of B)).inv).1

theorem genericGerm_restrict_top {O : (S B).Opens} (h : genericPoint (S B) ∈ O) (a : Γ(S B, ⊤)) :
    γ O h (rO le_top a) = γ ⊤ trivial a :=
  γ_res le_top h a

theorem image_le_image_of_le (g : Y ⟶ Spec (CommRingCat.of B)) [IsOpenImmersion g] {O O' : Y.Opens} (hle : O' ≤ O) : g ''ᵁ O' ≤ g ''ᵁ O :=
  fun _ ⟨y, hy, e⟩ => ⟨y, hle hy, e⟩

theorem mem_img (g : Y ⟶ Spec (CommRingCat.of B)) [IsOpenImmersion g] {O : (S B).Opens} (hO : O ≤ Scheme.Hom.opensRange g) (hne : (O : Set (S B)).Nonempty) :
    genericPoint (S B) ∈ g ''ᵁ (g ⁻¹ᵁ O) := by
  rw [Scheme.Hom.image_preimage_eq_opensRange_inf, inf_eq_right.mpr hO]; exact genericPoint_mem hne

theorem img_preimage (g : Y ⟶ Spec (CommRingCat.of B)) [IsOpenImmersion g] {O : (S B).Opens} (hO : O ≤ Scheme.Hom.opensRange g) : g ''ᵁ (g ⁻¹ᵁ O) = O := by
  rw [Scheme.Hom.image_preimage_eq_opensRange_inf, inf_eq_right.mpr hO]

theorem map_smul' {X : Scheme.{u}} (M : X.Modules) {A' B' : X.Opens} (h : B' ≤ A') (a : Γ(X, A')) (s : Γ(M, A')) :
    M.presheaf.map (homOfLE h).op (a • s) = rO h a • M.presheaf.map (homOfLE h).op s :=
  M.val.map_smul (homOfLE h).op a s

theorem isFrameOn_smul {X : Scheme.{u}} {M : X.Modules} {A' V : X.Opens} {s : Γ(M, A')} (hs : IsFrameOn s V)
    {a : Γ(X, A')} (ha : IsUnit a) : IsFrameOn (a • s) V := by
  intro W hWU hWV
  have e1 : (fun g' : Γ(X, W) => g' • M.presheaf.map (homOfLE hWU).op (a • s)) =
      (fun g' : Γ(X, W) => g' • M.presheaf.map (homOfLE hWU).op s) ∘ (fun g' => g' * rO hWU a) := by
    funext g'; simp only [Function.comp_apply, map_smul', smul_smul]
  rw [e1]
  exact (hs hWU hWV).comp (Units.mulRight (ha.map (rO hWU)).unit).bijective

def Idx (g : Y ⟶ Spec (CommRingCat.of B)) [IsOpenImmersion g] (L : Y.Modules) : Type u :=
  {b : B // (S B).basicOpen (toΓ b) ≤ Scheme.Hom.opensRange g ∧ ((S B).basicOpen (toΓ b) : Set (S B)).Nonempty ∧
    ∃ s : Γ(L, g ⁻¹ᵁ (S B).basicOpen (toΓ b)), IsFrameOn s (g ⁻¹ᵁ (S B).basicOpen (toΓ b))}

set_option maxHeartbeats 3200000 in
theorem main [UniqueFactorizationMonoid B] (g : Y ⟶ Spec (CommRingCat.of B)) [IsOpenImmersion g] {L : Y.Modules} (hL : Scheme.Modules.IsInvertible L) :
    Nonempty (L ≅ SheafOfModules.unit Y.ringCatSheaf) := by
  classical
  let D : Idx g L → (S B).Opens := fun i => (S B).basicOpen (toΓ i.1)
  let U : Idx g L → Y.Opens := fun i => g ⁻¹ᵁ D i
  have hDr : ∀ i, D i ≤ Scheme.Hom.opensRange g := fun i => i.2.1
  have hD : ∀ i, (D i : Set (S B)).Nonempty := fun i => i.2.2.1

  have hU : ⨆ i, U i = ⊤ := by
    refine top_le_iff.mp fun y _ => ?_
    obtain ⟨O, hyO, ⟨eO⟩⟩ := hL.exists_trivialization y
    have hgy : g.base y ∈ ((g ''ᵁ O : (S B).Opens) : Set (S B)) := ⟨y, hyO, rfl⟩
    obtain ⟨_, ⟨V', ⟨f, rfl⟩, rfl⟩, hyf, hfO⟩ := (isBasis_basicOpen (S B)).exists_subset_of_mem_open hgy (g ''ᵁ O).isOpen
    let b : B := (Scheme.ΓSpecIso (CommRingCat.of B)).hom.hom f
    have hb : toΓ b = f := CategoryTheory.Iso.hom_inv_id_apply (Scheme.ΓSpecIso (CommRingCat.of B)) f
    obtain ⟨s, hs⟩ := exists_isFrameOn_of_pullback_iso_unit O eO
    have hle1 : (S B).basicOpen f ≤ Scheme.Hom.opensRange g := fun z hz => Scheme.Hom.image_le_opensRange g O (hfO hz)
    have hle2 : g ⁻¹ᵁ (S B).basicOpen f ≤ O := fun z hz => (Scheme.Hom.preimage_image_eq g O).le (hfO hz)
    let i : Idx g L := ⟨b, by rw [hb]; exact hle1, by rw [hb]; exact ⟨_, hyf⟩, by
      rw [hb]; exact ⟨L.presheaf.map (homOfLE hle2).op s, (hs.map (homOfLE hle2)).mono hle2⟩⟩
    refine Opens.mem_iSup.mpr ⟨i, ?_⟩
    show g.base y ∈ (S B).basicOpen (toΓ b)
    rw [hb]; exact hyf

  have hex : ∀ i : Idx g L, ∃ s : Γ(L, U i), IsFrameOn s (U i) := fun i => i.2.2.2
  choose e he using hex
  obtain ⟨c, hc⟩ := exists_unitCocycle_map_eq_smul_of_isFrameOn e he

  have mem1 : ∀ i, genericPoint (S B) ∈ g ''ᵁ U i := fun i => mem_img g (hDr i) (hD i)
  have hD2 : ∀ i j, ((D i ⊓ D j : (S B).Opens) : Set (S B)).Nonempty := fun i j =>
    nonempty_preirreducible_inter (D i).isOpen (D j).isOpen (hD i) (hD j)
  have mem2 : ∀ i j, genericPoint (S B) ∈ g ''ᵁ (U i ⊓ U j) := fun i j =>
    mem_img g (O := D i ⊓ D j) (inf_le_left.trans (hDr i)) (hD2 i j)
  have mem3 : ∀ i j k, genericPoint (S B) ∈ g ''ᵁ (U i ⊓ U j ⊓ U k) := fun i j k =>
    mem_img g (O := D i ⊓ D j ⊓ D k) ((inf_le_left.trans inf_le_left).trans (hDr i))
      (nonempty_preirreducible_inter (D i ⊓ D j).isOpen (D k).isOpen (hD2 i j) (hD k))

  let uK : Idx g L → Idx g L → (S B).functionField := fun i j => ρ g (U i ⊓ U j) (mem2 i j) (c.u i j)
  have hrefl : ∀ i : Idx g L, i.1 ≠ 0 → uK i i = 1 := fun i _ => by
    show ρ g (U i ⊓ U i) (mem2 i i) (c.u i i) = 1
    rw [c.refl, map_one]
  have hcoc : ∀ i j k : Idx g L, i.1 ≠ 0 → j.1 ≠ 0 → k.1 ≠ 0 → uK i j * uK j k = uK i k := fun i j k _ _ _ => by
    have h := congrArg (ρ g (U i ⊓ U j ⊓ U k) (mem3 i j k)) (c.cocycle i j k)
    rw [map_mul, ρ_res g _ (mem3 i j k) (mem2 i j), ρ_res g _ (mem3 i j k) (mem2 j k),
      ρ_res g _ (mem3 i j k) (mem2 i k)] at h
    exact h

  have γ_alg : ∀ (f : Γ(S B, ⊤)) (O : (S B).Opens) (hO : O ≤ ⊤) (h : genericPoint (S B) ∈ O),
      γ O h (rO hO f) = φ B ((Scheme.ΓSpecIso (CommRingCat.of B)).hom.hom f) := by
    intro f O hO h
    rw [γ_res]
    show _ = γ ⊤ trivial ((Scheme.ΓSpecIso (CommRingCat.of B)).inv.hom ((Scheme.ΓSpecIso (CommRingCat.of B)).hom.hom f))
    rw [CategoryTheory.Iso.hom_inv_id_apply]
  have toΓ_hom : ∀ a : Γ(S B, ⊤), toΓ ((Scheme.ΓSpecIso (CommRingCat.of B)).hom.hom a) = a := fun a =>
    CategoryTheory.Iso.hom_inv_id_apply (Scheme.ΓSpecIso (CommRingCat.of B)) a
  have hom_toΓ : ∀ b : B, (Scheme.ΓSpecIso (CommRingCat.of B)).hom.hom (toΓ b) = b := fun b =>
    CategoryTheory.Iso.inv_hom_id_apply (Scheme.ΓSpecIso (CommRingCat.of B)) b

  have hreg : ∀ i j : Idx g L, i.1 ≠ 0 → j.1 ≠ 0 →
      ∃ (n : ℕ) (x : B), uK i j * φ B (i.1 * j.1) ^ n = φ B x := by
    intro i j _ _
    let fij : Γ(S B, ⊤) := toΓ i.1 * toΓ j.1
    have hDij : (S B).basicOpen fij = D i ⊓ D j := (S B).basicOpen_mul _ _
    have himg : g ''ᵁ (U i ⊓ U j) = D i ⊓ D j := img_preimage g (O := D i ⊓ D j) (inf_le_left.trans (hDr i))
    have hle3 : (S B).basicOpen fij ≤ g ''ᵁ (U i ⊓ U j) := (hDij.trans himg.symm).le
    have memij : genericPoint (S B) ∈ (S B).basicOpen fij := hDij.symm ▸ genericPoint_mem (hD2 i j)
    let z : Γ(S B, g ''ᵁ (U i ⊓ U j)) := (g.appIso (U i ⊓ U j)).inv.hom (c.u i j)
    haveI hloc := (isAffineOpen_top (S B)).isLocalization_basicOpen fij
    obtain ⟨n, a, hna⟩ := IsLocalization.Away.surj fij (rO hle3 z)
    refine ⟨n, (Scheme.ΓSpecIso (CommRingCat.of B)).hom.hom a, ?_⟩
    have h := congrArg (γ ((S B).basicOpen fij) memij) hna
    rw [map_mul, map_pow, γ_res] at h

    have e1 : γ ((S B).basicOpen fij) memij (algebraMap Γ(S B, ⊤) Γ(S B, (S B).basicOpen fij) fij) = φ B (i.1 * j.1) := by
      show γ _ memij (rO ((S B).basicOpen_le fij) fij) = _
      rw [γ_alg, map_mul, hom_toΓ, hom_toΓ]
    have e2 : γ ((S B).basicOpen fij) memij (algebraMap Γ(S B, ⊤) Γ(S B, (S B).basicOpen fij) a) =
        φ B ((Scheme.ΓSpecIso (CommRingCat.of B)).hom.hom a) := γ_alg a _ _ memij
    rw [e1, e2] at h
    exact h

  obtain ⟨h, hh1, hh2⟩ := UniqueFactorizationMonoid.exists_forall_mul_eq_of_cocycle_of_injective
    (φ B) φ_injective (fun i : Idx g L => i.1) uK hreg hrefl hcoc
  have hne : ∀ i : Idx g L, i.1 ≠ 0 := fun i h0 => by
    obtain ⟨z, hz⟩ := hD i
    have : D i = ⊥ := by
      show (S B).basicOpen (toΓ i.1) = ⊥
      rw [h0]
      show (S B).basicOpen ((Scheme.ΓSpecIso (CommRingCat.of B)).inv.hom 0) = ⊥
      rw [map_zero]; exact (S B).basicOpen_zero ⊤
    rw [this] at hz; exact hz

  have hφb : ∀ i : Idx g L, φ B i.1 ≠ 0 := fun i => (map_ne_zero_iff (φ B) φ_injective).mpr (hne i)
  have lift : ∀ i : Idx g L, ∃ η : Γ(Y, U i), IsUnit η ∧ ρ g (U i) (mem1 i) η = h i := by
    intro i
    obtain ⟨hi0, ⟨n, x, hx⟩, ⟨m, y, hy⟩⟩ := hh1 i (hne i)
    let f : Γ(S B, ⊤) := toΓ i.1
    haveI hloc := (isAffineOpen_top (S B)).isLocalization_basicOpen f
    have memi : genericPoint (S B) ∈ D i := genericPoint_mem (hD i)
    let s : Γ(S B, D i) := IsLocalization.mk' Γ(S B, D i) (toΓ x) (⟨f ^ n, n, rfl⟩ : Submonoid.powers f)
    let t : Γ(S B, D i) := IsLocalization.mk' Γ(S B, D i) (toΓ y) (⟨f ^ m, m, rfl⟩ : Submonoid.powers f)
    have hγf : γ (D i) memi (algebraMap Γ(S B, ⊤) Γ(S B, D i) f) = φ B i.1 := by
      show γ _ memi (rO ((S B).basicOpen_le f) f) = _
      rw [γ_alg, hom_toΓ]
    have hs : γ (D i) memi s = h i := by
      have sp := congrArg (γ (D i) memi) (IsLocalization.mk'_spec' Γ(S B, D i) (toΓ x) (⟨f ^ n, n, rfl⟩ : Submonoid.powers f))
      rw [map_mul] at sp
      have e3 : γ (D i) memi (algebraMap Γ(S B, ⊤) Γ(S B, D i) (↑(⟨f ^ n, n, rfl⟩ : Submonoid.powers f))) = φ B i.1 ^ n := by
        show γ _ memi (algebraMap _ _ (f ^ n)) = _
        rw [map_pow, map_pow, hγf]
      have e4 : γ (D i) memi (algebraMap Γ(S B, ⊤) Γ(S B, D i) (toΓ x)) = φ B x := by
        show γ _ memi (rO ((S B).basicOpen_le f) (toΓ x)) = _
        rw [γ_alg, hom_toΓ]
      rw [e3, e4, ← hx, mul_comm] at sp
      exact mul_right_cancel₀ (pow_ne_zero n (hφb i)) sp
    have ht : γ (D i) memi t = (h i)⁻¹ := by
      have sp := congrArg (γ (D i) memi) (IsLocalization.mk'_spec' Γ(S B, D i) (toΓ y) (⟨f ^ m, m, rfl⟩ : Submonoid.powers f))
      rw [map_mul] at sp
      have e3 : γ (D i) memi (algebraMap Γ(S B, ⊤) Γ(S B, D i) (↑(⟨f ^ m, m, rfl⟩ : Submonoid.powers f))) = φ B i.1 ^ m := by
        show γ _ memi (algebraMap _ _ (f ^ m)) = _
        rw [map_pow, map_pow, hγf]
      have e4 : γ (D i) memi (algebraMap Γ(S B, ⊤) Γ(S B, D i) (toΓ y)) = φ B y := by
        show γ _ memi (rO ((S B).basicOpen_le f) (toΓ y)) = _
        rw [γ_alg, hom_toΓ]
      rw [e3, e4, ← hy, mul_comm] at sp
      exact mul_right_cancel₀ (pow_ne_zero m (hφb i)) sp
    have hst : s * t = 1 := γ_injective (D i) memi (by rw [map_mul, hs, ht, map_one, mul_inv_cancel₀ hi0])
    have hsu : IsUnit s := isUnit_iff_exists_inv.mpr ⟨t, hst⟩
    have himg : g ''ᵁ U i = D i := img_preimage g (hDr i)
    let η : Γ(Y, U i) := (g.appIso (U i)).hom.hom (rO himg.le s)
    refine ⟨η, (hsu.map _).map _, ?_⟩
    show γ _ (mem1 i) ((g.appIso (U i)).inv.hom ((g.appIso (U i)).hom.hom (rO himg.le s))) = h i
    rw [CategoryTheory.Iso.hom_inv_id_apply, γ_res]
    exact hs
  choose η hηu hη using lift

  have he' : ∀ i, IsFrameOn (η i • e i) (U i) := fun i => isFrameOn_smul (he i) (hηu i)
  have key : ∀ i j, rO (inf_le_right : U i ⊓ U j ≤ U j) (η j) * c.u i j = rO (inf_le_left : U i ⊓ U j ≤ U i) (η i) := by
    intro i j
    apply ρ_injective g (U i ⊓ U j) (mem2 i j)
    rw [map_mul, ρ_res g _ (mem2 i j) (mem1 j), ρ_res g _ (mem2 i j) (mem1 i), hη, hη]
    show h j * uK i j = h i
    rw [mul_comm]; exact hh2 i j (hne i) (hne j)
  have htr : ∀ i j, L.presheaf.map (homOfLE (inf_le_right : U i ⊓ U j ≤ U j)).op (η j • e j) =
      (UnitCocycle.trivial U).u i j • L.presheaf.map (homOfLE (inf_le_left : U i ⊓ U j ≤ U i)).op (η i • e i) := by
    intro i j
    show _ = (1 : Γ(Y, U i ⊓ U j)) • _
    rw [map_smul', map_smul', hc i j, smul_smul, key, one_smul]
  obtain ⟨ψ, -⟩ := exists_iso_glueOfCocycle_app_eq_glueFrame hU (UnitCocycle.trivial U) (fun i => η i • e i) he' htr
  obtain ⟨τ, -⟩ := exists_glueOfCocycle_trivial_iso_tensorUnit (X := Y) hU
  exact ⟨ψ ≪≫ τ⟩

end PicUFD

end

theorem solution
    {B : Type u} [CommRing B] [IsDomain B] [UniqueFactorizationMonoid B]
    {Y : Scheme.{u}} (g : Y ⟶ Spec (CommRingCat.of B)) [IsOpenImmersion g]
    {L : Y.Modules} (hL : Scheme.Modules.IsInvertible L) :
    Nonempty (L ≅ SheafOfModules.unit Y.ringCatSheaf) :=
  PicUFD.main g hL
end S_AlgebraicGeometry_Scheme_Modules_IsInvertible_nonempty_iso_unit_of_isOpenImmersion_of_uniqueFactorizationMonoid
end FermatProofs
end
section
attribute [-instance] PresheafOfModules.instMonoidalClosed PresheafOfModules.InternalHom.instModuleCarrierObjOppositeCommRingCatSubtypePiFamilyMemAddSubgroupNaturalFamilies PresheafOfModules.InternalHom.instModuleCarrierObjOppositeRingCatCompCommRingCatForget₂RingHomCarrierCarrierAbPresheaf PresheafOfModules.InternalHom.instSMulCarrierObjOppositeCommRingCatSubtypePiFamilyMemAddSubgroupNaturalFamilies AlgebraicGeometry.Scheme.PresheafOfModules.symmetricCategory SheafOfModules.instFaithfulRingSheafPModToPMod SheafOfModules.symmetricCategory AlgebraicGeometry.Scheme.PresheafOfModules.monoidalCategory AlgebraicGeometry.Scheme.PresheafOfModules.monoidalClosed SheafOfModules.instFullRingSheafPModToPMod SheafOfModules.monoidalCategory AlgebraicGeometry.Scheme.Modules.symmetricCategory SheafOfModules.monoidalClosed SheafOfModules.instIsLocalizationPModRingSheafSheafifyFunctorPresheafW SheafOfModules.sheafifyFunctor_monoidal AlgebraicGeometry.Scheme.Modules.monoidalClosed AlgebraicGeometry.instMonoidalPresheafOfModulesModulesSheafify AlgebraicGeometry.Scheme.Modules.monoidalCategory AlgebraicGeometry.Scheme.Modules.GlueOfCocycle.instSMulCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensSubtypeForallMinMemAddSubgroupFamilies AlgebraicGeometry.Scheme.Modules.GlueOfCocycle.instModulePreGlue AlgebraicGeometry.Scheme.Modules.GlueOfCocycle.instModuleCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensSubtypeForallMinMemAddSubgroupFamilies SheafOfModules.isIso_ihomModelToIhom
attribute [-simp] AlgebraicGeometry.Scheme.Modules.tensorSections_zero_right AlgebraicGeometry.Scheme.Modules.map_unitSection AlgebraicGeometry.Scheme.Modules.tensorSectionsBilin_apply AlgebraicGeometry.Scheme.Modules.tensorPowSection_zero AlgebraicGeometry.Scheme.Modules.tensorSections_zero_left PresheafOfModules.InternalHom.presheaf_map_apply PresheafOfModules.InternalHom.curryFamily_app PresheafOfModules.InternalHom.add_app PresheafOfModules.InternalHom.smul_app PresheafOfModules.InternalHom.zero_app PresheafOfModules.ihomObj_map_val PresheafOfModules.ihomFunctor_map PresheafOfModules.InternalHom.restrict_app PresheafOfModules.InternalHom.postcomp_app PresheafOfModules.InternalHom.neg_app PresheafOfModules.curry'_app_val PresheafOfModules.InternalHom.presheaf_obj PresheafOfModules.ihomFunctor_obj PresheafOfModules.ihomObj_obj PresheafOfModules.InternalHom.sub_app PresheafOfModules.ihomMap_app_val SheafOfModules.tensorUnit_eq AlgebraicGeometry.Scheme.Modules.tensorUnit_eq AlgebraicGeometry.Scheme.Modules.tensorPow_zero AlgebraicGeometry.Scheme.Modules.tensorPow_succ AlgebraicGeometry.Scheme.Modules.glueComponent_glueMk AlgebraicGeometry.Scheme.Modules.UnitCocycle.mk.injEq AlgebraicGeometry.Scheme.Modules.UnitCocycle.mk.sizeOf_spec PresheafOfModules.InternalHom.IsSheafAux.appAt_toPresheafHom SheafOfModules.ihomSectionsEquivFamily_unit AlgebraicGeometry.Scheme.Modules.restrictHomEquivFamily_apply SheafOfModules.ihomEval_unit_app AlgebraicGeometry.Scheme.Modules.ihomEval_zero_right AlgebraicGeometry.Scheme.Modules.ihomEval_zero_left AlgebraicGeometry.Scheme.Modules.homOfFamily_app_apply SheafOfModules.unit_ihomSectionsEquivFamily AlgebraicGeometry.Scheme.Modules.familyOfHom_app AlgebraicGeometry.Scheme.Modules.restrictUnitIso_hom_app_apply AlgebraicGeometry.Scheme.Modules.restrictUnitIso_inv_app_apply AlgebraicGeometry.Scheme.Modules.restrictHomOfFamily_app_apply
attribute [-simp] AlgebraicGeometry.Scheme.Modules.restrictHomEquivFamily_symm_apply

set_option autoImplicit false

universe u

open CategoryTheory AlgebraicGeometry

theorem AlgebraicGeometry.Scheme.Modules.IsInvertible.nonempty_iso_unit_of_isOpenImmersion_of_uniqueFactorizationMonoid
    {B : Type u} [CommRing B] [IsDomain B] [UniqueFactorizationMonoid B]
    {Y : Scheme.{u}} (g : Y ⟶ Spec (CommRingCat.of B)) [IsOpenImmersion g]
    {L : Y.Modules} (hL : Scheme.Modules.IsInvertible L) :
    Nonempty (L ≅ SheafOfModules.unit Y.ringCatSheaf) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_nonempty_iso_unit_of_isOpenImmersion_of_uniqueFactorizationMonoid.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_Modules_exists_mem_nonempty_pullback_inf_iso_unit_of_uniqueFactorizationMonoid_stalk
attribute [-instance] PresheafOfModules.instMonoidalClosed PresheafOfModules.InternalHom.instModuleCarrierObjOppositeCommRingCatSubtypePiFamilyMemAddSubgroupNaturalFamilies PresheafOfModules.InternalHom.instModuleCarrierObjOppositeRingCatCompCommRingCatForget₂RingHomCarrierCarrierAbPresheaf PresheafOfModules.InternalHom.instSMulCarrierObjOppositeCommRingCatSubtypePiFamilyMemAddSubgroupNaturalFamilies AlgebraicGeometry.Scheme.PresheafOfModules.symmetricCategory SheafOfModules.instFaithfulRingSheafPModToPMod SheafOfModules.symmetricCategory AlgebraicGeometry.Scheme.PresheafOfModules.monoidalCategory AlgebraicGeometry.Scheme.PresheafOfModules.monoidalClosed SheafOfModules.instFullRingSheafPModToPMod SheafOfModules.monoidalCategory AlgebraicGeometry.Scheme.Modules.symmetricCategory SheafOfModules.monoidalClosed SheafOfModules.instIsLocalizationPModRingSheafSheafifyFunctorPresheafW SheafOfModules.sheafifyFunctor_monoidal AlgebraicGeometry.Scheme.Modules.monoidalClosed AlgebraicGeometry.instMonoidalPresheafOfModulesModulesSheafify AlgebraicGeometry.Scheme.Modules.monoidalCategory SheafOfModules.isIso_ihomModelToIhom PresheafOfModules.PullbackMonoidal.pullback_monoidal PresheafOfModules.PullbackMonoidal.isIso_δ PresheafOfModules.pushforward_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_η PresheafOfModules.free_monoidal PresheafOfModules.restrictScalars_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_pullback_oplax_tensorator PresheafOfModules.pullback_oplaxMonoidal PresheafOfModules.PullbackMonoidal.instPreservesColimitsOfSizeCompOppositeCommRingCatRingCatForget₂RingHomCarrierCarrierPb PresheafOfModules.pullback_monoidal' AlgebraicGeometry.Scheme.Modules.preservesBinaryProducts_opensMap AlgebraicGeometry.Scheme.Modules.pullback_monoidal AlgebraicGeometry.Scheme.Modules.sheafify_isLocalization' AlgebraicGeometry.Scheme.Modules.preservesTerminal_opensMap AlgebraicGeometry.Scheme.Modules.pullback₀_monoidal AlgebraicGeometry.Scheme.Modules.preservesFiniteProducts_opensMap AlgebraicGeometry.Scheme.Modules.instLiftingPresheafOfModulesSheafifyPresheafWOpensCarrierCarrierCommRingCatGrothendieckTopologyObjFunctorOppositeIsSheafSheafCompPullback₀Pullback TwoChartCech.Sections.M0_moduleA TwoChartCech.Sections.M1_module TwoChartCech.Cover.A01_algebra TwoChartCech.Cover.A0_algebra
attribute [-instance] TwoChartCech.Cover.A1_commRing TwoChartCech.Cover.A1_algebra TwoChartCech.Sections.M01_module TwoChartCech.Sections.M0_addCommGroup TwoChartCech.Sections.M0_tower TwoChartCech.Sections.M01_addCommGroup TwoChartCech.Cover.A0_commRing TwoChartCech.Sections.M1_tower TwoChartCech.Sections.M01_moduleA TwoChartCech.Sections.M0_module TwoChartCech.Sections.M1_moduleA TwoChartCech.Sections.M1_addCommGroup TwoChartCech.Cover.A01_commRing TwoChartCech.Sections.M01_tower CoherentBaseChange.TwoTermComplex.C0_module CoherentBaseChange.TwoTermComplex.C0_addCommGroup CoherentBaseChange.TwoTermComplex.C1_module CoherentBaseChange.TwoTermComplex.C1_addCommGroup CoherentBaseChange.TwoTermComplex.C0_free CoherentBaseChange.TwoTermComplex.C1_finite CoherentBaseChange.TwoTermComplex.C0_finite CoherentBaseChange.TwoTermComplex.C1_free AlgebraicGeometry.Scheme.Modules.GlueOfCocycle.instSMulCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensSubtypeForallMinMemAddSubgroupFamilies AlgebraicGeometry.Scheme.Modules.GlueOfCocycle.instModulePreGlue AlgebraicGeometry.Scheme.Modules.GlueOfCocycle.instModuleCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensSubtypeForallMinMemAddSubgroupFamilies
attribute [-simp] AlgebraicGeometry.Scheme.Modules.tensorSections_zero_right AlgebraicGeometry.Scheme.Modules.map_unitSection AlgebraicGeometry.Scheme.Modules.tensorSectionsBilin_apply AlgebraicGeometry.Scheme.Modules.tensorPowSection_zero AlgebraicGeometry.Scheme.Modules.tensorSections_zero_left PresheafOfModules.InternalHom.presheaf_map_apply PresheafOfModules.InternalHom.curryFamily_app PresheafOfModules.InternalHom.add_app PresheafOfModules.InternalHom.smul_app PresheafOfModules.InternalHom.zero_app PresheafOfModules.ihomObj_map_val PresheafOfModules.ihomFunctor_map PresheafOfModules.InternalHom.restrict_app PresheafOfModules.InternalHom.postcomp_app PresheafOfModules.InternalHom.neg_app PresheafOfModules.curry'_app_val PresheafOfModules.InternalHom.presheaf_obj PresheafOfModules.ihomFunctor_obj PresheafOfModules.ihomObj_obj PresheafOfModules.InternalHom.sub_app PresheafOfModules.ihomMap_app_val SheafOfModules.tensorUnit_eq AlgebraicGeometry.Scheme.Modules.tensorUnit_eq AlgebraicGeometry.Scheme.Modules.tensorPow_zero AlgebraicGeometry.Scheme.Modules.tensorPow_succ AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_neg AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_zero AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_sub AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_add PresheafOfModules.InternalHom.IsSheafAux.appAt_toPresheafHom SheafOfModules.ihomSectionsEquivFamily_unit AlgebraicGeometry.Scheme.Modules.restrictHomEquivFamily_apply SheafOfModules.ihomEval_unit_app AlgebraicGeometry.Scheme.Modules.ihomEval_zero_right AlgebraicGeometry.Scheme.Modules.ihomEval_zero_left AlgebraicGeometry.Scheme.Modules.homOfFamily_app_apply SheafOfModules.unit_ihomSectionsEquivFamily AlgebraicGeometry.Scheme.Modules.familyOfHom_app AlgebraicGeometry.Scheme.Modules.restrictUnitIso_hom_app_apply AlgebraicGeometry.Scheme.Modules.restrictUnitIso_inv_app_apply
attribute [-simp] AlgebraicGeometry.Scheme.Modules.restrictHomOfFamily_app_apply AlgebraicGeometry.Scheme.Modules.restrictHomEquivFamily_symm_apply PresheafOfModules.freeεIso_hom_app PresheafOfModules.freeμIso_hom_app AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.sizeOf_spec AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U1 AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U0 TwoChartCech.Sections.mk.injEq TwoChartCech.Cover.mk.injEq TwoChartCech.GrothendieckComplex.mk.injEq TwoChartCech.Sections.mk.sizeOf_spec TwoChartCech.Cover.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r0_apply TwoChartCech.GrothendieckComplex.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r1_apply CoherentBaseChange.TwoTermComplex.mk.sizeOf_spec CoherentBaseChange.TwoTermComplex.mk.injEq AlgebraicGeometry.Scheme.Modules.glueComponent_glueMk AlgebraicGeometry.Scheme.Modules.UnitCocycle.mk.injEq AlgebraicGeometry.Scheme.Modules.UnitCocycle.mk.sizeOf_spec

set_option autoImplicit false

universe u

p2m_open "CategoryTheory AlgebraicGeometry CategoryTheory.Limits TopologicalSpace"

noncomputable section

theorem solution
    {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] (W : X.Opens) {𝓛 : X.Modules}
    (hW : ∀ x ∈ W, ∃ U : X.Opens, x ∈ U ∧ U ≤ W ∧
        Nonempty ((Scheme.Modules.pullback U.ι).obj 𝓛 ≅ SheafOfModules.unit (U : Scheme.{u}).ringCatSheaf))
    (z : X) (hz : UniqueFactorizationMonoid (X.presheaf.stalk z)) :
    ∃ V : X.Opens, z ∈ V ∧
      Nonempty ((Scheme.Modules.pullback (W ⊓ V).ι).obj 𝓛 ≅ SheafOfModules.unit (↑(W ⊓ V) : Scheme.{u}).ringCatSheaf) := by
  classical
  obtain ⟨U₀, hU₀, hz0, -⟩ := exists_isAffineOpen_mem_and_subset (x := z) (U := ⊤) (Opens.mem_top z)
  haveI : IsNoetherianRing Γ(X, U₀) := IsLocallyNoetherian.component_noetherian ⟨U₀, hU₀⟩
  haveI : Nonempty U₀ := ⟨⟨z, hz0⟩⟩

  let S : Type u := Γ(X, U₀)
  let 𝔭 : Ideal S := (hU₀.primeIdealOf ⟨z, hz0⟩).asIdeal
  haveI h𝔭 : 𝔭.IsPrime := (hU₀.primeIdealOf ⟨z, hz0⟩).isPrime

  let A : Scheme.{u} := (W ⊓ U₀ : X.Opens)
  let f : A ⟶ Spec (CommRingCat.of S) := X.homOfLE (inf_le_right : W ⊓ U₀ ≤ U₀) ≫ hU₀.isoSpec.hom
  haveI : IsOpenImmersion f := inferInstance
  haveI : IsLocallyNoetherian (Spec (CommRingCat.of S)) := inferInstance
  haveI : QuasiCompact f := inferInstance
  haveI : QuasiSeparated f := inferInstance

  let ι1 : Spec (CommRingCat.of (Localization.Away (1 : S))) ⟶ Spec (CommRingCat.of S) :=
    Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away (1 : S))))
  let ι𝔭 : Spec (CommRingCat.of (Localization.AtPrime 𝔭)) ⟶ Spec (CommRingCat.of S) :=
    Spec.map (CommRingCat.ofHom (algebraMap S (Localization.AtPrime 𝔭)))
  let ψ : Localization.Away (1 : S) →+* Localization.AtPrime 𝔭 :=
    IsLocalization.Away.lift (1 : S) (g := algebraMap S (Localization.AtPrime 𝔭)) (by simp)
  have hψ : ψ.comp (algebraMap S (Localization.Away (1 : S))) = algebraMap S (Localization.AtPrime 𝔭) :=
    IsLocalization.Away.lift_comp (1 : S) _

  let 𝓛A : A.Modules := (Scheme.Modules.pullback (W ⊓ U₀).ι).obj 𝓛
  have hAinv : Scheme.Modules.IsInvertible 𝓛A := by
    constructor
    intro y
    obtain ⟨U, hyU, hUW, ⟨eU⟩⟩ := hW y.1 y.2.1
    let V : A.Opens := (W ⊓ U₀).ι ⁻¹ᵁ U
    have hyV : y ∈ V := hyU
    refine ⟨V, hyV, ⟨?_⟩⟩
    let j : (V : Scheme.{u}) ⟶ (U : Scheme.{u}) := (W ⊓ U₀).ι.resLE U V le_rfl
    have hj : j ≫ U.ι = V.ι ≫ (W ⊓ U₀).ι := Scheme.Hom.resLE_comp_ι _ _
    exact (Scheme.Modules.pullbackComp V.ι (W ⊓ U₀).ι).app 𝓛 ≪≫ (Scheme.Modules.pullbackCongr hj.symm).app 𝓛 ≪≫
      ((Scheme.Modules.pullbackComp j U.ι).app 𝓛).symm ≪≫ (Scheme.Modules.pullback j).mapIso eU ≪≫
      Scheme.Modules.pullbackUnitIso j
  let 𝓛₁ : (pullback f ι1).Modules := (Scheme.Modules.pullback (pullback.fst f ι1)).obj 𝓛A
  have h₁ : Scheme.Modules.IsInvertible 𝓛₁ := hAinv.pullback _
  let 𝓛₂ : (pullback f ι1).Modules := SheafOfModules.unit (pullback f ι1).ringCatSheaf
  have h₂ : Scheme.Modules.IsInvertible 𝓛₂ := Scheme.Modules.isInvertible_unit _

  let φ𝔭 : pullback f ι𝔭 ⟶ pullback f ι1 :=
    pullback.lift (pullback.fst f ι𝔭) (pullback.snd f ι𝔭 ≫ Spec.map (CommRingCat.ofHom ψ))
      (by rw [pullback.condition, Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hψ])

  haveI : IsDomain S := show IsDomain Γ(X, U₀) from inferInstance
  letI : Algebra S (X.presheaf.stalk z) := X.presheaf.algebra_section_stalk (⟨z, hz0⟩ : U₀)
  let eSt : X.presheaf.stalk z ≃ₐ[S] Localization.AtPrime 𝔭 :=
    @IsLocalization.algEquiv S _ 𝔭.primeCompl (X.presheaf.stalk z) _ _ (hU₀.isLocalization_stalk ⟨z, hz0⟩)
      (Localization.AtPrime 𝔭) _ _ _
  haveI : UniqueFactorizationMonoid (Localization.AtPrime 𝔭) := MulEquiv.uniqueFactorizationMonoid eSt.toMulEquiv hz

  obtain ⟨e𝔭⟩ := AlgebraicGeometry.Scheme.Modules.IsInvertible.nonempty_iso_unit_of_isOpenImmersion_of_uniqueFactorizationMonoid
    (pullback.snd f ι𝔭) (h₁.pullback φ𝔭)

  have h1𝔭 : (1 : S) ∉ 𝔭 := (Ideal.ne_top_iff_one 𝔭).mp h𝔭.ne_top
  obtain ⟨r, hr, ψr, hψr, ⟨er⟩⟩ :=
    AlgebraicGeometry.Scheme.Modules.exists_nonempty_iso_pullback_away_of_nonempty_iso_pullback_atPrime
      f 𝔭 (1 : S) h1𝔭 ψ hψ 𝓛₁ 𝓛₂ h₁ h₂ ⟨e𝔭 ≪≫ (Scheme.Modules.pullbackUnitIso φ𝔭).symm⟩

  let ιr : Spec (CommRingCat.of (Localization.Away r)) ⟶ Spec (CommRingCat.of S) :=
    Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away r)))
  let φr : pullback f ιr ⟶ pullback f ι1 :=
    pullback.lift (pullback.fst f ιr) (pullback.snd f ιr ≫ Spec.map (CommRingCat.ofHom ψr))
      (by rw [pullback.condition, Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hψr])
  have memD : ∀ (x : X) (hx : x ∈ U₀), hU₀.primeIdealOf ⟨x, hx⟩ ∈ PrimeSpectrum.basicOpen r ↔ x ∈ X.basicOpen r := by
    intro x hx
    have h1 : hU₀.primeIdealOf ⟨x, hx⟩ ∈ hU₀.fromSpec ⁻¹ᵁ X.basicOpen r ↔ x ∈ X.basicOpen r := by
      show hU₀.fromSpec (hU₀.primeIdealOf ⟨x, hx⟩) ∈ X.basicOpen r ↔ _
      rw [hU₀.fromSpec_primeIdealOf]
    rw [hU₀.fromSpec_preimage_basicOpen] at h1
    exact h1
  refine ⟨X.basicOpen r, (memD z hz0).mp hr, ⟨?_⟩⟩

  let h : pullback f ιr ⟶ X := pullback.fst f ιr ≫ (W ⊓ U₀).ι
  have hfapp : ∀ a : A, f a = hU₀.primeIdealOf ⟨a.1, a.2.2⟩ := fun a => by
    have ha : (X.homOfLE (inf_le_right : W ⊓ U₀ ≤ U₀)) a = ⟨a.1, a.2.2⟩ := Subtype.ext (Scheme.homOfLE_apply _ a)
    show (X.homOfLE _ ≫ hU₀.isoSpec.hom) a = hU₀.isoSpec.hom ⟨a.1, a.2.2⟩
    rw [Scheme.Hom.comp_apply, ha]
  have hrange : Set.range (W ⊓ X.basicOpen r).ι.base = Set.range h.base := by
    rw [Scheme.Opens.range_ι]
    have hιr : Set.range ιr.base = (PrimeSpectrum.basicOpen r : Set (PrimeSpectrum S)) := by
      change Set.range (PrimeSpectrum.comap (algebraMap S (Localization.Away r))) = _
      rw [PrimeSpectrum.localization_away_comap_range (Localization.Away r) r]
    ext x
    constructor
    · rintro ⟨hxW, hxr⟩
      let a : A := ⟨x, hxW, X.basicOpen_le r hxr⟩
      have hfa : f a ∈ Set.range ιr.base := by
        rw [hιr, hfapp]; exact (memD x _).mpr hxr
      obtain ⟨t, ht⟩ := hfa
      obtain ⟨p, hp1, -⟩ := Scheme.Pullback.exists_preimage_pullback a t ht.symm
      refine ⟨p, ?_⟩
      show ((W ⊓ U₀).ι) ((pullback.fst f ιr) p) = x
      rw [hp1]; rfl
    · rintro ⟨p, rfl⟩
      show ((W ⊓ U₀).ι ((pullback.fst f ιr) p)) ∈ (W ⊓ X.basicOpen r : Set X)
      refine ⟨((pullback.fst f ιr) p).2.1, ?_⟩
      have hc : f ((pullback.fst f ιr) p) = ιr ((pullback.snd f ιr) p) := by
        rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, pullback.condition]
      have hmemr : f ((pullback.fst f ιr) p) ∈ Set.range ιr.base := ⟨_, hc.symm⟩
      rw [hιr] at hmemr
      have : f ((pullback.fst f ιr) p) ∈ PrimeSpectrum.basicOpen r := hmemr
      rw [hfapp] at this
      exact (memD _ _).mp this
  haveI : IsOpenImmersion h := inferInstance
  let e := IsOpenImmersion.isoOfRangeEq (W ⊓ X.basicOpen r).ι h hrange
  have he : e.hom ≫ h = (W ⊓ X.basicOpen r).ι := IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
  have hφr : φr ≫ pullback.fst f ι1 = pullback.fst f ιr := pullback.lift_fst _ _ _

  have T1 : (Scheme.Modules.pullback (pullback.fst f ιr)).obj 𝓛A ≅ SheafOfModules.unit (pullback f ιr).ringCatSheaf :=
    (Scheme.Modules.pullbackCongr hφr.symm).app 𝓛A ≪≫ ((Scheme.Modules.pullbackComp φr (pullback.fst f ι1)).app 𝓛A).symm ≪≫
      er ≪≫ Scheme.Modules.pullbackUnitIso φr
  have T2 : (Scheme.Modules.pullback h).obj 𝓛 ≅ SheafOfModules.unit (pullback f ιr).ringCatSheaf :=
    ((Scheme.Modules.pullbackComp (pullback.fst f ιr) (W ⊓ U₀).ι).app 𝓛).symm ≪≫ T1
  exact (Scheme.Modules.pullbackCongr he.symm).app 𝓛 ≪≫ ((Scheme.Modules.pullbackComp e.hom h).app 𝓛).symm ≪≫
    (Scheme.Modules.pullback e.hom).mapIso T2 ≪≫ Scheme.Modules.pullbackUnitIso e.hom

end
end S_AlgebraicGeometry_Scheme_Modules_exists_mem_nonempty_pullback_inf_iso_unit_of_uniqueFactorizationMonoid_stalk
end FermatProofs
end
section
attribute [-instance] PresheafOfModules.instMonoidalClosed PresheafOfModules.InternalHom.instModuleCarrierObjOppositeCommRingCatSubtypePiFamilyMemAddSubgroupNaturalFamilies PresheafOfModules.InternalHom.instModuleCarrierObjOppositeRingCatCompCommRingCatForget₂RingHomCarrierCarrierAbPresheaf PresheafOfModules.InternalHom.instSMulCarrierObjOppositeCommRingCatSubtypePiFamilyMemAddSubgroupNaturalFamilies AlgebraicGeometry.Scheme.PresheafOfModules.symmetricCategory SheafOfModules.instFaithfulRingSheafPModToPMod SheafOfModules.symmetricCategory AlgebraicGeometry.Scheme.PresheafOfModules.monoidalCategory AlgebraicGeometry.Scheme.PresheafOfModules.monoidalClosed SheafOfModules.instFullRingSheafPModToPMod SheafOfModules.monoidalCategory AlgebraicGeometry.Scheme.Modules.symmetricCategory SheafOfModules.monoidalClosed SheafOfModules.instIsLocalizationPModRingSheafSheafifyFunctorPresheafW SheafOfModules.sheafifyFunctor_monoidal AlgebraicGeometry.Scheme.Modules.monoidalClosed AlgebraicGeometry.instMonoidalPresheafOfModulesModulesSheafify AlgebraicGeometry.Scheme.Modules.monoidalCategory SheafOfModules.isIso_ihomModelToIhom PresheafOfModules.PullbackMonoidal.pullback_monoidal PresheafOfModules.PullbackMonoidal.isIso_δ PresheafOfModules.pushforward_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_η PresheafOfModules.free_monoidal PresheafOfModules.restrictScalars_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_pullback_oplax_tensorator PresheafOfModules.pullback_oplaxMonoidal PresheafOfModules.PullbackMonoidal.instPreservesColimitsOfSizeCompOppositeCommRingCatRingCatForget₂RingHomCarrierCarrierPb PresheafOfModules.pullback_monoidal' AlgebraicGeometry.Scheme.Modules.preservesBinaryProducts_opensMap AlgebraicGeometry.Scheme.Modules.pullback_monoidal AlgebraicGeometry.Scheme.Modules.sheafify_isLocalization' AlgebraicGeometry.Scheme.Modules.preservesTerminal_opensMap AlgebraicGeometry.Scheme.Modules.pullback₀_monoidal AlgebraicGeometry.Scheme.Modules.preservesFiniteProducts_opensMap AlgebraicGeometry.Scheme.Modules.instLiftingPresheafOfModulesSheafifyPresheafWOpensCarrierCarrierCommRingCatGrothendieckTopologyObjFunctorOppositeIsSheafSheafCompPullback₀Pullback TwoChartCech.Sections.M0_moduleA TwoChartCech.Sections.M1_module TwoChartCech.Cover.A01_algebra TwoChartCech.Cover.A0_algebra
attribute [-instance] TwoChartCech.Cover.A1_commRing TwoChartCech.Cover.A1_algebra TwoChartCech.Sections.M01_module TwoChartCech.Sections.M0_addCommGroup TwoChartCech.Sections.M0_tower TwoChartCech.Sections.M01_addCommGroup TwoChartCech.Cover.A0_commRing TwoChartCech.Sections.M1_tower TwoChartCech.Sections.M01_moduleA TwoChartCech.Sections.M0_module TwoChartCech.Sections.M1_moduleA TwoChartCech.Sections.M1_addCommGroup TwoChartCech.Cover.A01_commRing TwoChartCech.Sections.M01_tower CoherentBaseChange.TwoTermComplex.C0_module CoherentBaseChange.TwoTermComplex.C0_addCommGroup CoherentBaseChange.TwoTermComplex.C1_module CoherentBaseChange.TwoTermComplex.C1_addCommGroup CoherentBaseChange.TwoTermComplex.C0_free CoherentBaseChange.TwoTermComplex.C1_finite CoherentBaseChange.TwoTermComplex.C0_finite CoherentBaseChange.TwoTermComplex.C1_free AlgebraicGeometry.Scheme.Modules.GlueOfCocycle.instSMulCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensSubtypeForallMinMemAddSubgroupFamilies AlgebraicGeometry.Scheme.Modules.GlueOfCocycle.instModulePreGlue AlgebraicGeometry.Scheme.Modules.GlueOfCocycle.instModuleCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensSubtypeForallMinMemAddSubgroupFamilies
attribute [-simp] AlgebraicGeometry.Scheme.Modules.tensorSections_zero_right AlgebraicGeometry.Scheme.Modules.map_unitSection AlgebraicGeometry.Scheme.Modules.tensorSectionsBilin_apply AlgebraicGeometry.Scheme.Modules.tensorPowSection_zero AlgebraicGeometry.Scheme.Modules.tensorSections_zero_left PresheafOfModules.InternalHom.presheaf_map_apply PresheafOfModules.InternalHom.curryFamily_app PresheafOfModules.InternalHom.add_app PresheafOfModules.InternalHom.smul_app PresheafOfModules.InternalHom.zero_app PresheafOfModules.ihomObj_map_val PresheafOfModules.ihomFunctor_map PresheafOfModules.InternalHom.restrict_app PresheafOfModules.InternalHom.postcomp_app PresheafOfModules.InternalHom.neg_app PresheafOfModules.curry'_app_val PresheafOfModules.InternalHom.presheaf_obj PresheafOfModules.ihomFunctor_obj PresheafOfModules.ihomObj_obj PresheafOfModules.InternalHom.sub_app PresheafOfModules.ihomMap_app_val SheafOfModules.tensorUnit_eq AlgebraicGeometry.Scheme.Modules.tensorUnit_eq AlgebraicGeometry.Scheme.Modules.tensorPow_zero AlgebraicGeometry.Scheme.Modules.tensorPow_succ AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_neg AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_zero AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_sub AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_add PresheafOfModules.InternalHom.IsSheafAux.appAt_toPresheafHom SheafOfModules.ihomSectionsEquivFamily_unit AlgebraicGeometry.Scheme.Modules.restrictHomEquivFamily_apply SheafOfModules.ihomEval_unit_app AlgebraicGeometry.Scheme.Modules.ihomEval_zero_right AlgebraicGeometry.Scheme.Modules.ihomEval_zero_left AlgebraicGeometry.Scheme.Modules.homOfFamily_app_apply SheafOfModules.unit_ihomSectionsEquivFamily AlgebraicGeometry.Scheme.Modules.familyOfHom_app AlgebraicGeometry.Scheme.Modules.restrictUnitIso_hom_app_apply AlgebraicGeometry.Scheme.Modules.restrictUnitIso_inv_app_apply
attribute [-simp] AlgebraicGeometry.Scheme.Modules.restrictHomOfFamily_app_apply AlgebraicGeometry.Scheme.Modules.restrictHomEquivFamily_symm_apply PresheafOfModules.freeεIso_hom_app PresheafOfModules.freeμIso_hom_app AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.sizeOf_spec AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U1 AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U0 TwoChartCech.Sections.mk.injEq TwoChartCech.Cover.mk.injEq TwoChartCech.GrothendieckComplex.mk.injEq TwoChartCech.Sections.mk.sizeOf_spec TwoChartCech.Cover.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r0_apply TwoChartCech.GrothendieckComplex.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r1_apply CoherentBaseChange.TwoTermComplex.mk.sizeOf_spec CoherentBaseChange.TwoTermComplex.mk.injEq AlgebraicGeometry.Scheme.Modules.glueComponent_glueMk AlgebraicGeometry.Scheme.Modules.UnitCocycle.mk.injEq AlgebraicGeometry.Scheme.Modules.UnitCocycle.mk.sizeOf_spec

set_option autoImplicit false

universe u

open CategoryTheory AlgebraicGeometry

theorem AlgebraicGeometry.Scheme.Modules.exists_mem_nonempty_pullback_inf_iso_unit_of_uniqueFactorizationMonoid_stalk
    {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] (W : X.Opens) {𝓛 : X.Modules}
    (hW : ∀ x ∈ W, ∃ U : X.Opens, x ∈ U ∧ U ≤ W ∧
        Nonempty ((Scheme.Modules.pullback U.ι).obj 𝓛 ≅ SheafOfModules.unit (U : Scheme.{u}).ringCatSheaf))
    (z : X) (hz : UniqueFactorizationMonoid (X.presheaf.stalk z)) :
    ∃ V : X.Opens, z ∈ V ∧
      Nonempty ((Scheme.Modules.pullback (W ⊓ V).ι).obj 𝓛 ≅ SheafOfModules.unit (↑(W ⊓ V) : Scheme.{u}).ringCatSheaf) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_exists_mem_nonempty_pullback_inf_iso_unit_of_uniqueFactorizationMonoid_stalk.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_Modules_exists_locallyTrivial_sup_nonempty_pullback_iso_of_pullback_inf_iso_unit
attribute [-instance] PresheafOfModules.PullbackMonoidal.pullback_monoidal PresheafOfModules.PullbackMonoidal.isIso_δ PresheafOfModules.pushforward_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_η PresheafOfModules.free_monoidal PresheafOfModules.restrictScalars_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_pullback_oplax_tensorator PresheafOfModules.pullback_oplaxMonoidal PresheafOfModules.PullbackMonoidal.instPreservesColimitsOfSizeCompOppositeCommRingCatRingCatForget₂RingHomCarrierCarrierPb PresheafOfModules.pullback_monoidal' AlgebraicGeometry.Scheme.Modules.preservesBinaryProducts_opensMap AlgebraicGeometry.Scheme.Modules.pullback_monoidal AlgebraicGeometry.Scheme.Modules.sheafify_isLocalization' AlgebraicGeometry.Scheme.Modules.preservesTerminal_opensMap AlgebraicGeometry.Scheme.Modules.pullback₀_monoidal AlgebraicGeometry.Scheme.Modules.preservesFiniteProducts_opensMap AlgebraicGeometry.Scheme.Modules.instLiftingPresheafOfModulesSheafifyPresheafWOpensCarrierCarrierCommRingCatGrothendieckTopologyObjFunctorOppositeIsSheafSheafCompPullback₀Pullback SheafOfModules.isIso_ihomModelToIhom
attribute [-simp] PresheafOfModules.freeεIso_hom_app PresheafOfModules.freeμIso_hom_app PresheafOfModules.InternalHom.IsSheafAux.appAt_toPresheafHom SheafOfModules.ihomSectionsEquivFamily_unit AlgebraicGeometry.Scheme.Modules.restrictHomEquivFamily_apply SheafOfModules.ihomEval_unit_app AlgebraicGeometry.Scheme.Modules.ihomEval_zero_right AlgebraicGeometry.Scheme.Modules.ihomEval_zero_left AlgebraicGeometry.Scheme.Modules.homOfFamily_app_apply SheafOfModules.unit_ihomSectionsEquivFamily AlgebraicGeometry.Scheme.Modules.familyOfHom_app AlgebraicGeometry.Scheme.Modules.restrictUnitIso_hom_app_apply AlgebraicGeometry.Scheme.Modules.restrictUnitIso_inv_app_apply AlgebraicGeometry.Scheme.Modules.restrictHomOfFamily_app_apply AlgebraicGeometry.Scheme.Modules.restrictHomEquivFamily_symm_apply

set_option autoImplicit false

universe u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme.Modules.GlueOfCocycle

noncomputable section

namespace GlueChart

variable {X : Scheme.{u}}

def Idx (W : X.Opens) (𝓛 : X.Modules) : Type u :=
  {U : X.Opens // U ≤ W ∧ Nonempty ((Scheme.Modules.pullback U.ι).obj 𝓛 ≅ SheafOfModules.unit (U : Scheme.{u}).ringCatSheaf)}

def T (W V : X.Opens) (𝓛 : X.Modules) : Idx W 𝓛 ⊕ PUnit.{u+1} → X.Opens := Sum.elim (fun a => a.1) (fun _ => W ⊓ V)

def T' (W V : X.Opens) (𝓛 : X.Modules) : Idx W 𝓛 ⊕ PUnit.{u+1} → X.Opens := Sum.elim (fun a => a.1) (fun _ => V)

variable {W V : X.Opens} {𝓛 : X.Modules}

theorem hle (a : Idx W 𝓛) (p : PUnit.{u+1}) :
    T' W V 𝓛 (.inl a) ⊓ T' W V 𝓛 (.inr p) ≤ T W V 𝓛 (.inl a) ⊓ T W V 𝓛 (.inr p) :=
  le_inf inf_le_left (le_inf (inf_le_left.trans a.2.1) inf_le_right)

theorem hle' (p : PUnit.{u+1}) (a : Idx W 𝓛) :
    T' W V 𝓛 (.inr p) ⊓ T' W V 𝓛 (.inl a) ≤ T W V 𝓛 (.inr p) ⊓ T W V 𝓛 (.inl a) :=
  le_inf (le_inf (inf_le_right.trans a.2.1) inf_le_left) inf_le_right

theorem T'_inf_le (k : Idx W 𝓛 ⊕ PUnit.{u+1}) : T' W V 𝓛 k ⊓ W ≤ T W V 𝓛 k := by
  rcases k with a | p
  · exact inf_le_left
  · exact le_inf inf_le_right inf_le_left

theorem T'_le_sup (k : Idx W 𝓛 ⊕ PUnit.{u+1}) : T' W V 𝓛 k ≤ W ⊔ V := by
  rcases k with a | p
  · exact a.2.1.trans le_sup_left
  · exact le_sup_right

def reU (c : UnitCocycle (T W V 𝓛)) : ∀ k l : Idx W 𝓛 ⊕ PUnit.{u+1}, Γ(X, T' W V 𝓛 k ⊓ T' W V 𝓛 l)
  | .inl a, .inl b => c.u (.inl a) (.inl b)
  | .inl a, .inr p => rO (hle a p) (c.u (.inl a) (.inr p))
  | .inr p, .inl b => rO (hle' p b) (c.u (.inr p) (.inl b))
  | .inr _, .inr _ => 1

theorem restrictedUnitCocycle_inl_inl (c : UnitCocycle (T W V 𝓛)) (a b : Idx W 𝓛) : reU (V := V) c (.inl a) (.inl b) = c.u (.inl a) (.inl b) := rfl
theorem restrictedUnitCocycle_inl_inr (c : UnitCocycle (T W V 𝓛)) (a : Idx W 𝓛) (p : PUnit.{u+1}) :
    reU c (.inl a) (.inr p) = rO (hle a p) (c.u (.inl a) (.inr p)) := rfl
theorem restrictedUnitCocycle_inr_inl (c : UnitCocycle (T W V 𝓛)) (p : PUnit.{u+1}) (b : Idx W 𝓛) :
    reU c (.inr p) (.inl b) = rO (hle' p b) (c.u (.inr p) (.inl b)) := rfl
theorem restrictedUnitCocycle_inr_inr (c : UnitCocycle (T W V 𝓛)) (p q : PUnit.{u+1}) : reU (W := W) (V := V) (𝓛 := 𝓛) c (.inr p) (.inr q) = 1 := rfl

set_option maxHeartbeats 3200000 in

def reindexUnitCocycle (c : UnitCocycle (T W V 𝓛)) : UnitCocycle (T' W V 𝓛) where
  u := reU c
  refl k := by
    rcases k with a | p
    · exact c.refl (.inl a)
    · rfl
  cocycle i j k := by
    rcases i with a | p
    · rcases j with b | q
      · rcases k with d | r
        · rw [restrictedUnitCocycle_inl_inl, restrictedUnitCocycle_inl_inl, restrictedUnitCocycle_inl_inl]; exact c.cocycle (.inl a) (.inl b) (.inl d)
        · rw [restrictedUnitCocycle_inl_inl, restrictedUnitCocycle_inl_inr, restrictedUnitCocycle_inl_inr, restrictionMap_restrictionMap, restrictionMap_restrictionMap]; exact c.cocycle_le (.inl a) (.inl b) (.inr r) _ _ _
      · rcases k with d | r
        · rw [restrictedUnitCocycle_inl_inr, restrictedUnitCocycle_inr_inl, restrictedUnitCocycle_inl_inl, restrictionMap_restrictionMap, restrictionMap_restrictionMap]; exact c.cocycle_le (.inl a) (.inr q) (.inl d) _ _ _
        · simp only [restrictedUnitCocycle_inl_inr, restrictedUnitCocycle_inr_inr, restrictionMap_restrictionMap, map_one, mul_one]
    · rcases j with b | q
      · rcases k with d | r
        · rw [restrictedUnitCocycle_inr_inl, restrictedUnitCocycle_inl_inl, restrictedUnitCocycle_inr_inl, restrictionMap_restrictionMap, restrictionMap_restrictionMap]; exact c.cocycle_le (.inr p) (.inl b) (.inl d) _ _ _
        · rw [restrictedUnitCocycle_inr_inl, restrictedUnitCocycle_inl_inr, restrictedUnitCocycle_inr_inr, restrictionMap_restrictionMap, restrictionMap_restrictionMap, map_one]
          have h := c.cocycle_le (.inr p) (.inl b) (.inr r)
            (W := T' W V 𝓛 (.inr p) ⊓ T' W V 𝓛 (.inl b) ⊓ T' W V 𝓛 (.inr r))
            (le_inf (le_inf ((inf_le_left.trans inf_le_right).trans b.2.1) (inf_le_left.trans inf_le_left))
              (inf_le_left.trans inf_le_right))
            (le_inf (inf_le_left.trans inf_le_right)
              (le_inf ((inf_le_left.trans inf_le_right).trans b.2.1) inf_le_right))
            (le_inf (le_inf ((inf_le_left.trans inf_le_right).trans b.2.1) (inf_le_left.trans inf_le_left))
              (le_inf ((inf_le_left.trans inf_le_right).trans b.2.1) inf_le_right))
          rcases p; rcases r
          rw [c.refl, map_one] at h
          exact h
      · rcases k with d | r
        · simp only [restrictedUnitCocycle_inr_inr, restrictedUnitCocycle_inr_inl, restrictionMap_restrictionMap, map_one, one_mul]
        · simp only [restrictedUnitCocycle_inr_inr, map_one, mul_one]

theorem map_map {Y : Scheme.{u}} (M : Y.Modules) {A B C : Y.Opens} (hBA : B ≤ A) (hCB : C ≤ B) (s : Γ(M, A)) :
    M.presheaf.map (homOfLE hCB).op (M.presheaf.map (homOfLE hBA).op s) = M.presheaf.map (homOfLE (hCB.trans hBA)).op s := by
  rw [← CategoryTheory.comp_apply, ← M.presheaf.map_comp]
  rfl

theorem map_smul' {Y : Scheme.{u}} (M : Y.Modules) {A B : Y.Opens} (h : B ≤ A) (g : Γ(Y, A)) (s : Γ(M, A)) :
    M.presheaf.map (homOfLE h).op (g • s) = rO h g • M.presheaf.map (homOfLE h).op s :=
  M.val.map_smul (homOfLE h).op g s

theorem map_irrel {Y : Scheme.{u}} (M : Y.Modules) {A B : Y.Opens} (h h' : B ≤ A) (s : Γ(M, A)) :
    M.presheaf.map (homOfLE h).op s = M.presheaf.map (homOfLE h').op s := rfl

theorem restrictSection_app_comm (W : X.Opens) {A B : X.Opens} (hBA : B ≤ A) (g : Γ(X, A)) :
    rO (X := (W : Scheme.{u})) (show W.ι ⁻¹ᵁ B ≤ W.ι ⁻¹ᵁ A from fun _ hx => hBA hx) ((W.ι.app A).hom g) =
      (W.ι.app B).hom (rO hBA g) := by
  have h := CategoryTheory.ConcreteCategory.congr_hom (W.ι.naturality (homOfLE hBA).op) g
  rw [CategoryTheory.ConcreteCategory.comp_apply, CategoryTheory.ConcreteCategory.comp_apply] at h
  exact h.symm

theorem main (W V : X.Opens) (𝓛 : X.Modules)
    (hW : ∀ x ∈ W, ∃ U : X.Opens, x ∈ U ∧ U ≤ W ∧
        Nonempty ((Scheme.Modules.pullback U.ι).obj 𝓛 ≅ SheafOfModules.unit (U : Scheme.{u}).ringCatSheaf))
    (hV : Nonempty ((Scheme.Modules.pullback (W ⊓ V).ι).obj 𝓛 ≅ SheafOfModules.unit (↑(W ⊓ V) : Scheme.{u}).ringCatSheaf)) :
    ∃ 𝓛' : X.Modules,
      (∀ x ∈ W ⊔ V, ∃ U : X.Opens, x ∈ U ∧ U ≤ W ⊔ V ∧
        Nonempty ((Scheme.Modules.pullback U.ι).obj 𝓛' ≅ SheafOfModules.unit (U : Scheme.{u}).ringCatSheaf)) ∧
      Nonempty ((Scheme.Modules.pullback W.ι).obj 𝓛' ≅ (Scheme.Modules.pullback W.ι).obj 𝓛) := by
  classical

  have hex : ∀ k : Idx W 𝓛 ⊕ PUnit.{u+1}, ∃ s : Γ(𝓛, T W V 𝓛 k), IsFrameOn s (T W V 𝓛 k) := by
    rintro (a | p)
    · exact exists_isFrameOn_of_pullback_iso_unit a.1 a.2.2.some
    · exact exists_isFrameOn_of_pullback_iso_unit (W ⊓ V) hV.some
  choose e he using hex
  obtain ⟨c, hc⟩ := exists_unitCocycle_map_eq_smul_of_isFrameOn e he
  let c' : UnitCocycle (T' W V 𝓛) := reindexUnitCocycle c
  let 𝓛' : X.Modules := glueOfCocycle c'
  refine ⟨𝓛', ?_, ?_⟩
  ·
    intro x hx
    rcases (TopologicalSpace.Opens.mem_sup.mp hx) with hxW | hxV
    · obtain ⟨U, hxU, hUW, hU⟩ := hW x hxW
      let a : Idx W 𝓛 := ⟨U, hUW, hU⟩
      exact ⟨U, hxU, hUW.trans le_sup_left,
        (isFrameOn_glueFrame c' (.inl a)).nonempty_pullback_iso_unit U le_rfl le_rfl⟩
    · exact ⟨V, hxV, le_sup_right,
        (isFrameOn_glueFrame c' (.inr PUnit.unit)).nonempty_pullback_iso_unit V le_rfl le_rfl⟩
  ·
    let Y : Scheme.{u} := W
    let S : Idx W 𝓛 ⊕ PUnit.{u+1} → Y.Opens := fun k => W.ι ⁻¹ᵁ (T' W V 𝓛 k)
    have hS : ⨆ k, S k = ⊤ := by
      refine top_le_iff.mp fun w _ => ?_
      obtain ⟨U, hwU, hUW, hU⟩ := hW w.1 w.2
      exact TopologicalSpace.Opens.mem_iSup.mpr ⟨.inl ⟨U, hUW, hU⟩, hwU⟩
    let cc : UnitCocycle S := c'.comap W.ι
    let P : Y.Modules := (Scheme.Modules.pullback W.ι).obj 𝓛'
    let Q : Y.Modules := (Scheme.Modules.pullback W.ι).obj 𝓛

    let fP : ∀ k, Γ(P, S k) := fun k => pullbackLocalSection W.ι (glueFrame c' k)
    have hfP : ∀ k, IsFrameOn (fP k) (S k) := fun k => (isFrameOn_glueFrame c' k).pullbackLocalSection W.ι
    have htP : ∀ k l, P.presheaf.map (homOfLE (inf_le_right : S k ⊓ S l ≤ S l)).op (fP l) =
        cc.u k l • P.presheaf.map (homOfLE (inf_le_left : S k ⊓ S l ≤ S k)).op (fP k) := by
      intro k l
      have h0 := congrArg (pullbackLocalSection W.ι) (map_glueFrame_eq_smul c' k l)
      rw [pullbackLocalSection_smul, ← map_homOfLE_pullbackLocalSection, ← map_homOfLE_pullbackLocalSection] at h0
      exact h0

    have hST : ∀ k, S k ≤ W.ι ⁻¹ᵁ (T W V 𝓛 k) := by
      intro k w hw
      show W.ι.base w ∈ T W V 𝓛 k
      refine T'_inf_le k ⟨hw, ?_⟩
      rw [Scheme.Opens.ι_apply]; exact w.2
    let fQ : ∀ k, Γ(Q, S k) := fun k => Q.presheaf.map (homOfLE (hST k)).op (pullbackLocalSection W.ι (e k))
    have hfQ : ∀ k, IsFrameOn (fQ k) (S k) := fun k =>
      (((he k).pullbackLocalSection W.ι).map (homOfLE (hST k))).mono (hST k)

    have hcc : ∀ k l, cc.u k l = rO (le_inf (inf_le_left.trans (hST k)) (inf_le_right.trans (hST l)))
        ((W.ι.app (T W V 𝓛 k ⊓ T W V 𝓛 l)).hom (c.u k l)) := by
      intro k l
      show (W.ι.app (T' W V 𝓛 k ⊓ T' W V 𝓛 l)).hom (c'.u k l) = _
      rcases k with a | p <;> rcases l with b | q
      · exact (restrictionMap_refl _).symm
      · show (W.ι.app _).hom (rO (hle a q) (c.u (.inl a) (.inr q))) = _
        rw [← restrictSection_app_comm]; rfl
      · show (W.ι.app _).hom (rO (hle' p b) (c.u (.inr p) (.inl b))) = _
        rw [← restrictSection_app_comm]; rfl
      · rcases p; rcases q
        show (W.ι.app _).hom 1 = _
        rw [c.refl, map_one, map_one]
        exact (RingHom.map_one _).symm
    have htQ : ∀ k l, Q.presheaf.map (homOfLE (inf_le_right : S k ⊓ S l ≤ S l)).op (fQ l) =
        cc.u k l • Q.presheaf.map (homOfLE (inf_le_left : S k ⊓ S l ≤ S k)).op (fQ k) := by
      intro k l
      have h0 := congrArg (pullbackLocalSection W.ι) (hc k l)
      rw [pullbackLocalSection_smul, ← map_homOfLE_pullbackLocalSection, ← map_homOfLE_pullbackLocalSection] at h0

      have hle2 : S k ⊓ S l ≤ W.ι ⁻¹ᵁ (T W V 𝓛 k ⊓ T W V 𝓛 l) :=
        le_inf (inf_le_left.trans (hST k)) (inf_le_right.trans (hST l))
      have h1 := congrArg (Q.presheaf.map (homOfLE hle2).op) h0
      rw [map_smul', map_map, map_map] at h1
      show Q.presheaf.map (homOfLE _).op (Q.presheaf.map (homOfLE _).op _) =
        cc.u k l • Q.presheaf.map (homOfLE _).op (Q.presheaf.map (homOfLE _).op _)
      rw [map_map, map_map, hcc]
      exact h1
    obtain ⟨φP, -⟩ := exists_iso_glueOfCocycle_app_eq_glueFrame hS cc fP hfP htP
    obtain ⟨φQ, -⟩ := exists_iso_glueOfCocycle_app_eq_glueFrame hS cc fQ hfQ htQ
    exact ⟨φP ≪≫ φQ.symm⟩

end GlueChart

end

theorem solution
    {X : Scheme.{u}} (W V : X.Opens) {𝓛 : X.Modules}
    (hW : ∀ x ∈ W, ∃ U : X.Opens, x ∈ U ∧ U ≤ W ∧
        Nonempty ((Scheme.Modules.pullback U.ι).obj 𝓛 ≅ SheafOfModules.unit (U : Scheme.{u}).ringCatSheaf))
    (hV : Nonempty ((Scheme.Modules.pullback (W ⊓ V).ι).obj 𝓛 ≅ SheafOfModules.unit (↑(W ⊓ V) : Scheme.{u}).ringCatSheaf)) :
    ∃ 𝓛' : X.Modules,
      (∀ x ∈ W ⊔ V, ∃ U : X.Opens, x ∈ U ∧ U ≤ W ⊔ V ∧
        Nonempty ((Scheme.Modules.pullback U.ι).obj 𝓛' ≅ SheafOfModules.unit (U : Scheme.{u}).ringCatSheaf)) ∧
      Nonempty ((Scheme.Modules.pullback W.ι).obj 𝓛' ≅ (Scheme.Modules.pullback W.ι).obj 𝓛) :=
  GlueChart.main W V 𝓛 hW hV
end S_AlgebraicGeometry_Scheme_Modules_exists_locallyTrivial_sup_nonempty_pullback_iso_of_pullback_inf_iso_unit
end FermatProofs
end
section
attribute [-instance] PresheafOfModules.instMonoidalClosed PresheafOfModules.InternalHom.instModuleCarrierObjOppositeCommRingCatSubtypePiFamilyMemAddSubgroupNaturalFamilies PresheafOfModules.InternalHom.instModuleCarrierObjOppositeRingCatCompCommRingCatForget₂RingHomCarrierCarrierAbPresheaf PresheafOfModules.InternalHom.instSMulCarrierObjOppositeCommRingCatSubtypePiFamilyMemAddSubgroupNaturalFamilies AlgebraicGeometry.Scheme.PresheafOfModules.symmetricCategory SheafOfModules.instFaithfulRingSheafPModToPMod SheafOfModules.symmetricCategory AlgebraicGeometry.Scheme.PresheafOfModules.monoidalCategory AlgebraicGeometry.Scheme.PresheafOfModules.monoidalClosed SheafOfModules.instFullRingSheafPModToPMod SheafOfModules.monoidalCategory AlgebraicGeometry.Scheme.Modules.symmetricCategory SheafOfModules.monoidalClosed SheafOfModules.instIsLocalizationPModRingSheafSheafifyFunctorPresheafW SheafOfModules.sheafifyFunctor_monoidal AlgebraicGeometry.Scheme.Modules.monoidalClosed AlgebraicGeometry.instMonoidalPresheafOfModulesModulesSheafify AlgebraicGeometry.Scheme.Modules.monoidalCategory AlgebraicGeometry.Scheme.Modules.GlueOfCocycle.instSMulCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensSubtypeForallMinMemAddSubgroupFamilies AlgebraicGeometry.Scheme.Modules.GlueOfCocycle.instModulePreGlue AlgebraicGeometry.Scheme.Modules.GlueOfCocycle.instModuleCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensSubtypeForallMinMemAddSubgroupFamilies PresheafOfModules.PullbackMonoidal.pullback_monoidal PresheafOfModules.PullbackMonoidal.isIso_δ PresheafOfModules.pushforward_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_η PresheafOfModules.free_monoidal PresheafOfModules.restrictScalars_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_pullback_oplax_tensorator PresheafOfModules.pullback_oplaxMonoidal PresheafOfModules.PullbackMonoidal.instPreservesColimitsOfSizeCompOppositeCommRingCatRingCatForget₂RingHomCarrierCarrierPb PresheafOfModules.pullback_monoidal' AlgebraicGeometry.Scheme.Modules.preservesBinaryProducts_opensMap AlgebraicGeometry.Scheme.Modules.pullback_monoidal AlgebraicGeometry.Scheme.Modules.sheafify_isLocalization' AlgebraicGeometry.Scheme.Modules.preservesTerminal_opensMap AlgebraicGeometry.Scheme.Modules.pullback₀_monoidal AlgebraicGeometry.Scheme.Modules.preservesFiniteProducts_opensMap AlgebraicGeometry.Scheme.Modules.instLiftingPresheafOfModulesSheafifyPresheafWOpensCarrierCarrierCommRingCatGrothendieckTopologyObjFunctorOppositeIsSheafSheafCompPullback₀Pullback SheafOfModules.isIso_ihomModelToIhom
attribute [-simp] AlgebraicGeometry.Scheme.Modules.tensorSections_zero_right AlgebraicGeometry.Scheme.Modules.map_unitSection AlgebraicGeometry.Scheme.Modules.tensorSectionsBilin_apply AlgebraicGeometry.Scheme.Modules.tensorPowSection_zero AlgebraicGeometry.Scheme.Modules.tensorSections_zero_left PresheafOfModules.InternalHom.presheaf_map_apply PresheafOfModules.InternalHom.curryFamily_app PresheafOfModules.InternalHom.add_app PresheafOfModules.InternalHom.smul_app PresheafOfModules.InternalHom.zero_app PresheafOfModules.ihomObj_map_val PresheafOfModules.ihomFunctor_map PresheafOfModules.InternalHom.restrict_app PresheafOfModules.InternalHom.postcomp_app PresheafOfModules.InternalHom.neg_app PresheafOfModules.curry'_app_val PresheafOfModules.InternalHom.presheaf_obj PresheafOfModules.ihomFunctor_obj PresheafOfModules.ihomObj_obj PresheafOfModules.InternalHom.sub_app PresheafOfModules.ihomMap_app_val SheafOfModules.tensorUnit_eq AlgebraicGeometry.Scheme.Modules.tensorUnit_eq AlgebraicGeometry.Scheme.Modules.tensorPow_zero AlgebraicGeometry.Scheme.Modules.tensorPow_succ AlgebraicGeometry.Scheme.Modules.glueComponent_glueMk AlgebraicGeometry.Scheme.Modules.UnitCocycle.mk.injEq AlgebraicGeometry.Scheme.Modules.UnitCocycle.mk.sizeOf_spec AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_neg AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_zero AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_sub AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_add PresheafOfModules.freeεIso_hom_app PresheafOfModules.freeμIso_hom_app PresheafOfModules.InternalHom.IsSheafAux.appAt_toPresheafHom SheafOfModules.ihomSectionsEquivFamily_unit AlgebraicGeometry.Scheme.Modules.restrictHomEquivFamily_apply SheafOfModules.ihomEval_unit_app AlgebraicGeometry.Scheme.Modules.ihomEval_zero_right AlgebraicGeometry.Scheme.Modules.ihomEval_zero_left
attribute [-simp] AlgebraicGeometry.Scheme.Modules.homOfFamily_app_apply SheafOfModules.unit_ihomSectionsEquivFamily AlgebraicGeometry.Scheme.Modules.familyOfHom_app AlgebraicGeometry.Scheme.Modules.restrictUnitIso_hom_app_apply AlgebraicGeometry.Scheme.Modules.restrictUnitIso_inv_app_apply AlgebraicGeometry.Scheme.Modules.restrictHomOfFamily_app_apply AlgebraicGeometry.Scheme.Modules.restrictHomEquivFamily_symm_apply

set_option autoImplicit false

universe u

open CategoryTheory AlgebraicGeometry

theorem AlgebraicGeometry.Scheme.Modules.exists_locallyTrivial_sup_nonempty_pullback_iso_of_pullback_inf_iso_unit
    {X : Scheme.{u}} (W V : X.Opens) {𝓛 : X.Modules}
    (hW : ∀ x ∈ W, ∃ U : X.Opens, x ∈ U ∧ U ≤ W ∧
        Nonempty ((Scheme.Modules.pullback U.ι).obj 𝓛 ≅ SheafOfModules.unit (U : Scheme.{u}).ringCatSheaf))
    (hV : Nonempty ((Scheme.Modules.pullback (W ⊓ V).ι).obj 𝓛 ≅ SheafOfModules.unit (↑(W ⊓ V) : Scheme.{u}).ringCatSheaf)) :
    ∃ 𝓛' : X.Modules,
      (∀ x ∈ W ⊔ V, ∃ U : X.Opens, x ∈ U ∧ U ≤ W ⊔ V ∧
        Nonempty ((Scheme.Modules.pullback U.ι).obj 𝓛' ≅ SheafOfModules.unit (U : Scheme.{u}).ringCatSheaf)) ∧
      Nonempty ((Scheme.Modules.pullback W.ι).obj 𝓛' ≅ (Scheme.Modules.pullback W.ι).obj 𝓛) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_exists_locallyTrivial_sup_nonempty_pullback_iso_of_pullback_inf_iso_unit.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_exists_isInvertible_pullback_iso_of_isOpenImmersion_of_uniqueFactorizationMonoid_stalk
attribute [-instance] PresheafOfModules.instMonoidalClosed PresheafOfModules.InternalHom.instModuleCarrierObjOppositeCommRingCatSubtypePiFamilyMemAddSubgroupNaturalFamilies PresheafOfModules.InternalHom.instModuleCarrierObjOppositeRingCatCompCommRingCatForget₂RingHomCarrierCarrierAbPresheaf PresheafOfModules.InternalHom.instSMulCarrierObjOppositeCommRingCatSubtypePiFamilyMemAddSubgroupNaturalFamilies AlgebraicGeometry.Scheme.PresheafOfModules.symmetricCategory SheafOfModules.instFaithfulRingSheafPModToPMod SheafOfModules.symmetricCategory AlgebraicGeometry.Scheme.PresheafOfModules.monoidalCategory AlgebraicGeometry.Scheme.PresheafOfModules.monoidalClosed SheafOfModules.instFullRingSheafPModToPMod SheafOfModules.monoidalCategory AlgebraicGeometry.Scheme.Modules.symmetricCategory SheafOfModules.monoidalClosed SheafOfModules.instIsLocalizationPModRingSheafSheafifyFunctorPresheafW SheafOfModules.sheafifyFunctor_monoidal AlgebraicGeometry.Scheme.Modules.monoidalClosed AlgebraicGeometry.instMonoidalPresheafOfModulesModulesSheafify AlgebraicGeometry.Scheme.Modules.monoidalCategory SheafOfModules.isIso_ihomModelToIhom PresheafOfModules.PullbackMonoidal.pullback_monoidal PresheafOfModules.PullbackMonoidal.isIso_δ PresheafOfModules.pushforward_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_η PresheafOfModules.free_monoidal PresheafOfModules.restrictScalars_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_pullback_oplax_tensorator PresheafOfModules.pullback_oplaxMonoidal PresheafOfModules.PullbackMonoidal.instPreservesColimitsOfSizeCompOppositeCommRingCatRingCatForget₂RingHomCarrierCarrierPb PresheafOfModules.pullback_monoidal' AlgebraicGeometry.Scheme.Modules.preservesBinaryProducts_opensMap AlgebraicGeometry.Scheme.Modules.pullback_monoidal AlgebraicGeometry.Scheme.Modules.sheafify_isLocalization' AlgebraicGeometry.Scheme.Modules.preservesTerminal_opensMap AlgebraicGeometry.Scheme.Modules.pullback₀_monoidal AlgebraicGeometry.Scheme.Modules.preservesFiniteProducts_opensMap AlgebraicGeometry.Scheme.Modules.instLiftingPresheafOfModulesSheafifyPresheafWOpensCarrierCarrierCommRingCatGrothendieckTopologyObjFunctorOppositeIsSheafSheafCompPullback₀Pullback TwoChartCech.Sections.M0_moduleA TwoChartCech.Sections.M1_module TwoChartCech.Cover.A01_algebra TwoChartCech.Cover.A0_algebra
attribute [-instance] TwoChartCech.Cover.A1_commRing TwoChartCech.Cover.A1_algebra TwoChartCech.Sections.M01_module TwoChartCech.Sections.M0_addCommGroup TwoChartCech.Sections.M0_tower TwoChartCech.Sections.M01_addCommGroup TwoChartCech.Cover.A0_commRing TwoChartCech.Sections.M1_tower TwoChartCech.Sections.M01_moduleA TwoChartCech.Sections.M0_module TwoChartCech.Sections.M1_moduleA TwoChartCech.Sections.M1_addCommGroup TwoChartCech.Cover.A01_commRing TwoChartCech.Sections.M01_tower CoherentBaseChange.TwoTermComplex.C0_module CoherentBaseChange.TwoTermComplex.C0_addCommGroup CoherentBaseChange.TwoTermComplex.C1_module CoherentBaseChange.TwoTermComplex.C1_addCommGroup CoherentBaseChange.TwoTermComplex.C0_free CoherentBaseChange.TwoTermComplex.C1_finite CoherentBaseChange.TwoTermComplex.C0_finite CoherentBaseChange.TwoTermComplex.C1_free AlgebraicGeometry.Scheme.Modules.GlueOfCocycle.instSMulCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensSubtypeForallMinMemAddSubgroupFamilies AlgebraicGeometry.Scheme.Modules.GlueOfCocycle.instModulePreGlue AlgebraicGeometry.Scheme.Modules.GlueOfCocycle.instModuleCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensSubtypeForallMinMemAddSubgroupFamilies
attribute [-simp] AlgebraicGeometry.Scheme.Modules.tensorSections_zero_right AlgebraicGeometry.Scheme.Modules.map_unitSection AlgebraicGeometry.Scheme.Modules.tensorSectionsBilin_apply AlgebraicGeometry.Scheme.Modules.tensorPowSection_zero AlgebraicGeometry.Scheme.Modules.tensorSections_zero_left PresheafOfModules.InternalHom.presheaf_map_apply PresheafOfModules.InternalHom.curryFamily_app PresheafOfModules.InternalHom.add_app PresheafOfModules.InternalHom.smul_app PresheafOfModules.InternalHom.zero_app PresheafOfModules.ihomObj_map_val PresheafOfModules.ihomFunctor_map PresheafOfModules.InternalHom.restrict_app PresheafOfModules.InternalHom.postcomp_app PresheafOfModules.InternalHom.neg_app PresheafOfModules.curry'_app_val PresheafOfModules.InternalHom.presheaf_obj PresheafOfModules.ihomFunctor_obj PresheafOfModules.ihomObj_obj PresheafOfModules.InternalHom.sub_app PresheafOfModules.ihomMap_app_val SheafOfModules.tensorUnit_eq AlgebraicGeometry.Scheme.Modules.tensorUnit_eq AlgebraicGeometry.Scheme.Modules.tensorPow_zero AlgebraicGeometry.Scheme.Modules.tensorPow_succ AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_neg AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_zero AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_sub AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_add PresheafOfModules.InternalHom.IsSheafAux.appAt_toPresheafHom SheafOfModules.ihomSectionsEquivFamily_unit AlgebraicGeometry.Scheme.Modules.restrictHomEquivFamily_apply SheafOfModules.ihomEval_unit_app AlgebraicGeometry.Scheme.Modules.ihomEval_zero_right AlgebraicGeometry.Scheme.Modules.ihomEval_zero_left AlgebraicGeometry.Scheme.Modules.homOfFamily_app_apply SheafOfModules.unit_ihomSectionsEquivFamily AlgebraicGeometry.Scheme.Modules.familyOfHom_app AlgebraicGeometry.Scheme.Modules.restrictUnitIso_hom_app_apply AlgebraicGeometry.Scheme.Modules.restrictUnitIso_inv_app_apply
attribute [-simp] AlgebraicGeometry.Scheme.Modules.restrictHomOfFamily_app_apply AlgebraicGeometry.Scheme.Modules.restrictHomEquivFamily_symm_apply PresheafOfModules.freeεIso_hom_app PresheafOfModules.freeμIso_hom_app AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.sizeOf_spec AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U1 AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U0 TwoChartCech.Sections.mk.injEq TwoChartCech.Cover.mk.injEq TwoChartCech.GrothendieckComplex.mk.injEq TwoChartCech.Sections.mk.sizeOf_spec TwoChartCech.Cover.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r0_apply TwoChartCech.GrothendieckComplex.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r1_apply CoherentBaseChange.TwoTermComplex.mk.sizeOf_spec CoherentBaseChange.TwoTermComplex.mk.injEq AlgebraicGeometry.Scheme.Modules.glueComponent_glueMk AlgebraicGeometry.Scheme.Modules.UnitCocycle.mk.injEq AlgebraicGeometry.Scheme.Modules.UnitCocycle.mk.sizeOf_spec

set_option autoImplicit false

p2m_open "CategoryTheory AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_exists_isInvertible_pullback_iso_of_isOpenImmersion_of_uniqueFactorizationMonoid_stalk.AlgebraicGeometry TopologicalSpace"

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "IsOpenImmersion.lift Scheme.Modules.pullback Scheme.Opens.range_ι Scheme.Hom IsIntegral Scheme IsOpenImmersion Scheme.Modules.pullbackCongr Scheme.Hom.opensRange Scheme.Modules IsNoetherian Scheme.Opens IsOpenImmersion.lift_fac Scheme.Modules.pullbackComp Scheme.Modules.IsInvertible Scheme.Modules.IsInvertible.exists_locallyTrivial_opensRange_nonempty_pullback_iso Scheme.Modules.exists_mem_nonempty_pullback_inf_iso_unit_of_uniqueFactorizationMonoid_stalk Scheme.Modules.exists_locallyTrivial_sup_nonempty_pullback_iso_of_pullback_inf_iso_unit"
namespace Scheme
p2m_export "AlgebraicGeometry.Scheme" "ringCatSheaf Modules.pullback Opens.range_ι Hom Modules.pullbackCongr Hom.opensRange Modules Opens Modules.pullbackComp Modules.IsInvertible Modules.IsInvertible.exists_locallyTrivial_opensRange_nonempty_pullback_iso Modules.exists_mem_nonempty_pullback_inf_iso_unit_of_uniqueFactorizationMonoid_stalk Modules.exists_locallyTrivial_sup_nonempty_pullback_iso_of_pullback_inf_iso_unit"
namespace Modules
p2m_export "AlgebraicGeometry.Scheme.Modules" "pullback presheaf Hom pullbackCongr pullbackComp IsInvertible IsInvertible.exists_locallyTrivial_opensRange_nonempty_pullback_iso exists_mem_nonempty_pullback_inf_iso_unit_of_uniqueFactorizationMonoid_stalk exists_locallyTrivial_sup_nonempty_pullback_iso_of_pullback_inf_iso_unit"
namespace PicRestrSurj
p2m_open "AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme AlgebraicGeometry"

def LocTriv {X : Scheme.{0}} (𝓛 : X.Modules) (W : X.Opens) : Prop :=
  ∀ x ∈ W, ∃ U : X.Opens, x ∈ U ∧ U ≤ W ∧
    Nonempty ((Scheme.Modules.pullback U.ι).obj 𝓛 ≅ SheafOfModules.unit (U : Scheme.{0}).ringCatSheaf)

theorem isInvertible_of_locTriv_top {X : Scheme.{0}} {𝓛 : X.Modules} (h : LocTriv 𝓛 ⊤) :
    Scheme.Modules.IsInvertible 𝓛 :=
  ⟨fun x => by obtain ⟨U, hxU, -, hU⟩ := h x trivial; exact ⟨U, hxU, hU⟩⟩

theorem nonempty_pullback_iso_of_pullback_ι_iso {U X : Scheme.{0}} (j : U ⟶ X) [IsOpenImmersion j]
    (W : X.Opens) (hW : Scheme.Hom.opensRange j ≤ W) {𝓛 𝓛' : X.Modules}
    (e : (Scheme.Modules.pullback W.ι).obj 𝓛' ≅ (Scheme.Modules.pullback W.ι).obj 𝓛) :
    Nonempty ((Scheme.Modules.pullback j).obj 𝓛' ≅ (Scheme.Modules.pullback j).obj 𝓛) := by

  have hr : Set.range j.base ⊆ Set.range W.ι.base := by
    rw [Scheme.Opens.range_ι]; exact hW
  let j' : U ⟶ W := IsOpenImmersion.lift W.ι j hr
  have hj : j' ≫ W.ι = j := IsOpenImmersion.lift_fac W.ι j hr
  refine ⟨((Scheme.Modules.pullbackCongr hj).app 𝓛').symm ≪≫ ((Scheme.Modules.pullbackComp j' W.ι).app 𝓛').symm ≪≫
    (Scheme.Modules.pullback j').mapIso e ≪≫ (Scheme.Modules.pullbackComp j' W.ι).app 𝓛 ≪≫
    (Scheme.Modules.pullbackCongr hj).app 𝓛⟩

theorem main
    {X U : Scheme.{0}} [IsIntegral X] [IsNoetherian X]
    (hfact : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x))
    (j : U ⟶ X) [IsOpenImmersion j]
    (𝓛U : U.Modules) (h𝓛U : Scheme.Modules.IsInvertible 𝓛U) :
    ∃ 𝓛 : X.Modules, Scheme.Modules.IsInvertible 𝓛 ∧ Nonempty ((Scheme.Modules.pullback j).obj 𝓛 ≅ 𝓛U) := by
  classical

  let S : Set X.Opens := fun W => Scheme.Hom.opensRange j ≤ W ∧
    ∃ 𝓛 : X.Modules, LocTriv 𝓛 W ∧ Nonempty ((Scheme.Modules.pullback j).obj 𝓛 ≅ 𝓛U)

  have hS₀ : Scheme.Hom.opensRange j ∈ S := by
    obtain ⟨𝓛₀, h₀, e₀⟩ :=
      Scheme.Modules.IsInvertible.exists_locallyTrivial_opensRange_nonempty_pullback_iso j h𝓛U
    exact ⟨le_rfl, 𝓛₀, h₀, e₀⟩

  have hwf : WellFounded ((· > ·) : X.Opens → X.Opens → Prop) := by
    have : NoetherianSpace X := inferInstance
    exact wellFounded_gt
  obtain ⟨W, ⟨hjW, 𝓛, h𝓛, ⟨e𝓛⟩⟩, hmax⟩ := hwf.has_min S ⟨_, hS₀⟩
  by_cases htop : W = ⊤
  · subst htop
    exact ⟨𝓛, isInvertible_of_locTriv_top h𝓛, ⟨e𝓛⟩⟩
  ·
    obtain ⟨z, hz⟩ : ∃ z : X, z ∉ W := by
      by_contra h; push Not at h; exact htop (top_unique fun x _ => h x)
    obtain ⟨V, hzV, ⟨eV⟩⟩ :=
      Scheme.Modules.exists_mem_nonempty_pullback_inf_iso_unit_of_uniqueFactorizationMonoid_stalk W h𝓛 z (hfact z)
    obtain ⟨𝓛', h𝓛', ⟨e'⟩⟩ :=
      Scheme.Modules.exists_locallyTrivial_sup_nonempty_pullback_iso_of_pullback_inf_iso_unit W V h𝓛 ⟨eV⟩
    have hmem : W ⊔ V ∈ S := by
      refine ⟨hjW.trans le_sup_left, 𝓛', h𝓛', ?_⟩
      obtain ⟨e''⟩ := nonempty_pullback_iso_of_pullback_ι_iso j W hjW e'
      exact ⟨e'' ≪≫ e𝓛⟩
    have hlt : W ⊔ V > W := lt_of_le_of_ne le_sup_left (fun h => hz (h.symm ▸ (Opens.mem_sup.2 (Or.inr hzV))))
    exact absurd (hmax _ hmem) (not_not.2 hlt)

end AlgebraicGeometry.Scheme.Modules.PicRestrSurj

open CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry _root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_exists_isInvertible_pullback_iso_of_isOpenImmersion_of_uniqueFactorizationMonoid_stalk.AlgebraicGeometry in
theorem solution
    {X U : Scheme.{0}} [IsIntegral X] [IsNoetherian X]
    (hfact : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x))
    (j : U ⟶ X) [IsOpenImmersion j]
    (𝓛U : U.Modules) (h𝓛U : Scheme.Modules.IsInvertible 𝓛U) :
    ∃ 𝓛 : X.Modules, Scheme.Modules.IsInvertible 𝓛 ∧ Nonempty ((Scheme.Modules.pullback j).obj 𝓛 ≅ 𝓛U) :=
  AlgebraicGeometry.Scheme.Modules.PicRestrSurj.main hfact j 𝓛U h𝓛U
end S_AlgebraicGeometry_Scheme_Modules_IsInvertible_exists_isInvertible_pullback_iso_of_isOpenImmersion_of_uniqueFactorizationMonoid_stalk
end FermatProofs
end
section
attribute [-instance] PresheafOfModules.instMonoidalClosed PresheafOfModules.InternalHom.instModuleCarrierObjOppositeCommRingCatSubtypePiFamilyMemAddSubgroupNaturalFamilies PresheafOfModules.InternalHom.instModuleCarrierObjOppositeRingCatCompCommRingCatForget₂RingHomCarrierCarrierAbPresheaf PresheafOfModules.InternalHom.instSMulCarrierObjOppositeCommRingCatSubtypePiFamilyMemAddSubgroupNaturalFamilies AlgebraicGeometry.Scheme.PresheafOfModules.symmetricCategory SheafOfModules.instFaithfulRingSheafPModToPMod SheafOfModules.symmetricCategory AlgebraicGeometry.Scheme.PresheafOfModules.monoidalCategory AlgebraicGeometry.Scheme.PresheafOfModules.monoidalClosed SheafOfModules.instFullRingSheafPModToPMod SheafOfModules.monoidalCategory AlgebraicGeometry.Scheme.Modules.symmetricCategory SheafOfModules.monoidalClosed SheafOfModules.instIsLocalizationPModRingSheafSheafifyFunctorPresheafW SheafOfModules.sheafifyFunctor_monoidal AlgebraicGeometry.Scheme.Modules.monoidalClosed AlgebraicGeometry.instMonoidalPresheafOfModulesModulesSheafify AlgebraicGeometry.Scheme.Modules.monoidalCategory SheafOfModules.isIso_ihomModelToIhom PresheafOfModules.PullbackMonoidal.pullback_monoidal PresheafOfModules.PullbackMonoidal.isIso_δ PresheafOfModules.pushforward_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_η PresheafOfModules.free_monoidal PresheafOfModules.restrictScalars_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_pullback_oplax_tensorator PresheafOfModules.pullback_oplaxMonoidal PresheafOfModules.PullbackMonoidal.instPreservesColimitsOfSizeCompOppositeCommRingCatRingCatForget₂RingHomCarrierCarrierPb PresheafOfModules.pullback_monoidal' AlgebraicGeometry.Scheme.Modules.preservesBinaryProducts_opensMap AlgebraicGeometry.Scheme.Modules.pullback_monoidal AlgebraicGeometry.Scheme.Modules.sheafify_isLocalization' AlgebraicGeometry.Scheme.Modules.preservesTerminal_opensMap AlgebraicGeometry.Scheme.Modules.pullback₀_monoidal AlgebraicGeometry.Scheme.Modules.preservesFiniteProducts_opensMap AlgebraicGeometry.Scheme.Modules.instLiftingPresheafOfModulesSheafifyPresheafWOpensCarrierCarrierCommRingCatGrothendieckTopologyObjFunctorOppositeIsSheafSheafCompPullback₀Pullback TwoChartCech.Sections.M0_moduleA TwoChartCech.Sections.M1_module TwoChartCech.Cover.A01_algebra TwoChartCech.Cover.A0_algebra
attribute [-instance] TwoChartCech.Cover.A1_commRing TwoChartCech.Cover.A1_algebra TwoChartCech.Sections.M01_module TwoChartCech.Sections.M0_addCommGroup TwoChartCech.Sections.M0_tower TwoChartCech.Sections.M01_addCommGroup TwoChartCech.Cover.A0_commRing TwoChartCech.Sections.M1_tower TwoChartCech.Sections.M01_moduleA TwoChartCech.Sections.M0_module TwoChartCech.Sections.M1_moduleA TwoChartCech.Sections.M1_addCommGroup TwoChartCech.Cover.A01_commRing TwoChartCech.Sections.M01_tower CoherentBaseChange.TwoTermComplex.C0_module CoherentBaseChange.TwoTermComplex.C0_addCommGroup CoherentBaseChange.TwoTermComplex.C1_module CoherentBaseChange.TwoTermComplex.C1_addCommGroup CoherentBaseChange.TwoTermComplex.C0_free CoherentBaseChange.TwoTermComplex.C1_finite CoherentBaseChange.TwoTermComplex.C0_finite CoherentBaseChange.TwoTermComplex.C1_free AlgebraicGeometry.Scheme.Modules.GlueOfCocycle.instSMulCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensSubtypeForallMinMemAddSubgroupFamilies AlgebraicGeometry.Scheme.Modules.GlueOfCocycle.instModulePreGlue AlgebraicGeometry.Scheme.Modules.GlueOfCocycle.instModuleCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensSubtypeForallMinMemAddSubgroupFamilies
attribute [-simp] AlgebraicGeometry.Scheme.Modules.tensorSections_zero_right AlgebraicGeometry.Scheme.Modules.map_unitSection AlgebraicGeometry.Scheme.Modules.tensorSectionsBilin_apply AlgebraicGeometry.Scheme.Modules.tensorPowSection_zero AlgebraicGeometry.Scheme.Modules.tensorSections_zero_left PresheafOfModules.InternalHom.presheaf_map_apply PresheafOfModules.InternalHom.curryFamily_app PresheafOfModules.InternalHom.add_app PresheafOfModules.InternalHom.smul_app PresheafOfModules.InternalHom.zero_app PresheafOfModules.ihomObj_map_val PresheafOfModules.ihomFunctor_map PresheafOfModules.InternalHom.restrict_app PresheafOfModules.InternalHom.postcomp_app PresheafOfModules.InternalHom.neg_app PresheafOfModules.curry'_app_val PresheafOfModules.InternalHom.presheaf_obj PresheafOfModules.ihomFunctor_obj PresheafOfModules.ihomObj_obj PresheafOfModules.InternalHom.sub_app PresheafOfModules.ihomMap_app_val SheafOfModules.tensorUnit_eq AlgebraicGeometry.Scheme.Modules.tensorUnit_eq AlgebraicGeometry.Scheme.Modules.tensorPow_zero AlgebraicGeometry.Scheme.Modules.tensorPow_succ AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_neg AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_zero AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_sub AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_add PresheafOfModules.InternalHom.IsSheafAux.appAt_toPresheafHom SheafOfModules.ihomSectionsEquivFamily_unit AlgebraicGeometry.Scheme.Modules.restrictHomEquivFamily_apply SheafOfModules.ihomEval_unit_app AlgebraicGeometry.Scheme.Modules.ihomEval_zero_right AlgebraicGeometry.Scheme.Modules.ihomEval_zero_left AlgebraicGeometry.Scheme.Modules.homOfFamily_app_apply SheafOfModules.unit_ihomSectionsEquivFamily AlgebraicGeometry.Scheme.Modules.familyOfHom_app AlgebraicGeometry.Scheme.Modules.restrictUnitIso_hom_app_apply AlgebraicGeometry.Scheme.Modules.restrictUnitIso_inv_app_apply
attribute [-simp] AlgebraicGeometry.Scheme.Modules.restrictHomOfFamily_app_apply AlgebraicGeometry.Scheme.Modules.restrictHomEquivFamily_symm_apply PresheafOfModules.freeεIso_hom_app PresheafOfModules.freeμIso_hom_app AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.sizeOf_spec AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U1 AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U0 TwoChartCech.Sections.mk.injEq TwoChartCech.Cover.mk.injEq TwoChartCech.GrothendieckComplex.mk.injEq TwoChartCech.Sections.mk.sizeOf_spec TwoChartCech.Cover.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r0_apply TwoChartCech.GrothendieckComplex.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r1_apply CoherentBaseChange.TwoTermComplex.mk.sizeOf_spec CoherentBaseChange.TwoTermComplex.mk.injEq AlgebraicGeometry.Scheme.Modules.glueComponent_glueMk AlgebraicGeometry.Scheme.Modules.UnitCocycle.mk.injEq AlgebraicGeometry.Scheme.Modules.UnitCocycle.mk.sizeOf_spec

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem AlgebraicGeometry.Scheme.Modules.IsInvertible.exists_isInvertible_pullback_iso_of_isOpenImmersion_of_uniqueFactorizationMonoid_stalk
    {X U : Scheme.{0}} [IsIntegral X] [IsNoetherian X]
    (hfact : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x))
    (j : U ⟶ X) [IsOpenImmersion j]
    (𝓛U : U.Modules) (h𝓛U : Scheme.Modules.IsInvertible 𝓛U) :
    ∃ 𝓛 : X.Modules, Scheme.Modules.IsInvertible 𝓛 ∧ Nonempty ((Scheme.Modules.pullback j).obj 𝓛 ≅ 𝓛U) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_exists_isInvertible_pullback_iso_of_isOpenImmersion_of_uniqueFactorizationMonoid_stalk.solution
end
section
namespace FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_exists_isInvertible_pullback_iso_of_isDiscreteValuationRing
attribute [-instance] instTopologicallyFGOfFiniteType SheafOfModules.isIso_ihomModelToIhom PresheafOfModules.PullbackMonoidal.pullback_monoidal PresheafOfModules.PullbackMonoidal.isIso_δ PresheafOfModules.pushforward_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_η PresheafOfModules.free_monoidal PresheafOfModules.restrictScalars_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_pullback_oplax_tensorator PresheafOfModules.pullback_oplaxMonoidal PresheafOfModules.PullbackMonoidal.instPreservesColimitsOfSizeCompOppositeCommRingCatRingCatForget₂RingHomCarrierCarrierPb PresheafOfModules.pullback_monoidal' AlgebraicGeometry.Scheme.Modules.preservesBinaryProducts_opensMap AlgebraicGeometry.Scheme.Modules.pullback_monoidal AlgebraicGeometry.Scheme.Modules.sheafify_isLocalization' AlgebraicGeometry.Scheme.Modules.preservesTerminal_opensMap AlgebraicGeometry.Scheme.Modules.pullback₀_monoidal AlgebraicGeometry.Scheme.Modules.preservesFiniteProducts_opensMap AlgebraicGeometry.Scheme.Modules.instLiftingPresheafOfModulesSheafifyPresheafWOpensCarrierCarrierCommRingCatGrothendieckTopologyObjFunctorOppositeIsSheafSheafCompPullback₀Pullback TwoChartCech.Sections.M0_moduleA TwoChartCech.Sections.M1_module TwoChartCech.Cover.A01_algebra TwoChartCech.Cover.A0_algebra TwoChartCech.Cover.A1_commRing TwoChartCech.Cover.A1_algebra TwoChartCech.Sections.M01_module TwoChartCech.Sections.M0_addCommGroup TwoChartCech.Sections.M0_tower TwoChartCech.Sections.M01_addCommGroup TwoChartCech.Cover.A0_commRing TwoChartCech.Sections.M1_tower TwoChartCech.Sections.M01_moduleA TwoChartCech.Sections.M0_module TwoChartCech.Sections.M1_moduleA TwoChartCech.Sections.M1_addCommGroup TwoChartCech.Cover.A01_commRing TwoChartCech.Sections.M01_tower CoherentBaseChange.TwoTermComplex.C0_module CoherentBaseChange.TwoTermComplex.C0_addCommGroup CoherentBaseChange.TwoTermComplex.C1_module
attribute [-instance] CoherentBaseChange.TwoTermComplex.C1_addCommGroup CoherentBaseChange.TwoTermComplex.C0_free CoherentBaseChange.TwoTermComplex.C1_finite CoherentBaseChange.TwoTermComplex.C0_finite CoherentBaseChange.TwoTermComplex.C1_free AlgebraicGeometry.Scheme.Modules.GlueOfCocycle.instSMulCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensSubtypeForallMinMemAddSubgroupFamilies AlgebraicGeometry.Scheme.Modules.GlueOfCocycle.instModulePreGlue AlgebraicGeometry.Scheme.Modules.GlueOfCocycle.instModuleCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensSubtypeForallMinMemAddSubgroupFamilies
attribute [-simp] RegularLocalRingQuotientAscent.dualNumberFst_apply AlgebraicGeometry.Scheme.Modules.tensorSections_zero_right AlgebraicGeometry.Scheme.Modules.map_unitSection AlgebraicGeometry.Scheme.Modules.tensorSectionsBilin_apply AlgebraicGeometry.Scheme.Modules.tensorPowSection_zero AlgebraicGeometry.Scheme.Modules.tensorSections_zero_left AlgebraicGeometry.Scheme.Modules.tensorPow_zero AlgebraicGeometry.Scheme.Modules.tensorPow_succ AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_neg AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_zero AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_sub AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_add PresheafOfModules.InternalHom.IsSheafAux.appAt_toPresheafHom SheafOfModules.ihomSectionsEquivFamily_unit AlgebraicGeometry.Scheme.Modules.restrictHomEquivFamily_apply SheafOfModules.ihomEval_unit_app AlgebraicGeometry.Scheme.Modules.ihomEval_zero_right AlgebraicGeometry.Scheme.Modules.ihomEval_zero_left AlgebraicGeometry.Scheme.Modules.homOfFamily_app_apply SheafOfModules.unit_ihomSectionsEquivFamily AlgebraicGeometry.Scheme.Modules.familyOfHom_app AlgebraicGeometry.Scheme.Modules.restrictUnitIso_hom_app_apply AlgebraicGeometry.Scheme.Modules.restrictUnitIso_inv_app_apply AlgebraicGeometry.Scheme.Modules.restrictHomOfFamily_app_apply AlgebraicGeometry.Scheme.Modules.restrictHomEquivFamily_symm_apply PresheafOfModules.freeεIso_hom_app PresheafOfModules.freeμIso_hom_app AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.sizeOf_spec AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U1 AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U0 TwoChartCech.Sections.mk.injEq TwoChartCech.Cover.mk.injEq TwoChartCech.GrothendieckComplex.mk.injEq TwoChartCech.Sections.mk.sizeOf_spec TwoChartCech.Cover.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r0_apply TwoChartCech.GrothendieckComplex.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r1_apply CoherentBaseChange.TwoTermComplex.mk.sizeOf_spec
attribute [-simp] CoherentBaseChange.TwoTermComplex.mk.injEq AlgebraicGeometry.Scheme.Modules.glueComponent_glueMk AlgebraicGeometry.Scheme.Modules.UnitCocycle.mk.injEq AlgebraicGeometry.Scheme.Modules.UnitCocycle.mk.sizeOf_spec

set_option autoImplicit false

p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation"

theorem solution
    (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (KK : Type) [Field KK] [Algebra R KK] [IsFractionRing R KK]
    {A AK : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of R)) (hA : AbelianSchemePropertyBundle R f)
    (fK : AK ⟶ Spec (CommRingCat.of KK)) (gK : AK ⟶ A) (hgK : IsPullback gK fK f (Spec.map (CommRingCat.ofHom (algebraMap R KK))))
    (𝓛K : AK.Modules) (h𝓛K : Scheme.Modules.IsInvertible 𝓛K) :
    ∃ 𝓛 : A.Modules, Scheme.Modules.IsInvertible 𝓛 ∧ Nonempty ((Scheme.Modules.pullback gK).obj 𝓛 ≅ 𝓛K) := by
  haveI : Smooth f := hA.smooth
  haveI : IsProper f := hA.proper

  have hreg : ∀ x : A, IsRegularLocalRing (A.presheaf.stalk x) := fun x =>
    AlgebraicGeometry.Smooth.isRegularLocalRing_stalk_of_isDiscreteValuationRing R f x
  have hdom : ∀ x : A, IsDomain (A.presheaf.stalk x) := fun x => by
    haveI := hreg x; exact IsRegularLocalRing.isDomain _

  haveI : IsLocallyNoetherian A := LocallyOfFiniteType.isLocallyNoetherian f
  haveI : CompactSpace A := QuasiCompact.compactSpace_of_compactSpace f
  haveI : IsNoetherian A := ⟨⟩

  haveI : ConnectedSpace A := by
    rw [connectedSpace_iff_univ]
    have exists_place_above₆ : ∀ s : ↥(Spec (CommRingCat.of R)), _root_.IsConnected ((⇑f) ⁻¹' {s}) := fun s => hA.connectedFibres s
    have hsurj : Function.Surjective (⇑f) := fun s => by
      obtain ⟨a, ha⟩ := (exists_place_above₆ s).nonempty
      exact ⟨a, ha⟩
    have hq : Topology.IsQuotientMap (⇑f) := (f.isClosedMap).isQuotientMap f.continuous hsurj
    have h := Topology.IsCoinducing.isConnected_preimage_of_isClosed exists_place_above₆ hq.isCoinducing isClosed_univ isConnected_univ
    rwa [Set.preimage_univ] at h
  haveI : IsIntegral A :=
    AlgebraicGeometry.isIntegral_of_isLocallyNoetherian_of_connectedSpace_of_forall_isDomain_stalk A hdom
  have hfact : ∀ x : A, UniqueFactorizationMonoid (A.presheaf.stalk x) := fun x => by
    haveI := AlgebraicGeometry.Scheme.isRegularRing_stalk_of_forall_isRegularLocalRing_stalk hreg x
    exact IsRegularRing.uniqueFactorizationMonoid_of_isLocalRing _

  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  haveI : IsLocalization.Away ϖ KK := by
    refine (IsLocalization.iff_of_le_of_exists_dvd (M := Submonoid.powers ϖ) (S := KK) (nonZeroDivisors R) ?_ ?_).mpr
      (show IsLocalization (nonZeroDivisors R) KK from inferInstance)
    · exact Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hϖ.ne_zero)
    · intro n hn
      have hn0 : n ≠ 0 := nonZeroDivisors.ne_zero hn
      obtain ⟨m, u, hm⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hn0 hϖ
      exact ⟨ϖ ^ m, ⟨m, rfl⟩, ⟨↑u⁻¹, by rw [hm, mul_comm (↑u : R), mul_assoc, Units.mul_inv, mul_one]⟩⟩
  have hopen : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap R KK))) :=
    IsOpenImmersion.of_isLocalization ϖ
  haveI : IsOpenImmersion gK := MorphismProperty.of_isPullback hgK.flip hopen
  exact Scheme.Modules.IsInvertible.exists_isInvertible_pullback_iso_of_isOpenImmersion_of_uniqueFactorizationMonoid_stalk
    hfact gK 𝓛K h𝓛K
end S_GoodReductionJacobian_AbelianSchemePropertyBundle_exists_isInvertible_pullback_iso_of_isDiscreteValuationRing
end FermatProofs
end
section
attribute [-instance] instTopologicallyFGOfFiniteType SheafOfModules.isIso_ihomModelToIhom PresheafOfModules.PullbackMonoidal.pullback_monoidal PresheafOfModules.PullbackMonoidal.isIso_δ PresheafOfModules.pushforward_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_η PresheafOfModules.free_monoidal PresheafOfModules.restrictScalars_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_pullback_oplax_tensorator PresheafOfModules.pullback_oplaxMonoidal PresheafOfModules.PullbackMonoidal.instPreservesColimitsOfSizeCompOppositeCommRingCatRingCatForget₂RingHomCarrierCarrierPb PresheafOfModules.pullback_monoidal' AlgebraicGeometry.Scheme.Modules.preservesBinaryProducts_opensMap AlgebraicGeometry.Scheme.Modules.pullback_monoidal AlgebraicGeometry.Scheme.Modules.sheafify_isLocalization' AlgebraicGeometry.Scheme.Modules.preservesTerminal_opensMap AlgebraicGeometry.Scheme.Modules.pullback₀_monoidal AlgebraicGeometry.Scheme.Modules.preservesFiniteProducts_opensMap AlgebraicGeometry.Scheme.Modules.instLiftingPresheafOfModulesSheafifyPresheafWOpensCarrierCarrierCommRingCatGrothendieckTopologyObjFunctorOppositeIsSheafSheafCompPullback₀Pullback TwoChartCech.Sections.M0_moduleA TwoChartCech.Sections.M1_module TwoChartCech.Cover.A01_algebra TwoChartCech.Cover.A0_algebra TwoChartCech.Cover.A1_commRing TwoChartCech.Cover.A1_algebra TwoChartCech.Sections.M01_module TwoChartCech.Sections.M0_addCommGroup TwoChartCech.Sections.M0_tower TwoChartCech.Sections.M01_addCommGroup TwoChartCech.Cover.A0_commRing TwoChartCech.Sections.M1_tower TwoChartCech.Sections.M01_moduleA TwoChartCech.Sections.M0_module TwoChartCech.Sections.M1_moduleA TwoChartCech.Sections.M1_addCommGroup TwoChartCech.Cover.A01_commRing TwoChartCech.Sections.M01_tower CoherentBaseChange.TwoTermComplex.C0_module CoherentBaseChange.TwoTermComplex.C0_addCommGroup CoherentBaseChange.TwoTermComplex.C1_module
attribute [-instance] CoherentBaseChange.TwoTermComplex.C1_addCommGroup CoherentBaseChange.TwoTermComplex.C0_free CoherentBaseChange.TwoTermComplex.C1_finite CoherentBaseChange.TwoTermComplex.C0_finite CoherentBaseChange.TwoTermComplex.C1_free AlgebraicGeometry.Scheme.Modules.GlueOfCocycle.instSMulCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensSubtypeForallMinMemAddSubgroupFamilies AlgebraicGeometry.Scheme.Modules.GlueOfCocycle.instModulePreGlue AlgebraicGeometry.Scheme.Modules.GlueOfCocycle.instModuleCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensSubtypeForallMinMemAddSubgroupFamilies
attribute [-simp] RegularLocalRingQuotientAscent.dualNumberFst_apply AlgebraicGeometry.Scheme.Modules.tensorSections_zero_right AlgebraicGeometry.Scheme.Modules.map_unitSection AlgebraicGeometry.Scheme.Modules.tensorSectionsBilin_apply AlgebraicGeometry.Scheme.Modules.tensorPowSection_zero AlgebraicGeometry.Scheme.Modules.tensorSections_zero_left AlgebraicGeometry.Scheme.Modules.tensorPow_zero AlgebraicGeometry.Scheme.Modules.tensorPow_succ AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_neg AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_zero AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_sub AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_add PresheafOfModules.InternalHom.IsSheafAux.appAt_toPresheafHom SheafOfModules.ihomSectionsEquivFamily_unit AlgebraicGeometry.Scheme.Modules.restrictHomEquivFamily_apply SheafOfModules.ihomEval_unit_app AlgebraicGeometry.Scheme.Modules.ihomEval_zero_right AlgebraicGeometry.Scheme.Modules.ihomEval_zero_left AlgebraicGeometry.Scheme.Modules.homOfFamily_app_apply SheafOfModules.unit_ihomSectionsEquivFamily AlgebraicGeometry.Scheme.Modules.familyOfHom_app AlgebraicGeometry.Scheme.Modules.restrictUnitIso_hom_app_apply AlgebraicGeometry.Scheme.Modules.restrictUnitIso_inv_app_apply AlgebraicGeometry.Scheme.Modules.restrictHomOfFamily_app_apply AlgebraicGeometry.Scheme.Modules.restrictHomEquivFamily_symm_apply PresheafOfModules.freeεIso_hom_app PresheafOfModules.freeμIso_hom_app AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.sizeOf_spec AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U1 AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U0 TwoChartCech.Sections.mk.injEq TwoChartCech.Cover.mk.injEq TwoChartCech.GrothendieckComplex.mk.injEq TwoChartCech.Sections.mk.sizeOf_spec TwoChartCech.Cover.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r0_apply TwoChartCech.GrothendieckComplex.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r1_apply CoherentBaseChange.TwoTermComplex.mk.sizeOf_spec
attribute [-simp] CoherentBaseChange.TwoTermComplex.mk.injEq AlgebraicGeometry.Scheme.Modules.glueComponent_glueMk AlgebraicGeometry.Scheme.Modules.UnitCocycle.mk.injEq AlgebraicGeometry.Scheme.Modules.UnitCocycle.mk.sizeOf_spec

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation

theorem GoodReductionJacobian.AbelianSchemePropertyBundle.exists_isInvertible_pullback_iso_of_isDiscreteValuationRing
    (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (KK : Type) [Field KK] [Algebra R KK] [IsFractionRing R KK]
    {A AK : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of R)) (hA : AbelianSchemePropertyBundle R f)
    (fK : AK ⟶ Spec (CommRingCat.of KK)) (gK : AK ⟶ A) (hgK : IsPullback gK fK f (Spec.map (CommRingCat.ofHom (algebraMap R KK))))
    (𝓛K : AK.Modules) (h𝓛K : Scheme.Modules.IsInvertible 𝓛K) :
    ∃ 𝓛 : A.Modules, Scheme.Modules.IsInvertible 𝓛 ∧ Nonempty ((Scheme.Modules.pullback gK).obj 𝓛 ≅ 𝓛K) := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_exists_isInvertible_pullback_iso_of_isDiscreteValuationRing.solution
end
