import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheavesOfModules.LocallyFreeOfRank
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheafOfModules.Monoidal
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheavesOfModules.PullbackMonoidal
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheavesOfModules.ProjectionMorphism
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ModuleBaseChange.ProjectionFormulaFree
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ModuleBaseChange.ProjectionFormulaRestrict
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.SheavesOfModules.IsomorphismLocal
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheavesOfModules.IdealSheafModule
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.SheavesOfModules.EpiLocallySurjective
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.IdealSheaves.TensorInclusionMono
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.RelativePicard.Functor
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.CechCohomology.TwoAffineOpenCover
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AlgebraicGeometry.TwoChartCechSections
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.TwoAffineOpenCover.GlobalSectionsH0
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.CechCohomology.OrderedAffineCover
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ModulePresheaf.OfModules
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheavesOfModules.SectionsTensor
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.SheavesOfModules.MonoInjective
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.SheavesOfModules.SectionsLeftExact
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.SheavesOfModules.OpenImmersionUnit
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.CechCohomology.QuasicoherentExactness
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.CoherentSheaves.LocallyTrivialQuasicoherent
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Frames.ExistsFrame
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Frames.Trivialisation
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AlgebraicCurve.RelativeCartierDivisor
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.CechCohomology.TwoChartCech
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.LocallyFree.RankOneIffInvertible
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.InvertibleSheafTensor.Tensor
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.InvertibleIdealSheaves.InverseModuleInvertible
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.InvertibleIdealSheaves.ModuleInvertible
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.InvertibleSheafTensor.Dual
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.TwoAffineOpenCover.CohomologyOfIso
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.CechFiniteness.LocallyTrivial
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.CechFiniteness.TwoAffineCover
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_Modules_nonempty_pushforward_unit_tensor_iso_pushforward_pullback_of_isClosedImmersion
attribute [-instance] SheafOfModules.isIso_ihomModelToIhom
attribute [-simp] AlgebraicGeometry.Scheme.Modules.tensorPow_zero AlgebraicGeometry.Scheme.Modules.tensorPow_succ AlgebraicGeometry.Scheme.Modules.tensorSections_zero_right AlgebraicGeometry.Scheme.Modules.map_unitSection AlgebraicGeometry.Scheme.Modules.tensorSectionsBilin_apply AlgebraicGeometry.Scheme.Modules.tensorPowSection_zero AlgebraicGeometry.Scheme.Modules.tensorSections_zero_left AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_neg AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_zero AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_sub AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_add PresheafOfModules.InternalHom.IsSheafAux.appAt_toPresheafHom SheafOfModules.ihomSectionsEquivFamily_unit AlgebraicGeometry.Scheme.Modules.restrictHomEquivFamily_apply SheafOfModules.ihomEval_unit_app AlgebraicGeometry.Scheme.Modules.ihomEval_zero_right AlgebraicGeometry.Scheme.Modules.ihomEval_zero_left AlgebraicGeometry.Scheme.Modules.homOfFamily_app_apply SheafOfModules.unit_ihomSectionsEquivFamily AlgebraicGeometry.Scheme.Modules.familyOfHom_app AlgebraicGeometry.Scheme.Modules.restrictUnitIso_hom_app_apply AlgebraicGeometry.Scheme.Modules.restrictUnitIso_inv_app_apply AlgebraicGeometry.Scheme.Modules.restrictHomOfFamily_app_apply AlgebraicGeometry.Scheme.Modules.restrictHomEquivFamily_symm_apply

set_option autoImplicit false

universe u

p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry"

theorem solution
    {Z X : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i] {n : ℕ} (F : X.Modules)
    (hF : Scheme.Modules.IsLocallyFreeOfRank n F) :
    Nonempty ((Scheme.Modules.pushforward i).obj (𝟙_ Z.Modules) ⊗ F ≅
      (Scheme.Modules.pushforward i).obj ((Scheme.Modules.pullback i).obj F)) := by
  haveI : IsIso (Scheme.Modules.projectionMorphism i F) :=
    Scheme.Modules.Hom.isIso_of_forall_exists_isIso_pullback_map _ (fun x => by
      obtain ⟨U, hx, ⟨e⟩⟩ := hF.exists_trivialization x
      exact ⟨U, hx, (Scheme.Modules.isIso_pullback_map_projectionMorphism_iff i F U).mpr
        (Scheme.Modules.isIso_projectionMorphism_of_iso_free (i ∣_ U) _ e)⟩)
  exact ⟨asIso (Scheme.Modules.projectionMorphism i F)⟩
end S_AlgebraicGeometry_Scheme_Modules_nonempty_pushforward_unit_tensor_iso_pushforward_pullback_of_isClosedImmersion
end FermatProofs
end
section
attribute [-instance] AlgebraicGeometry.Scheme.Modules.preservesBinaryProducts_opensMap AlgebraicGeometry.Scheme.Modules.pullback_monoidal AlgebraicGeometry.Scheme.Modules.sheafify_isLocalization' AlgebraicGeometry.Scheme.Modules.preservesTerminal_opensMap AlgebraicGeometry.Scheme.Modules.pullback₀_monoidal AlgebraicGeometry.Scheme.Modules.preservesFiniteProducts_opensMap AlgebraicGeometry.Scheme.Modules.instLiftingPresheafOfModulesSheafifyPresheafWOpensCarrierCarrierCommRingCatGrothendieckTopologyObjFunctorOppositeIsSheafSheafCompPullback₀Pullback PresheafOfModules.PullbackMonoidal.pullback_monoidal PresheafOfModules.PullbackMonoidal.isIso_δ PresheafOfModules.pushforward_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_η PresheafOfModules.free_monoidal PresheafOfModules.restrictScalars_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_pullback_oplax_tensorator PresheafOfModules.pullback_oplaxMonoidal PresheafOfModules.PullbackMonoidal.instPreservesColimitsOfSizeCompOppositeCommRingCatRingCatForget₂RingHomCarrierCarrierPb PresheafOfModules.pullback_monoidal' SheafOfModules.isIso_ihomModelToIhom
attribute [-simp] PresheafOfModules.freeεIso_hom_app PresheafOfModules.freeμIso_hom_app AlgebraicGeometry.Scheme.Modules.tensorPow_zero AlgebraicGeometry.Scheme.Modules.tensorPow_succ AlgebraicGeometry.Scheme.Modules.tensorSections_zero_right AlgebraicGeometry.Scheme.Modules.map_unitSection AlgebraicGeometry.Scheme.Modules.tensorSectionsBilin_apply AlgebraicGeometry.Scheme.Modules.tensorPowSection_zero AlgebraicGeometry.Scheme.Modules.tensorSections_zero_left AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_neg AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_zero AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_sub AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_add PresheafOfModules.InternalHom.IsSheafAux.appAt_toPresheafHom SheafOfModules.ihomSectionsEquivFamily_unit AlgebraicGeometry.Scheme.Modules.restrictHomEquivFamily_apply SheafOfModules.ihomEval_unit_app AlgebraicGeometry.Scheme.Modules.ihomEval_zero_right AlgebraicGeometry.Scheme.Modules.ihomEval_zero_left AlgebraicGeometry.Scheme.Modules.homOfFamily_app_apply SheafOfModules.unit_ihomSectionsEquivFamily AlgebraicGeometry.Scheme.Modules.familyOfHom_app AlgebraicGeometry.Scheme.Modules.restrictUnitIso_hom_app_apply AlgebraicGeometry.Scheme.Modules.restrictUnitIso_inv_app_apply AlgebraicGeometry.Scheme.Modules.restrictHomOfFamily_app_apply AlgebraicGeometry.Scheme.Modules.restrictHomEquivFamily_symm_apply

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry

theorem AlgebraicGeometry.Scheme.Modules.nonempty_pushforward_unit_tensor_iso_pushforward_pullback_of_isClosedImmersion
    {Z X : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i] {n : ℕ} (F : X.Modules)
    (hF : Scheme.Modules.IsLocallyFreeOfRank n F) :
    Nonempty ((Scheme.Modules.pushforward i).obj (𝟙_ Z.Modules) ⊗ F ≅
      (Scheme.Modules.pushforward i).obj ((Scheme.Modules.pullback i).obj F)) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_nonempty_pushforward_unit_tensor_iso_pushforward_pullback_of_isClosedImmersion.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_Modules_exists_shortExact_ker_module_tensor_of_isClosedImmersion
attribute [-instance] AlgebraicGeometry.Scheme.Modules.preservesBinaryProducts_opensMap AlgebraicGeometry.Scheme.Modules.pullback_monoidal AlgebraicGeometry.Scheme.Modules.sheafify_isLocalization' AlgebraicGeometry.Scheme.Modules.preservesTerminal_opensMap AlgebraicGeometry.Scheme.Modules.pullback₀_monoidal AlgebraicGeometry.Scheme.Modules.preservesFiniteProducts_opensMap AlgebraicGeometry.Scheme.Modules.instLiftingPresheafOfModulesSheafifyPresheafWOpensCarrierCarrierCommRingCatGrothendieckTopologyObjFunctorOppositeIsSheafSheafCompPullback₀Pullback PresheafOfModules.PullbackMonoidal.pullback_monoidal PresheafOfModules.PullbackMonoidal.isIso_δ PresheafOfModules.pushforward_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_η PresheafOfModules.free_monoidal PresheafOfModules.restrictScalars_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_pullback_oplax_tensorator PresheafOfModules.pullback_oplaxMonoidal PresheafOfModules.PullbackMonoidal.instPreservesColimitsOfSizeCompOppositeCommRingCatRingCatForget₂RingHomCarrierCarrierPb PresheafOfModules.pullback_monoidal' SheafOfModules.isIso_ihomModelToIhom
attribute [-simp] PresheafOfModules.freeεIso_hom_app PresheafOfModules.freeμIso_hom_app AlgebraicGeometry.Scheme.Modules.tensorPow_zero AlgebraicGeometry.Scheme.Modules.tensorPow_succ AlgebraicGeometry.Scheme.Modules.tensorSections_zero_right AlgebraicGeometry.Scheme.Modules.map_unitSection AlgebraicGeometry.Scheme.Modules.tensorSectionsBilin_apply AlgebraicGeometry.Scheme.Modules.tensorPowSection_zero AlgebraicGeometry.Scheme.Modules.tensorSections_zero_left AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_neg AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_zero AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_sub AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_add PresheafOfModules.InternalHom.IsSheafAux.appAt_toPresheafHom SheafOfModules.ihomSectionsEquivFamily_unit AlgebraicGeometry.Scheme.Modules.restrictHomEquivFamily_apply SheafOfModules.ihomEval_unit_app AlgebraicGeometry.Scheme.Modules.ihomEval_zero_right AlgebraicGeometry.Scheme.Modules.ihomEval_zero_left AlgebraicGeometry.Scheme.Modules.homOfFamily_app_apply SheafOfModules.unit_ihomSectionsEquivFamily AlgebraicGeometry.Scheme.Modules.familyOfHom_app AlgebraicGeometry.Scheme.Modules.restrictUnitIso_hom_app_apply AlgebraicGeometry.Scheme.Modules.restrictUnitIso_inv_app_apply AlgebraicGeometry.Scheme.Modules.restrictHomOfFamily_app_apply AlgebraicGeometry.Scheme.Modules.restrictHomEquivFamily_symm_apply

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 1600000
set_option maxHeartbeats 6400000

universe u

p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_Scheme_Modules_exists_shortExact_ker_module_tensor_of_isClosedImmersion.AlgebraicGeometry Opposite TopologicalSpace"

namespace AlgebraicGeometry p2m_export "AlgebraicGeometry" "Scheme.Modules.pushforwardCongr Scheme.Modules.pushforward Scheme.Modules.pushforwardComp Scheme.Modules.pullback Scheme.Modules.presheaf Scheme.Modules.pushforwardId Scheme.Modules.Hom Scheme Scheme.IdealSheafData.ker_subschemeι IsClosedImmersion Scheme.Modules.pullbackCongr IsClosedImmersion.lift IsClosedImmersion.lift_fac Scheme.Modules.pullbackPushforwardAdjunction Scheme.isBasis_affineOpens isClosedImmersion_iff_isAffineHom Scheme.Modules Scheme.IdealSheafData Scheme.Modules.pullbackComp Scheme.Modules.IsLocallyFreeOfRank Scheme.Modules.Hom.epi_iff_locallySurjective Scheme.Modules.nonempty_pushforward_unit_tensor_iso_pushforward_pullback_of_isClosedImmersion" namespace Scheme p2m_export "AlgebraicGeometry.Scheme" "Modules.pushforwardCongr ringCatSheaf Modules.pushforward Modules.pushforwardComp Modules.pullback Hom mk Modules.presheaf Modules.pushforwardId Modules.Hom IdealSheafData.ker_subschemeι Modules.pullbackCongr Modules.pullbackPushforwardAdjunction isBasis_affineOpens Modules Opens IdealSheafData Modules.pullbackComp Modules.IsLocallyFreeOfRank Modules.Hom.epi_iff_locallySurjective Modules.nonempty_pushforward_unit_tensor_iso_pushforward_pullback_of_isClosedImmersion" namespace IdealSheafData p2m_export "AlgebraicGeometry.Scheme.IdealSheafData" "mk map subscheme ker_subschemeι map_comp inclusion subschemeι module moduleι mono_whiskerLeft_moduleIota" end AlgebraicGeometry.Scheme.IdealSheafData
namespace AlgebraicGeometry.Scheme.IdealSheafData
p2m_open_scoped "AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.IdealSheafData" in

private noncomputable def _root_.AlgebraicGeometry.Scheme.IdealSheafData.uMod {X : Scheme.{u}} (I : X.IdealSheafData) :
    ((𝟙_ X.Modules : X.Modules) ⟶
      ((Scheme.Modules.pushforward I.subschemeι).obj (𝟙_ I.subscheme.Modules) : X.Modules)) :=
  I.subschemeι.unitToPushforwardUnit

end AlgebraicGeometry.Scheme.IdealSheafData
p2m_export "" "AlgebraicGeometry.Scheme.IdealSheafData.uMod"
namespace AlgebraicGeometry.Scheme.IdealSheafData
p2m_open_scoped "AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.IdealSheafData" in
private theorem _root_.AlgebraicGeometry.Scheme.IdealSheafData.moduleι_comp_uMod {X : Scheme.{u}} (I : X.IdealSheafData) :
    I.moduleι ≫ I.uMod = 0 :=
  kernel.condition I.subschemeι.unitToPushforwardUnit

end AlgebraicGeometry.Scheme.IdealSheafData
p2m_export "" "AlgebraicGeometry.Scheme.IdealSheafData.moduleι_comp_uMod"
namespace AlgebraicGeometry.Scheme.IdealSheafData
p2m_open_scoped "AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.IdealSheafData" in

private theorem _root_.AlgebraicGeometry.Scheme.IdealSheafData.mono_moduleι' {X : Scheme.{u}} (I : X.IdealSheafData) :
    Mono I.moduleι :=
  ⟨fun g g' w => (cancel_mono (kernel.ι I.subschemeι.unitToPushforwardUnit)).mp w⟩

end AlgebraicGeometry.Scheme.IdealSheafData
p2m_export "" "AlgebraicGeometry.Scheme.IdealSheafData.mono_moduleι'"
namespace AlgebraicGeometry.Scheme.IdealSheafData
p2m_open_scoped "AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.IdealSheafData" in
private theorem _root_.AlgebraicGeometry.Scheme.IdealSheafData.epi_uMod
    {X : Scheme.{u}} (I : X.IdealSheafData) : Epi I.uMod := by
  refine (AlgebraicGeometry.Scheme.Modules.Hom.epi_iff_locallySurjective _).mpr ?_
  intro U s x hxU
  obtain ⟨V, hV, hxV, hVU⟩ := (Opens.isBasis_iff_nbhd.mp (Scheme.isBasis_affineOpens X)) hxU
  refine ⟨V, hVU, hxV, ?_⟩
  have hsurj := (isClosedImmersion_iff_isAffineHom.mp (inferInstance : IsClosedImmersion I.subschemeι)).2 V hV
  obtain ⟨a, ha⟩ := hsurj ((Scheme.Modules.presheaf ((SheafOfModules.pushforward I.subschemeι.toRingCatSheafHom).obj
    (SheafOfModules.unit I.subscheme.ringCatSheaf))).map (homOfLE hVU).op s)
  exact ⟨a, ha⟩

end AlgebraicGeometry.Scheme.IdealSheafData
p2m_export "" "AlgebraicGeometry.Scheme.IdealSheafData.epi_uMod"
namespace AlgebraicGeometry.Scheme.IdealSheafData
p2m_open_scoped "AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.IdealSheafData" in

private noncomputable def _root_.AlgebraicGeometry.Scheme.IdealSheafData.unitSeq {X : Scheme.{u}} (I : X.IdealSheafData) :
    ShortComplex X.Modules :=
  ShortComplex.mk I.moduleι I.uMod I.moduleι_comp_uMod

end AlgebraicGeometry.Scheme.IdealSheafData
p2m_export "" "AlgebraicGeometry.Scheme.IdealSheafData.unitSeq"
namespace AlgebraicGeometry.Scheme.IdealSheafData
p2m_open_scoped "AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.IdealSheafData" in
private theorem _root_.AlgebraicGeometry.Scheme.IdealSheafData.shortExact_unitSeq
    {X : Scheme.{u}} (I : X.IdealSheafData) : I.unitSeq.ShortExact := by
  haveI := I.epi_uMod
  haveI := I.mono_moduleι'
  refine ShortComplex.ShortExact.mk' ?_ (by change Mono I.moduleι; infer_instance) (by change Epi I.uMod; infer_instance)
  exact ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel I.subschemeι.unitToPushforwardUnit)

end AlgebraicGeometry.Scheme.IdealSheafData
p2m_export "" "AlgebraicGeometry.Scheme.IdealSheafData.shortExact_unitSeq"
namespace AlgebraicGeometry.Scheme.IdealSheafData
p2m_open_scoped "AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.IdealSheafData" in

private noncomputable def _root_.AlgebraicGeometry.Scheme.IdealSheafData.tensorSeq {X : Scheme.{u}} (I : X.IdealSheafData)
    (F : X.Modules) : ShortComplex X.Modules :=
  ShortComplex.mk (F ◁ I.moduleι) (F ◁ I.uMod)
    (by
      change (tensorLeft F).map _ ≫ (tensorLeft F).map _ = 0
      rw [← Functor.map_comp, I.moduleι_comp_uMod]
      exact Functor.map_zero _ _ _)

end AlgebraicGeometry.Scheme.IdealSheafData
p2m_export "" "AlgebraicGeometry.Scheme.IdealSheafData.tensorSeq"
namespace AlgebraicGeometry.Scheme.IdealSheafData
p2m_open_scoped "AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.IdealSheafData" in
private theorem _root_.AlgebraicGeometry.Scheme.IdealSheafData.shortExact_tensorSeq {X : Scheme.{u}} (I : X.IdealSheafData)
    {n : ℕ} (F : X.Modules) (hF : Scheme.Modules.IsLocallyFreeOfRank n F) :
    (I.tensorSeq F).ShortExact := by
  haveI := I.mono_whiskerLeft_moduleIota F hF
  haveI := I.epi_uMod
  let G : X.Modules ⥤ X.Modules := tensorLeft F

  have hcok : IsColimit (CokernelCofork.ofπ (I.tensorSeq F).g (I.tensorSeq F).zero) := by
    have h0 := I.shortExact_unitSeq.gIsCokernel
    have h1 := CokernelCofork.mapIsColimit _ h0 G
    refine IsColimit.ofIsoColimit h1 (Cofork.ext (Iso.refl _) ?_)
    erw [Category.comp_id]
    rfl
  refine ShortComplex.ShortExact.mk' (ShortComplex.exact_of_g_is_cokernel _ hcok) ?_ ?_
  · change Mono (F ◁ I.moduleι); infer_instance
  · change Epi ((tensorLeft F).map I.uMod); infer_instance

end AlgebraicGeometry.Scheme.IdealSheafData
p2m_export "" "AlgebraicGeometry.Scheme.IdealSheafData.shortExact_tensorSeq"
namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "Scheme.Modules.pushforwardCongr Scheme.Modules.pushforward Scheme.Modules.pushforwardComp Scheme.Modules.pullback Scheme.Modules.presheaf Scheme.Modules.pushforwardId Scheme.Modules.Hom Scheme Scheme.IdealSheafData.ker_subschemeι IsClosedImmersion Scheme.Modules.pullbackCongr IsClosedImmersion.lift IsClosedImmersion.lift_fac Scheme.Modules.pullbackPushforwardAdjunction Scheme.isBasis_affineOpens isClosedImmersion_iff_isAffineHom Scheme.Modules Scheme.IdealSheafData Scheme.Modules.pullbackComp Scheme.Modules.IsLocallyFreeOfRank Scheme.Modules.Hom.epi_iff_locallySurjective Scheme.Modules.nonempty_pushforward_unit_tensor_iso_pushforward_pullback_of_isClosedImmersion"
namespace Scheme
p2m_export "AlgebraicGeometry.Scheme" "Modules.pushforwardCongr ringCatSheaf Modules.pushforward Modules.pushforwardComp Modules.pullback Hom mk Modules.presheaf Modules.pushforwardId Modules.Hom IdealSheafData.ker_subschemeι Modules.pullbackCongr Modules.pullbackPushforwardAdjunction isBasis_affineOpens Modules Opens IdealSheafData Modules.pullbackComp Modules.IsLocallyFreeOfRank Modules.Hom.epi_iff_locallySurjective Modules.nonempty_pushforward_unit_tensor_iso_pushforward_pullback_of_isClosedImmersion"
namespace Modules
p2m_export "AlgebraicGeometry.Scheme.Modules" "pushforwardCongr pushforward pushforwardComp pullback presheaf pushforwardId Hom pullbackCongr pullbackPushforwardAdjunction pullbackComp IsLocallyFreeOfRank Hom.epi_iff_locallySurjective nonempty_pushforward_unit_tensor_iso_pushforward_pullback_of_isClosedImmersion"
p2m_open "AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme AlgebraicGeometry"

noncomputable def pushforwardPullbackObjIsoOfIsIso {Y Y' : Scheme.{u}} (φ : Y ⟶ Y') [IsIso φ] (N : Y'.Modules) :
    (Scheme.Modules.pushforward φ).obj ((Scheme.Modules.pullback φ).obj N) ≅ N := by
  let e₁ : Scheme.Modules.pushforward (inv φ) ⋙ Scheme.Modules.pushforward φ ≅ 𝟭 _ :=
    Scheme.Modules.pushforwardComp (inv φ) φ ≪≫ Scheme.Modules.pushforwardCongr (IsIso.inv_hom_id φ) ≪≫
      Scheme.Modules.pushforwardId Y'
  let e₂ : 𝟭 _ ≅ Scheme.Modules.pushforward φ ⋙ Scheme.Modules.pushforward (inv φ) :=
    (Scheme.Modules.pushforwardId Y).symm ≪≫ (Scheme.Modules.pushforwardCongr (IsIso.hom_inv_id φ)).symm ≪≫
      (Scheme.Modules.pushforwardComp φ (inv φ)).symm
  let adj : Scheme.Modules.pushforward (inv φ) ⊣ Scheme.Modules.pushforward φ :=
    (CategoryTheory.Equivalence.mk (Scheme.Modules.pushforward (inv φ)) (Scheme.Modules.pushforward φ) e₁.symm e₂.symm).toAdjunction
  let e₃ : Scheme.Modules.pullback φ ≅ Scheme.Modules.pushforward (inv φ) :=
    (Scheme.Modules.pullbackPushforwardAdjunction φ).leftAdjointUniq adj
  exact (Scheme.Modules.pushforward φ).mapIso (e₃.app N) ≪≫ e₁.app N

noncomputable def pushforwardPullbackObjIsoOfFac {Z Z' X : Scheme.{u}} (i : Z ⟶ X) (i' : Z' ⟶ X) (e : Z ⟶ Z')
    [IsIso e] (fac : e ≫ i' = i) (F : X.Modules) :
    (Scheme.Modules.pushforward i).obj ((Scheme.Modules.pullback i).obj F) ≅
      (Scheme.Modules.pushforward i').obj ((Scheme.Modules.pullback i').obj F) :=
  (Scheme.Modules.pushforwardCongr fac.symm).app _ ≪≫
    ((Scheme.Modules.pushforwardComp e i').symm.app _) ≪≫
    (Scheme.Modules.pushforward i').mapIso
      ((Scheme.Modules.pushforward e).mapIso
        (((Scheme.Modules.pullbackCongr fac.symm).app F) ≪≫ ((Scheme.Modules.pullbackComp e i').symm.app F)) ≪≫
        pushforwardPullbackObjIsoOfIsIso e _)

end AlgebraicGeometry.Scheme.Modules

open _root_.AlgebraicGeometry.Scheme.IdealSheafData _root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_exists_shortExact_ker_module_tensor_of_isClosedImmersion.AlgebraicGeometry.Scheme.IdealSheafData in
theorem solution {Z X : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i] {n : ℕ} (F : X.Modules)
    (hF : Scheme.Modules.IsLocallyFreeOfRank n F) :
    ∃ S : ShortComplex X.Modules, S.ShortExact ∧
      Nonempty (S.X₁ ≅ i.ker.module ⊗ F) ∧ Nonempty (S.X₂ ≅ F) ∧
      Nonempty (S.X₃ ≅ (Scheme.Modules.pushforward i).obj ((Scheme.Modules.pullback i).obj F)) := by
  refine ⟨(i.ker).tensorSeq F, (i.ker).shortExact_tensorSeq F hF, ⟨β_ _ _⟩, ⟨ρ_ F⟩, ?_⟩

  let e : Z ⟶ i.ker.subscheme := IsClosedImmersion.lift i.ker.subschemeι i (by rw [Scheme.IdealSheafData.ker_subschemeι])
  have fac : e ≫ i.ker.subschemeι = i := IsClosedImmersion.lift_fac _ _ _
  let e' : i.ker.subscheme ⟶ Z := IsClosedImmersion.lift i i.ker.subschemeι (by rw [Scheme.IdealSheafData.ker_subschemeι])
  have fac' : e' ≫ i = i.ker.subschemeι := IsClosedImmersion.lift_fac _ _ _
  haveI : IsIso e := ⟨e', by rw [← cancel_mono i, Category.assoc, fac', fac, Category.id_comp],
    by rw [← cancel_mono i.ker.subschemeι, Category.assoc, fac, fac', Category.id_comp]⟩

  obtain ⟨epf⟩ := Scheme.Modules.nonempty_pushforward_unit_tensor_iso_pushforward_pullback_of_isClosedImmersion
    i.ker.subschemeι F hF
  exact ⟨β_ _ _ ≪≫ epf ≪≫ (Scheme.Modules.pushforwardPullbackObjIsoOfFac i i.ker.subschemeι e fac F).symm⟩
end S_AlgebraicGeometry_Scheme_Modules_exists_shortExact_ker_module_tensor_of_isClosedImmersion
end FermatProofs
end
section
attribute [-instance] AlgebraicGeometry.Scheme.Modules.preservesBinaryProducts_opensMap AlgebraicGeometry.Scheme.Modules.pullback_monoidal AlgebraicGeometry.Scheme.Modules.sheafify_isLocalization' AlgebraicGeometry.Scheme.Modules.preservesTerminal_opensMap AlgebraicGeometry.Scheme.Modules.pullback₀_monoidal AlgebraicGeometry.Scheme.Modules.preservesFiniteProducts_opensMap AlgebraicGeometry.Scheme.Modules.instLiftingPresheafOfModulesSheafifyPresheafWOpensCarrierCarrierCommRingCatGrothendieckTopologyObjFunctorOppositeIsSheafSheafCompPullback₀Pullback PresheafOfModules.PullbackMonoidal.pullback_monoidal PresheafOfModules.PullbackMonoidal.isIso_δ PresheafOfModules.pushforward_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_η PresheafOfModules.free_monoidal PresheafOfModules.restrictScalars_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_pullback_oplax_tensorator PresheafOfModules.pullback_oplaxMonoidal PresheafOfModules.PullbackMonoidal.instPreservesColimitsOfSizeCompOppositeCommRingCatRingCatForget₂RingHomCarrierCarrierPb PresheafOfModules.pullback_monoidal' SheafOfModules.isIso_ihomModelToIhom
attribute [-simp] PresheafOfModules.freeεIso_hom_app PresheafOfModules.freeμIso_hom_app AlgebraicGeometry.Scheme.Modules.tensorPow_zero AlgebraicGeometry.Scheme.Modules.tensorPow_succ AlgebraicGeometry.Scheme.Modules.tensorSections_zero_right AlgebraicGeometry.Scheme.Modules.map_unitSection AlgebraicGeometry.Scheme.Modules.tensorSectionsBilin_apply AlgebraicGeometry.Scheme.Modules.tensorPowSection_zero AlgebraicGeometry.Scheme.Modules.tensorSections_zero_left AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_neg AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_zero AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_sub AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_add PresheafOfModules.InternalHom.IsSheafAux.appAt_toPresheafHom SheafOfModules.ihomSectionsEquivFamily_unit AlgebraicGeometry.Scheme.Modules.restrictHomEquivFamily_apply SheafOfModules.ihomEval_unit_app AlgebraicGeometry.Scheme.Modules.ihomEval_zero_right AlgebraicGeometry.Scheme.Modules.ihomEval_zero_left AlgebraicGeometry.Scheme.Modules.homOfFamily_app_apply SheafOfModules.unit_ihomSectionsEquivFamily AlgebraicGeometry.Scheme.Modules.familyOfHom_app AlgebraicGeometry.Scheme.Modules.restrictUnitIso_hom_app_apply AlgebraicGeometry.Scheme.Modules.restrictUnitIso_inv_app_apply AlgebraicGeometry.Scheme.Modules.restrictHomOfFamily_app_apply AlgebraicGeometry.Scheme.Modules.restrictHomEquivFamily_symm_apply

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry

theorem AlgebraicGeometry.Scheme.Modules.exists_shortExact_ker_module_tensor_of_isClosedImmersion
    {Z X : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i] {n : ℕ} (F : X.Modules)
    (hF : Scheme.Modules.IsLocallyFreeOfRank n F) :
    ∃ S : ShortComplex X.Modules, S.ShortExact ∧
      Nonempty (S.X₁ ≅ i.ker.module ⊗ F) ∧ Nonempty (S.X₂ ≅ F) ∧
      Nonempty (S.X₃ ≅ (Scheme.Modules.pushforward i).obj ((Scheme.Modules.pullback i).obj F)) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_exists_shortExact_ker_module_tensor_of_isClosedImmersion.solution
end
section
namespace FermatProofs.S_LinearMap_finrank_ker_sub_finrank_quotient_range_eq_add_of_exact

set_option autoImplicit false

namespace C2EulerCharAux

open Function

universe u₀ u₁ u₂ u₃

variable {k : Type u₀} [DivisionRing k]
  {M : Type u₁} {N : Type u₂} {P : Type u₃}
  [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N] [AddCommGroup P] [Module k P]

lemma finiteDimensional_of_exact {f : M →ₗ[k] N} {g : N →ₗ[k] P} (h : Exact f g)
    [FiniteDimensional k M] [FiniteDimensional k P] : FiniteDimensional k N :=
  Module.Finite.of_exact (f := f) (g := g.rangeRestrict)
    (LinearMap.exact_iff.2 (by rw [LinearMap.ker_rangeRestrict]; exact h.linearMap_ker_eq))
    g.surjective_rangeRestrict

lemma finrank_eq_of_exact {f : M →ₗ[k] N} {g : N →ₗ[k] P} (h : Exact f g)
    [FiniteDimensional k N] :
    Module.finrank k N
      = Module.finrank k (LinearMap.range f) + Module.finrank k (LinearMap.range g) := by
  rw [← g.finrank_range_add_finrank_ker, h.linearMap_ker_eq, add_comm]

end C2EulerCharAux

universe u v

open C2EulerCharAux in

theorem solution
    {k : Type u} [Field k]
    {A₁ A₂ A₃ B₁ B₂ B₃ : Type v}
    [AddCommGroup A₁] [Module k A₁] [AddCommGroup A₂] [Module k A₂] [AddCommGroup A₃] [Module k A₃]
    [AddCommGroup B₁] [Module k B₁] [AddCommGroup B₂] [Module k B₂] [AddCommGroup B₃] [Module k B₃]
    (d₁ : A₁ →ₗ[k] B₁) (d₂ : A₂ →ₗ[k] B₂) (d₃ : A₃ →ₗ[k] B₃)
    (f₁ : A₁ →ₗ[k] A₂) (f₂ : A₂ →ₗ[k] A₃) (g₁ : B₁ →ₗ[k] B₂) (g₂ : B₂ →ₗ[k] B₃)
    (hf₁ : Function.Injective f₁) (hf : Function.Exact f₁ f₂) (hf₂ : Function.Surjective f₂)
    (hg₁ : Function.Injective g₁) (hg : Function.Exact g₁ g₂) (hg₂ : Function.Surjective g₂)
    (h₁ : g₁ ∘ₗ d₁ = d₂ ∘ₗ f₁) (h₂ : g₂ ∘ₗ d₂ = d₃ ∘ₗ f₂)
    [FiniteDimensional k (LinearMap.ker d₁)] [FiniteDimensional k (B₁ ⧸ LinearMap.range d₁)]
    [FiniteDimensional k (LinearMap.ker d₃)] [FiniteDimensional k (B₃ ⧸ LinearMap.range d₃)] :
    FiniteDimensional k (LinearMap.ker d₂) ∧ FiniteDimensional k (B₂ ⧸ LinearMap.range d₂) ∧
    (Module.finrank k (LinearMap.ker d₂) : ℤ) - Module.finrank k (B₂ ⧸ LinearMap.range d₂)
      = ((Module.finrank k (LinearMap.ker d₁) : ℤ) - Module.finrank k (B₁ ⧸ LinearMap.range d₁))
        + ((Module.finrank k (LinearMap.ker d₃) : ℤ) - Module.finrank k (B₃ ⧸ LinearMap.range d₃)) := by

  have h₁' : ∀ x, g₁ (d₁ x) = d₂ (f₁ x) := fun x => LinearMap.congr_fun h₁ x
  have h₂' : ∀ x, g₂ (d₂ x) = d₃ (f₂ x) := fun x => LinearMap.congr_fun h₂ x

  have hF₁ : ∀ x ∈ LinearMap.ker d₁, f₁ x ∈ LinearMap.ker d₂ := fun x hx => by
    rw [LinearMap.mem_ker] at hx ⊢
    rw [← h₁', hx, map_zero]
  have hF₂ : ∀ x ∈ LinearMap.ker d₂, f₂ x ∈ LinearMap.ker d₃ := fun x hx => by
    rw [LinearMap.mem_ker] at hx ⊢
    rw [← h₂', hx, map_zero]
  let F₁ : LinearMap.ker d₁ →ₗ[k] LinearMap.ker d₂ := f₁.restrict hF₁
  let F₂ : LinearMap.ker d₂ →ₗ[k] LinearMap.ker d₃ := f₂.restrict hF₂

  have hG₁ : LinearMap.range d₁ ≤ (LinearMap.range d₂).comap g₁ := by
    rintro _ ⟨a, rfl⟩
    exact ⟨f₁ a, (h₁' a).symm⟩
  have hG₂ : LinearMap.range d₂ ≤ (LinearMap.range d₃).comap g₂ := by
    rintro _ ⟨a, rfl⟩
    exact ⟨f₂ a, (h₂' a).symm⟩
  let G₁ : (B₁ ⧸ LinearMap.range d₁) →ₗ[k] (B₂ ⧸ LinearMap.range d₂) :=
    (LinearMap.range d₁).mapQ (LinearMap.range d₂) g₁ hG₁
  let G₂ : (B₂ ⧸ LinearMap.range d₂) →ₗ[k] (B₃ ⧸ LinearMap.range d₃) :=
    (LinearMap.range d₂).mapQ (LinearMap.range d₃) g₂ hG₂

  let δ : LinearMap.ker d₃ →ₗ[k] (B₁ ⧸ LinearMap.range d₁) :=
    SnakeLemma.δ' d₁ d₂ d₃ f₁ f₂ hf g₁ g₂ hg h₁ h₂
      (LinearMap.ker d₃).subtype (LinearMap.exact_subtype_ker_map d₃)
      (LinearMap.range d₁).mkQ (LinearMap.exact_map_mkQ_range d₁) hf₂ hg₁

  have eF₁ : Function.Injective F₁ := fun x y hxy =>
    Subtype.ext (hf₁ (by simpa [F₁] using congrArg Subtype.val hxy))

  have eK₂ : Function.Exact F₁ F₂ := by
    intro x
    constructor
    · intro hx
      have hx' : f₂ (x : A₂) = 0 := by simpa [F₂] using congrArg Subtype.val hx
      obtain ⟨y, hy⟩ := (hf _).mp hx'
      have hy' : y ∈ LinearMap.ker d₁ := by
        rw [LinearMap.mem_ker]
        apply hg₁
        rw [h₁', hy, map_zero]
        exact x.2
      exact ⟨⟨y, hy'⟩, Subtype.ext (by simpa [F₁] using hy)⟩
    · rintro ⟨y, rfl⟩
      apply Subtype.ext
      simp [F₁, F₂, hf.apply_apply_eq_zero]

  have eK₃ : Function.Exact F₂ δ :=
    SnakeLemma.exact_δ'_right d₁ d₂ d₃ f₁ f₂ hf g₁ g₂ hg h₁ h₂
      (LinearMap.ker d₂).subtype (LinearMap.exact_subtype_ker_map d₂)
      (LinearMap.ker d₃).subtype (LinearMap.exact_subtype_ker_map d₃)
      (LinearMap.range d₁).mkQ (LinearMap.exact_map_mkQ_range d₁) hf₂ hg₁
      F₂ (by ext; rfl) (LinearMap.ker d₃).injective_subtype

  have eC₁ : Function.Exact δ G₁ :=
    SnakeLemma.exact_δ'_left d₁ d₂ d₃ f₁ f₂ hf g₁ g₂ hg h₁ h₂
      (LinearMap.ker d₃).subtype (LinearMap.exact_subtype_ker_map d₃)
      (LinearMap.range d₁).mkQ (LinearMap.exact_map_mkQ_range d₁)
      (LinearMap.range d₂).mkQ (LinearMap.exact_map_mkQ_range d₂) hf₂ hg₁
      G₁ (Submodule.mapQ_mkQ _ _ _) (Submodule.mkQ_surjective _)

  have eC₂ : Function.Exact G₁ G₂ := by
    intro c
    constructor
    · intro hy
      obtain ⟨y, rfl⟩ := (LinearMap.range d₂).mkQ_surjective c
      have hy' : g₂ y ∈ LinearMap.range d₃ := by
        simpa [G₂, Submodule.mapQ_apply] using hy
      obtain ⟨z, hz⟩ := hy'
      obtain ⟨w, rfl⟩ := hf₂ z
      have hv : y - d₂ w ∈ LinearMap.range g₁ := by
        rw [← hg.linearMap_ker_eq, LinearMap.mem_ker, map_sub, h₂', hz, sub_self]
      obtain ⟨v, hv⟩ := hv
      refine ⟨(LinearMap.range d₁).mkQ v, ?_⟩
      simp only [G₁, Submodule.mkQ_apply, Submodule.mapQ_apply, hv]
      rw [Submodule.Quotient.eq]
      exact ⟨-w, by simp⟩
    · rintro ⟨c', rfl⟩
      obtain ⟨v, rfl⟩ := (LinearMap.range d₁).mkQ_surjective c'
      simp [G₁, G₂, Submodule.mapQ_apply, hg.apply_apply_eq_zero]

  have eG₂ : Function.Surjective G₂ := by
    intro c
    obtain ⟨z, rfl⟩ := (LinearMap.range d₃).mkQ_surjective c
    obtain ⟨y, rfl⟩ := hg₂ z
    exact ⟨(LinearMap.range d₂).mkQ y, by simp [G₂, Submodule.mapQ_apply]⟩

  haveI iK₂ : FiniteDimensional k (LinearMap.ker d₂) := finiteDimensional_of_exact eK₂
  haveI iC₂ : FiniteDimensional k (B₂ ⧸ LinearMap.range d₂) := finiteDimensional_of_exact eC₂
  refine ⟨iK₂, iC₂, ?_⟩

  have n₁ : Module.finrank k (LinearMap.ker d₁) = Module.finrank k (LinearMap.range F₁) :=
    (LinearMap.finrank_range_of_inj eF₁).symm
  have n₂ := finrank_eq_of_exact eK₂
  have n₃ := finrank_eq_of_exact eK₃
  have n₄ := finrank_eq_of_exact eC₁
  have n₅ := finrank_eq_of_exact eC₂
  have n₆ : Module.finrank k (B₃ ⧸ LinearMap.range d₃) = Module.finrank k (LinearMap.range G₂) := by
    rw [LinearMap.range_eq_top.2 eG₂, finrank_top]
  omega
end S_LinearMap_finrank_ker_sub_finrank_quotient_range_eq_add_of_exact
end FermatProofs
end
section

set_option autoImplicit false

universe u v

theorem LinearMap.finrank_ker_sub_finrank_quotient_range_eq_add_of_exact
    {k : Type u} [Field k]
    {A₁ A₂ A₃ B₁ B₂ B₃ : Type v}
    [AddCommGroup A₁] [Module k A₁] [AddCommGroup A₂] [Module k A₂] [AddCommGroup A₃] [Module k A₃]
    [AddCommGroup B₁] [Module k B₁] [AddCommGroup B₂] [Module k B₂] [AddCommGroup B₃] [Module k B₃]
    (d₁ : A₁ →ₗ[k] B₁) (d₂ : A₂ →ₗ[k] B₂) (d₃ : A₃ →ₗ[k] B₃)
    (f₁ : A₁ →ₗ[k] A₂) (f₂ : A₂ →ₗ[k] A₃) (g₁ : B₁ →ₗ[k] B₂) (g₂ : B₂ →ₗ[k] B₃)
    (hf₁ : Function.Injective f₁) (hf : Function.Exact f₁ f₂) (hf₂ : Function.Surjective f₂)
    (hg₁ : Function.Injective g₁) (hg : Function.Exact g₁ g₂) (hg₂ : Function.Surjective g₂)
    (h₁ : g₁ ∘ₗ d₁ = d₂ ∘ₗ f₁) (h₂ : g₂ ∘ₗ d₂ = d₃ ∘ₗ f₂)
    [FiniteDimensional k (LinearMap.ker d₁)] [FiniteDimensional k (B₁ ⧸ LinearMap.range d₁)]
    [FiniteDimensional k (LinearMap.ker d₃)] [FiniteDimensional k (B₃ ⧸ LinearMap.range d₃)] :
    FiniteDimensional k (LinearMap.ker d₂) ∧ FiniteDimensional k (B₂ ⧸ LinearMap.range d₂) ∧
    (Module.finrank k (LinearMap.ker d₂) : ℤ) - Module.finrank k (B₂ ⧸ LinearMap.range d₂)
      = ((Module.finrank k (LinearMap.ker d₁) : ℤ) - Module.finrank k (B₁ ⧸ LinearMap.range d₁))
        + ((Module.finrank k (LinearMap.ker d₃) : ℤ) - Module.finrank k (B₃ ⧸ LinearMap.range d₃)) := by p2m_exact_reverting @_root_.FermatProofs.S_LinearMap_finrank_ker_sub_finrank_quotient_range_eq_add_of_exact.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_TwoAffineOpenCover_finite_H0_and_subsingleton_H1_sectionsOf_pushforward_of_isFinite

set_option autoImplicit false

universe u

p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry"

noncomputable section

namespace C3Aux

open TopologicalSpace Opposite

section Sheaf

universe v' u' w x

variable {C : Type u'} [Category.{v'} C] {FC : C → C → Type*} {CC : C → Type w}
variable [∀ X Y, FunLike (FC X Y) (CC X) (CC Y)] [ConcreteCategory C FC]
variable [HasLimitsOfSize.{x, x} C] [(forget C).ReflectsIsomorphisms]
variable [PreservesLimitsOfSize.{x, x} (forget C)]
variable {T : TopCat.{x}} (F : TopCat.Sheaf C T)

theorem sections_eq_of_eq_bot {W : Opens T} (h : W = ⊥) (s t : ToType (F.1.obj (op W))) :
    s = t :=
  F.eq_of_locally_eq' (fun i : Empty => i.elim) W (fun i => i.elim) (h.le.trans bot_le) s t
    (fun i => i.elim)

theorem bijective_pi_restrict {ι : Type*} (U : ι → Opens T) (W : Opens T) (hUW : ∀ i, U i ≤ W)
    (hW : W ≤ iSup U) (hdisj : ∀ i j, i ≠ j → U i ⊓ U j = ⊥) :
    Function.Bijective fun (s : ToType (F.1.obj (op W))) (i : ι) =>
      F.1.map (homOfLE (hUW i)).op s := by
  classical
  constructor
  · intro s t hst
    exact F.eq_of_locally_eq' U W (fun i => homOfLE (hUW i)) hW s t (fun i => congrFun hst i)
  · intro sf
    have hc : TopCat.Presheaf.IsCompatible F.1 U sf := by
      intro i j
      by_cases hij : i = j
      · subst hij
        exact congrArg (fun f : U i ⊓ U i ⟶ U i => F.1.map f.op (sf i)) (Subsingleton.elim _ _)
      · exact sections_eq_of_eq_bot F (hdisj i j hij) _ _
    obtain ⟨s, hs, -⟩ := F.existsUnique_gluing' U W (fun i => homOfLE (hUW i)) hW sf hc
    exact ⟨s, funext hs⟩

end Sheaf

theorem restrict_surjective_of_discrete {Z : Scheme.{u}} [DiscreteTopology Z] (N : Z.Modules)
    {W W' : Z.Opens} (h : W ≤ W') :
    Function.Surjective (N.presheaf.map (homOfLE h).op) := by
  intro a
  let W₂ : Z.Opens := ⟨(W' : Set Z) \ (W : Set Z), isOpen_discrete _⟩
  let U : Bool → Z.Opens := fun b => cond b W W₂
  have hUW : ∀ b, U b ≤ W' := by
    rintro (_ | _)
    · exact fun z hz => hz.1
    · exact h
  have hW : W' ≤ iSup U := by
    intro z hz
    by_cases hzW : z ∈ W
    · exact Opens.mem_iSup.2 ⟨true, hzW⟩
    · exact Opens.mem_iSup.2 ⟨false, ⟨hz, hzW⟩⟩
  have hdisj : ∀ b b', b ≠ b' → U b ⊓ U b' = ⊥ := by
    rintro (_ | _) (_ | _) hbb <;> simp only [ne_eq, not_true_eq_false] at hbb
    · rw [eq_bot_iff]; rintro z ⟨hz1, hz2⟩; exact (hz1.2 hz2).elim
    · rw [eq_bot_iff]; rintro z ⟨hz1, hz2⟩; exact (hz2.2 hz1).elim
  let F : TopCat.Sheaf Ab Z := ⟨N.presheaf, N.isSheaf⟩
  let sf : ∀ b, ToType (F.1.obj (op (U b))) := fun b =>
    match b with
    | true => a
    | false => (0 : Γ(N, W₂))
  obtain ⟨s, hs⟩ := (bijective_pi_restrict F U W' hUW hW hdisj).2 sf
  exact ⟨s, congrFun hs true⟩

theorem finite_and_discrete_of_finite {k : Type u} [Field k] {Z : Scheme.{u}} [IsAffine Z]
    (φ : k →+* Γ(Z, ⊤)) (hφ : φ.Finite) : Finite Z ∧ DiscreteTopology Z := by
  letI : Algebra k Γ(Z, ⊤) := φ.toAlgebra
  haveI : Module.Finite k Γ(Z, ⊤) := hφ
  haveI : IsArtinianRing Γ(Z, ⊤) := IsArtinianRing.of_finite k Γ(Z, ⊤)
  let e : Z ≃ₜ PrimeSpectrum Γ(Z, ⊤) := Scheme.homeoOfIso Z.isoSpec
  exact ⟨Finite.of_equiv _ e.symm.toEquiv, e.discreteTopology_iff.2 inferInstance⟩

section PiDecomp

variable {k : Type u} [Field k] {Z : Scheme.{u}}

abbrev modK (M : Z.Modules) (W : Z.Opens) (ψ : k →+* Γ(Z, W)) : Module k Γ(M, W) :=
  Module.compHom Γ(M, W) ψ

def resHom (ψ₀ : k →+* Γ(Z, ⊤)) (W : Z.Opens) : k →+* Γ(Z, W) :=
  (Z.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op).hom.comp ψ₀

theorem resHom_apply (ψ₀ : k →+* Γ(Z, ⊤)) (W : Z.Opens) (r : k) :
    resHom ψ₀ W r = (Z.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op).hom (ψ₀ r) := rfl

def restrictₖ (M : Z.Modules) (ψ₀ : k →+* Γ(Z, ⊤)) (W : Z.Opens) :
    letI := modK M ⊤ ψ₀; letI := modK M W (resHom ψ₀ W)
    Γ(M, ⊤) →ₗ[k] Γ(M, W) :=
  letI := modK M ⊤ ψ₀; letI := modK M W (resHom ψ₀ W)
  { toFun := fun s => M.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op s
    map_add' := fun a b => map_add _ a b
    map_smul' := fun r s => by
      show M.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op (ψ₀ r • s)
        = resHom ψ₀ W r • M.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op s
      rw [Scheme.Modules.map_smul]
      rfl }

theorem restrictₖ_apply (M : Z.Modules) (ψ₀ : k →+* Γ(Z, ⊤)) (W : Z.Opens) (s : Γ(M, ⊤)) :
    restrictₖ M ψ₀ W s = M.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op s := rfl

def piEquiv (M : Z.Modules) (ψ₀ : k →+* Γ(Z, ⊤)) {ι : Type u} (U : ι → Z.Opens)
    (hcov : (⊤ : Z.Opens) ≤ iSup U) (hdisj : ∀ a b, a ≠ b → U a ⊓ U b = ⊥) :
    letI := modK M ⊤ ψ₀; letI := fun a => modK M (U a) (resHom ψ₀ (U a))
    Γ(M, ⊤) ≃ₗ[k] (∀ a, Γ(M, U a)) :=
  letI := modK M ⊤ ψ₀; letI := fun a => modK M (U a) (resHom ψ₀ (U a))
  LinearEquiv.ofBijective (LinearMap.pi fun a => restrictₖ M ψ₀ (U a))
    (bijective_pi_restrict (⟨M.presheaf, M.isSheaf⟩ : TopCat.Sheaf Ab Z) U ⊤ (fun _ => le_top)
      hcov hdisj)

end PiDecomp

theorem exists_addEquiv_of_trivial {Z : Scheme.{u}} (M : Z.Modules) (V : Z.Opens)
    (e : (Scheme.Modules.pullback V.ι).obj M ≅ SheafOfModules.unit V.toScheme.ringCatSheaf)
    (W : V.toScheme.Opens) :
    ∃ τ : Γ(M, V.ι ''ᵁ W) ≃+ Γ((SheafOfModules.unit Z.ringCatSheaf : Z.Modules), V.ι ''ᵁ W),
      ∀ (c : Γ(Z, V.ι ''ᵁ W)) (m : Γ(M, V.ι ''ᵁ W)), τ (c • m) = c • τ m := by
  let θ : M.restrict V.ι ⟶ SheafOfModules.unit V.toScheme.ringCatSheaf :=
    ((Scheme.Modules.restrictFunctorIsoPullback V.ι).app M).hom ≫ e.hom
  let τ₀ := Scheme.Modules.Hom.app θ W
  haveI : IsIso τ₀ := inferInstance
  let τ : Γ(M, V.ι ''ᵁ W) ≃+ Γ((SheafOfModules.unit Z.ringCatSheaf : Z.Modules), V.ι ''ᵁ W) :=
    AddEquiv.ofBijective
      (show Γ(M, V.ι ''ᵁ W) →+ Γ((SheafOfModules.unit Z.ringCatSheaf : Z.Modules), V.ι ''ᵁ W)
        from τ₀.hom)
      (ConcreteCategory.bijective_of_isIso τ₀)
  refine ⟨τ, fun c m => ?_⟩
  have key := Scheme.Modules.Hom.app_smul θ (show Γ(V.toScheme, W) from c)
    (show Γ(M.restrict V.ι, W) from m)
  have hβ : (V.ι.appIso W).inv.hom c = c := by
    rw [Scheme.Opens.ι_appIso]
    rfl
  calc τ (c • m) = τ₀.hom ((V.ι.appIso W).inv.hom c • m) := by rw [hβ]; rfl
    _ = _ := key

end C3Aux

end

open C3Aux in
theorem solution
    {k : Type u} [Field k] {Z X : Scheme.{u}} (x : X ⟶ Spec (CommRingCat.of k))
    (i : Z ⟶ X) (hZ : IsFinite (i ≫ x))
    (N : Z.Modules) (hN : Scheme.Modules.IsInvertible N) (𝒱 : X.TwoAffineOpenCover) :
    Module.Finite k (𝒱.sectionsOf x ((Scheme.Modules.pushforward i).obj N)).H0 ∧
      Subsingleton (𝒱.sectionsOf x ((Scheme.Modules.pushforward i).obj N)).H1 ∧
      ∀ t : Spec (CommRingCat.of k),
        Module.finrank k (𝒱.sectionsOf x ((Scheme.Modules.pushforward i).obj N)).H0 = (i ≫ x).finrank t := by
  classical
  haveI := hZ
  obtain ⟨hZaff, hfinTop⟩ := (HasAffineProperty.iff_of_isAffine (P := @IsFinite)).mp hZ
  haveI : IsAffine Z := hZaff

  let φ : CommRingCat.of k ⟶ Γ(Z, ⊤) := (Scheme.ΓSpecIso (.of k)).inv ≫ (i ≫ x).appTop
  have hφfin : φ.hom.Finite :=
    RingHom.Finite.comp hfinTop
      (RingHom.Finite.of_surjective _
        (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of k)).inv).surjective)
  have hφflat : φ.hom.Flat := by
    letI := φ.hom.toAlgebra
    exact (inferInstance : Module.Flat k Γ(Z, ⊤))
  obtain ⟨hZfin, hZdisc⟩ := finite_and_discrete_of_finite φ.hom hφfin

  let P : X.Modules := (Scheme.Modules.pushforward i).obj N

  have hH1 : Subsingleton (𝒱.sectionsOf x P).H1 := by
    rw [Submodule.Quotient.subsingleton_iff, LinearMap.range_eq_top]
    intro m
    obtain ⟨s, hs⟩ := restrict_surjective_of_discrete N
      ((i.preimage_mono (inf_le_right : 𝒱.U0 ⊓ 𝒱.U1 ≤ 𝒱.U1))) m
    refine ⟨((0 : Γ(P, 𝒱.U0)), (s : Γ(P, 𝒱.U1))), ?_⟩
    rw [TwoChartCech.Sections.cechDiff_apply]
    show (𝒱.sectionsOf x P).r1 s - (𝒱.sectionsOf x P).r0 0 = m
    rw [map_zero, sub_zero]
    exact hs

  have hdeg : ∀ t : Spec (CommRingCat.of k),
      (i ≫ x).finrank t = (letI := φ.hom.toAlgebra; Module.finrank k Γ(Z, ⊤)) := by
    intro t
    have hfac : i ≫ x = Z.isoSpec.hom ≫ Spec.map φ := by
      rw [Spec.map_comp, ← Scheme.isoSpec_Spec_inv, Scheme.isoSpec_hom_naturality_assoc,
        Iso.hom_inv_id, Category.comp_id]
    haveI : IsFinite (Spec.map φ) := (IsFinite.SpecMap_iff φ).2 hφfin
    haveI : Flat (Spec.map φ) := Flat.SpecMap_iff.2 hφflat
    rw [hfac, Scheme.Hom.finrank_comp_left_of_isIso, Scheme.Hom.finrank_SpecMap_eq_finrank hφfin hφflat]
    letI := φ.hom.toAlgebra
    simp only [RingHom.finrank, Module.rankAtStalk_eq_finrank_of_free]
    rfl

  let ψ₀ : k →+* Γ(Z, ⊤) := by
    letI := Scheme.TwoAffineOpenCover.algebraOfHom x ⊤
    exact (i.app ⊤).hom.comp (algebraMap k Γ(X, ⊤))
  have hψ₀ : ψ₀ = φ.hom := by
    refine RingHom.ext fun r => ?_
    change (i.app ⊤).hom ((x.appLE ⊤ ⊤ le_top).hom ((Scheme.ΓSpecIso (.of k)).inv.hom r)) =
      ((i ≫ x).appTop).hom ((Scheme.ΓSpecIso (.of k)).inv.hom r)
    have h1 : x.appLE ⊤ ⊤ le_top = x.appTop := (Scheme.Hom.app_eq_appLE x).symm
    rw [h1, Scheme.Hom.comp_appTop]
    rfl

  haveI : Fintype Z := Fintype.ofFinite Z
  choose V hzV eV using hN.exists_trivialization
  let pt : Z → Z.Opens := fun z => ⟨{z}, isOpen_discrete _⟩
  let Wz : ∀ z : Z, (V z).toScheme.Opens := fun z => (V z).ι ⁻¹ᵁ (pt z)
  let U : Z → Z.Opens := fun z => (V z).ι ''ᵁ (Wz z)
  have hU : ∀ z, (U z : Set Z) = {z} := by
    intro z
    have h := (V z).ι.image_preimage_eq_opensRange_inf (pt z)
    rw [Scheme.Opens.opensRange_ι] at h
    have h' := congrArg (fun W : Z.Opens => (W : Set Z)) h
    simp only [TopologicalSpace.Opens.coe_inf] at h'
    refine h'.trans ?_
    exact Set.inter_eq_right.2 (Set.singleton_subset_iff.2 (hzV z))
  have hzU : ∀ z, z ∈ U z := fun z => by
    show z ∈ (U z : Set Z)
    rw [hU]
    exact Set.mem_singleton z
  have hcov : (⊤ : Z.Opens) ≤ iSup U := fun z _ => TopologicalSpace.Opens.mem_iSup.2 ⟨z, hzU z⟩
  have hdisj : ∀ a b, a ≠ b → U a ⊓ U b = ⊥ := by
    intro a b hab
    apply TopologicalSpace.Opens.ext
    simp only [TopologicalSpace.Opens.coe_inf, TopologicalSpace.Opens.coe_bot, hU]
    exact Set.singleton_inter_eq_empty.2 (by simpa using hab)

  let O : Z.Modules := SheafOfModules.unit Z.ringCatSheaf
  letI instN : Module k Γ(N, ⊤) := modK N ⊤ ψ₀
  letI instO : Module k Γ(O, ⊤) := modK O ⊤ ψ₀
  letI instNz : ∀ z, Module k Γ(N, U z) := fun z => modK N (U z) (resHom ψ₀ (U z))
  letI instOz : ∀ z, Module k Γ(O, U z) := fun z => modK O (U z) (resHom ψ₀ (U z))
  let eN := piEquiv N ψ₀ U hcov hdisj
  let eO := piEquiv O ψ₀ U hcov hdisj

  have eτ : ∀ z, Nonempty (Γ(N, U z) ≃ₗ[k] Γ(O, U z)) := by
    intro z
    obtain ⟨τ, hτ⟩ := exists_addEquiv_of_trivial N (V z) (eV z).some (Wz z)
    exact ⟨τ.toLinearEquiv fun r m => hτ (resHom ψ₀ (U z) r) m⟩

  letI : Algebra k Γ(Z, ⊤) := φ.hom.toAlgebra
  haveI : Module.Finite k Γ(Z, ⊤) := hφfin
  let ι₀ : Γ(O, ⊤) ≃ₗ[k] Γ(Z, ⊤) :=
    { toFun := fun s => show Γ(Z, ⊤) from s
      invFun := fun s => show Γ(O, ⊤) from s
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun r s => by
        show ψ₀ r * (show Γ(Z, ⊤) from s) = φ.hom r * (show Γ(Z, ⊤) from s)
        rw [hψ₀] }
  haveI : Module.Finite k Γ(O, ⊤) := Module.Finite.equiv ι₀.symm
  haveI hOz : ∀ z, Module.Finite k Γ(O, U z) := fun z =>
    Module.Finite.of_surjective
      ((LinearMap.proj z : (∀ a, Γ(O, U a)) →ₗ[k] Γ(O, U z)).comp eO.toLinearMap)
      ((Function.surjective_eval z).comp eO.surjective)
  haveI hNz : ∀ z, Module.Finite k Γ(N, U z) := fun z => Module.Finite.equiv (eτ z).some.symm
  haveI hNfin : Module.Finite k Γ(N, ⊤) := Module.Finite.equiv eN.symm
  have hrank : Module.finrank k Γ(N, ⊤) = Module.finrank k Γ(Z, ⊤) := by
    rw [eN.finrank_eq, ← ι₀.finrank_eq, eO.finrank_eq, Module.finrank_pi_fintype,
      Module.finrank_pi_fintype]
    exact Finset.sum_congr rfl fun z _ => (eτ z).some.finrank_eq

  letI := Scheme.TwoAffineOpenCover.moduleSectionsOfHom x P ⊤
  obtain ⟨e, -⟩ := Scheme.TwoAffineOpenCover.exists_linearEquiv_sectionsOf_H0 𝒱 x P
  haveI hfinP : Module.Finite k Γ(P, ⊤) := hNfin
  refine ⟨Module.Finite.equiv e, hH1, fun t => ?_⟩
  rw [← e.finrank_eq, hdeg t]
  exact hrank
end S_AlgebraicGeometry_Scheme_TwoAffineOpenCover_finite_H0_and_subsingleton_H1_sectionsOf_pushforward_of_isFinite
end FermatProofs
end
section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry

theorem AlgebraicGeometry.Scheme.TwoAffineOpenCover.finite_H0_and_subsingleton_H1_sectionsOf_pushforward_of_isFinite
    {k : Type u} [Field k] {Z X : Scheme.{u}} (x : X ⟶ Spec (CommRingCat.of k))
    (i : Z ⟶ X) (hZ : IsFinite (i ≫ x))
    (N : Z.Modules) (hN : Scheme.Modules.IsInvertible N) (𝒱 : X.TwoAffineOpenCover) :
    Module.Finite k (𝒱.sectionsOf x ((Scheme.Modules.pushforward i).obj N)).H0 ∧
      Subsingleton (𝒱.sectionsOf x ((Scheme.Modules.pushforward i).obj N)).H1 ∧
      ∀ t : Spec (CommRingCat.of k),
        Module.finrank k (𝒱.sectionsOf x ((Scheme.Modules.pushforward i).obj N)).H0 = (i ≫ x).finrank t := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_TwoAffineOpenCover_finite_H0_and_subsingleton_H1_sectionsOf_pushforward_of_isFinite.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_Modules_surjective_app_of_shortExact_of_locallyTrivial
attribute [-instance] AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx
attribute [-simp] AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq

set_option autoImplicit false

universe u

noncomputable section

p2m_open "CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_Scheme_Modules_surjective_app_of_shortExact_of_locallyTrivial.AlgebraicGeometry"

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "Scheme.Modules.Hom.app_smul Surjective Scheme.Modules.pushforward Scheme.Modules.pullback Scheme.Hom Scheme.Modules.Hom Scheme.Hom.image_preimage_eq_opensRange_inf IsAffine Scheme.preimage_basicOpen Scheme IsOpenImmersion Scheme.Hom.isIso_app isAffineOpen_top Scheme.Modules.pullbackPushforwardAdjunction Scheme.Hom.preimage_image_eq IsAffineOpen Scheme.Modules Scheme.Opens Scheme.Opens.ι_preimage_self Scheme.Opens.opensRange_ι toSpecΓ Scheme.Hom.image_le_opensRange OModulePresheaf OModulePresheaf.d_apply OModulePresheaf.ofModules OModulePresheaf.ofModules_res_apply Scheme.Modules.Hom.epi_iff_locallySurjective Scheme.Modules.Hom.mono_iff_injective Scheme.Modules.exists_app_eq_of_exact_of_app_eq_zero Scheme.Modules.bijective_unit_app_of_le_opensRange OModulePresheaf.ker_d_succ_le_range_d_of_isQuasicoherent OModulePresheaf.isQuasicoherent_ofModules_of_locallyTrivial Scheme.Modules.IsInvertible"
namespace Scheme
p2m_export "AlgebraicGeometry.Scheme" "Modules.Hom.app_smul ringCatSheaf Modules.pushforward Modules.pullback Hom Γ Modules.Hom Hom.image_preimage_eq_opensRange_inf preimage_basicOpen Hom.naturality basicOpen Hom.isIso_app Modules.pullbackPushforwardAdjunction Hom.preimage_image_eq Modules Opens Opens.ι_preimage_self Opens.opensRange_ι basicOpen_le Hom.image_le_opensRange PresheafOfModules toSpecΓ OrderedAffineCover Modules.Hom.epi_iff_locallySurjective Modules.Hom.mono_iff_injective Modules.exists_app_eq_of_exact_of_app_eq_zero Modules.bijective_unit_app_of_le_opensRange Modules.IsInvertible"
namespace Modules
p2m_export "AlgebraicGeometry.Scheme.Modules" "Hom.app_smul pushforward pullback presheaf Hom isSheaf pullbackPushforwardAdjunction IsFrameOn Hom.epi_iff_locallySurjective Hom.mono_iff_injective exists_app_eq_of_exact_of_app_eq_zero bijective_unit_app_of_le_opensRange IsInvertible"
namespace ShortExactAffineSections
p2m_open "AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme AlgebraicGeometry"

variable {X : Scheme.{u}}

theorem app_naturality {M N : X.Modules} (φ : M ⟶ N) {U V : X.Opens} (i : U ⟶ V) (m : Γ(M, V)) :
    N.presheaf.map i.op (φ.app V m) = φ.app U (M.presheaf.map i.op m) := by
  have h := PresheafOfModules.Hom.naturality φ.val i.op
  have h' := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h) m
  simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply] at h'
  exact h'.symm

theorem comp_app_apply {M N P : X.Modules} (φ : M ⟶ N) (ψ : N ⟶ P) (U : X.Opens) (m : Γ(M, U)) :
    (φ ≫ ψ).app U m = ψ.app U (φ.app U m) := rfl

theorem zero_app_apply {M N : X.Modules} (U : X.Opens) (m : Γ(M, U)) : (0 : M ⟶ N).app U m = 0 := rfl

section OpenImmersionFibres

variable {X' : Scheme.{u}} (p : X' ⟶ X) [IsOpenImmersion p] (M : X.Modules)

abbrev η : M ⟶ (Scheme.Modules.pushforward p).obj ((Scheme.Modules.pullback p).obj M) :=
  (Scheme.Modules.pullbackPushforwardAdjunction p).unit.app M

abbrev pull (V : X.Opens) (m : Γ(M, V)) : Γ((Scheme.Modules.pullback p).obj M, p ⁻¹ᵁ V) := (η p M).app V m

theorem pull_smul (V : X.Opens) (c : Γ(X, V)) (m : Γ(M, V)) :
    pull p M V (c • m) = p.app V c • pull p M V m := by
  rw [pull, Scheme.Modules.Hom.app_smul]
  rfl

theorem pull_add (V : X.Opens) (m m' : Γ(M, V)) : pull p M V (m + m') = pull p M V m + pull p M V m' := map_add _ _ _
theorem pull_sub (V : X.Opens) (m m' : Γ(M, V)) : pull p M V (m - m') = pull p M V m - pull p M V m' := map_sub _ _ _
theorem pull_zero (V : X.Opens) : pull p M V 0 = 0 := map_zero _

theorem map_pull {U V : X.Opens} (h : U ≤ V) (m : Γ(M, V)) :
    ((Scheme.Modules.pullback p).obj M).presheaf.map (homOfLE ((Opens.map p.base).monotone h)).op (pull p M V m)
      = pull p M U (M.presheaf.map (homOfLE h).op m) := by
  rw [pull, pull, ← app_naturality (η p M) (homOfLE h) m]
  rfl

theorem pull_bijective (V : X.Opens) (hV : V ≤ p.opensRange) : Function.Bijective (pull p M V) :=
  Scheme.Modules.bijective_unit_app_of_le_opensRange p M V hV

theorem app_bijective (V : X.Opens) (hV : V ≤ p.opensRange) : Function.Bijective (p.app V) := by
  haveI := Scheme.Hom.isIso_app p V hV
  exact ConcreteCategory.bijective_of_isIso (p.app V)

theorem isFrameOn_pull {V : X.Opens} (hV : V ≤ p.opensRange) (s : Γ(M, V)) (hs : IsFrameOn s V) :
    IsFrameOn (pull p M V s) (p ⁻¹ᵁ V) := by
  intro W' hW'U hW'V

  have hWV : p ''ᵁ W' ≤ V := by
    have h1 : p ''ᵁ W' ≤ p ''ᵁ p ⁻¹ᵁ V := by
      rintro x ⟨y, hy, rfl⟩
      exact ⟨y, hW'U hy, rfl⟩
    calc p ''ᵁ W' ≤ p ''ᵁ p ⁻¹ᵁ V := h1
      _ = p.opensRange ⊓ V := Scheme.Hom.image_preimage_eq_opensRange_inf p V
      _ ≤ V := inf_le_right
  have hWr : p ''ᵁ W' ≤ p.opensRange := Scheme.Hom.image_le_opensRange p W'
  have hpre : p ⁻¹ᵁ p ''ᵁ W' = W' := Scheme.Hom.preimage_image_eq p W'

  have hsq : (pull p M (p ''ᵁ W')) ∘ (fun g : Γ(X, p ''ᵁ W') => g • M.presheaf.map (homOfLE hWV).op s)
      = (fun g' : Γ(X', p ⁻¹ᵁ p ''ᵁ W') =>
          g' • ((Scheme.Modules.pullback p).obj M).presheaf.map (homOfLE ((Opens.map p.base).monotone hWV)).op
            (pull p M V s)) ∘ (p.app (p ''ᵁ W')) := by
    funext g
    simp only [Function.comp_apply]
    rw [pull_smul, map_pull]
  have h1 : Function.Bijective ((pull p M (p ''ᵁ W')) ∘
      (fun g : Γ(X, p ''ᵁ W') => g • M.presheaf.map (homOfLE hWV).op s)) :=
    (pull_bijective p M _ hWr).comp (hs hWV hWV)
  rw [hsq] at h1
  have h2 := (Function.Bijective.of_comp_iff _ (app_bijective p _ hWr)).mp h1

  clear hsq h1
  revert h2
  generalize_proofs e1
  revert e1
  rw [hpre]
  intro e1 h2
  exact h2

end OpenImmersionFibres

section Lifts

variable (S : ShortComplex X.Modules) (U : X.Opens)

theorem exists_lifts (hS : S.ShortExact) (hU : IsAffineOpen U) (s : Γ(S.X₃, U)) :
    ∃ (n : ℕ) (f : Fin n → Γ(X, U)) (t : ∀ i, Γ(S.X₂, X.basicOpen (f i))),
      (U ≤ ⨆ i, X.basicOpen (f i)) ∧
        ∀ i, S.g.app _ (t i) = S.X₃.presheaf.map (homOfLE (X.basicOpen_le (f i))).op s := by
  classical
  have hepi : Epi S.g := hS.epi_g
  have hloc := (Scheme.Modules.Hom.epi_iff_locallySurjective S.g).mp hepi U s
  have key : ∀ x : U, ∃ (fx : Γ(X, U)) (tx : Γ(S.X₂, X.basicOpen fx)), (x : X) ∈ X.basicOpen fx ∧
      S.g.app _ tx = S.X₃.presheaf.map (homOfLE (X.basicOpen_le fx)).op s := by
    rintro ⟨x, hx⟩
    obtain ⟨V, hVU, hxV, ⟨tV, htV⟩⟩ := hloc x hx
    obtain ⟨fx, hfV, hxf⟩ := hU.exists_basicOpen_le ⟨x, hxV⟩ hx
    refine ⟨fx, S.X₂.presheaf.map (homOfLE hfV).op tV, hxf, ?_⟩
    rw [← app_naturality, htV]
    simp only [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, homOfLE_comp]
  choose fx tx hxf htx using key
  obtain ⟨T, hT⟩ := hU.isCompact.elim_finite_subcover (fun x : U => (X.basicOpen (fx x) : Set X))
    (fun _ => (X.basicOpen _).isOpen) (fun y hy => Set.mem_iUnion.mpr ⟨⟨y, hy⟩, hxf ⟨y, hy⟩⟩)
  let e := T.equivFin
  refine ⟨T.card, fun i => fx (e.symm i).1, fun i => tx (e.symm i).1, ?_, fun i => htx _⟩
  intro y hy
  obtain ⟨x, hxT, hyx⟩ : ∃ x ∈ T, y ∈ (X.basicOpen (fx x) : Set X) := by
    simpa only [Set.mem_iUnion, exists_prop] using hT hy
  refine Opens.mem_iSup.mpr ⟨e ⟨x, hxT⟩, ?_⟩
  simp only [Equiv.symm_apply_apply]
  exact hyx

variable {n : ℕ} (f : Fin n → Γ(X, U))

abbrev D (i : Fin n) : X.Opens := X.basicOpen (f i)
abbrev D2 (i j : Fin n) : X.Opens := D U f i ⊓ D U f j
abbrev D3 (i j k : Fin n) : X.Opens := D U f i ⊓ D U f j ⊓ D U f k

variable (t : ∀ i, Γ(S.X₂, D U f i))

abbrev c (i j : Fin n) : Γ(S.X₂, D2 U f i j) :=
  S.X₂.presheaf.map (homOfLE inf_le_left).op (t i) - S.X₂.presheaf.map (homOfLE inf_le_right).op (t j)

omit t in
theorem tripleOverlap_le_left (i j k : Fin n) : D3 U f i j k ≤ D U f i := inf_le_left.trans inf_le_left
omit t in
theorem tripleOverlap_le_mid (i j k : Fin n) : D3 U f i j k ≤ D U f j := inf_le_left.trans inf_le_right
omit t in
theorem tripleOverlap_le_right (i j k : Fin n) : D3 U f i j k ≤ D U f k := inf_le_right

theorem res_c {O : X.Opens} (a b : Fin n) (h : O ≤ D2 U f a b) (ha : O ≤ D U f a) (hb : O ≤ D U f b) :
    S.X₂.presheaf.map (homOfLE h).op (c S U f t a b)
      = S.X₂.presheaf.map (homOfLE ha).op (t a) - S.X₂.presheaf.map (homOfLE hb).op (t b) := by
  rw [map_sub]
  simp only [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, homOfLE_comp]

variable (s : Γ(S.X₃, U)) (ht : ∀ i, S.g.app _ (t i) = S.X₃.presheaf.map (homOfLE (X.basicOpen_le (f i))).op s)
include ht

theorem g_c (i j : Fin n) : S.g.app _ (c S U f t i j) = 0 := by
  rw [map_sub, ← app_naturality, ← app_naturality, ht, ht]
  simp only [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, homOfLE_comp, sub_self]

omit ht in

theorem exists_u (hS : S.ShortExact) (hg : ∀ i j, S.g.app _ (c S U f t i j) = 0) (i j : Fin n) :
    ∃ u : Γ(S.X₁, D2 U f i j), S.f.app _ u = c S U f t i j := by
  haveI : Mono S.f := hS.mono_f
  exact Scheme.Modules.exists_app_eq_of_exact_of_app_eq_zero S hS.exact _ _ (hg i j)

omit ht in

theorem cocycle (hS : S.ShortExact) (u : ∀ i j, Γ(S.X₁, D2 U f i j)) (hu : ∀ i j, S.f.app _ (u i j) = c S U f t i j)
    (i j k : Fin n) :
    S.X₁.presheaf.map (homOfLE (le_inf (tripleOverlap_le_mid U f i j k) (tripleOverlap_le_right U f i j k))).op (u j k)
      - S.X₁.presheaf.map (homOfLE (le_inf (tripleOverlap_le_left U f i j k) (tripleOverlap_le_right U f i j k))).op (u i k)
      + S.X₁.presheaf.map (homOfLE (le_inf (tripleOverlap_le_left U f i j k) (tripleOverlap_le_mid U f i j k))).op (u i j) = 0 := by
  haveI : Mono S.f := hS.mono_f
  apply (Scheme.Modules.Hom.mono_iff_injective S.f).mp inferInstance (D3 U f i j k)
  rw [map_add, map_sub, map_zero, ← app_naturality, ← app_naturality, ← app_naturality, hu, hu, hu,
    res_c S U f t j k _ (tripleOverlap_le_mid U f i j k) (tripleOverlap_le_right U f i j k),
    res_c S U f t i k _ (tripleOverlap_le_left U f i j k) (tripleOverlap_le_right U f i j k),
    res_c S U f t i j _ (tripleOverlap_le_left U f i j k) (tripleOverlap_le_mid U f i j k)]
  abel

end Lifts

section Transport

variable (S : ShortComplex X.Modules) (U : X.Opens) (hU : IsAffineOpen U) {n : ℕ} (f : Fin n → Γ(X, U))
  (hcov : U ≤ ⨆ i, X.basicOpen (f i))

def cover : (U : Scheme.{u}).OrderedAffineCover where
  ι := ULift.{u} (Fin n)
  instLinearOrder := LinearOrder.lift' ULift.down ULift.down_injective
  U i := U.ι ⁻¹ᵁ D U f i.down
  isAffineOpen i := by
    rw [Scheme.preimage_basicOpen U.ι (f i.down)]
    have htop : IsAffineOpen (U.ι ⁻¹ᵁ U) := by
      rw [Scheme.Opens.ι_preimage_self]
      haveI : IsAffine (U : Scheme.{u}) := hU
      exact isAffineOpen_top _
    exact htop.basicOpen _
  iSup_eq_top := by
    apply top_unique
    intro y _
    have hy : U.ι.base y ∈ U := y.2
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (hcov hy)
    exact Opens.mem_iSup.mpr ⟨⟨i⟩, hi⟩

theorem cover_U (i : ULift.{u} (Fin n)) : (cover U hU f hcov).U i = U.ι ⁻¹ᵁ D U f i.down := rfl

abbrev F : OModulePresheaf (U : Scheme.{u}).toSpecΓ :=
  OModulePresheaf.ofModules (U : Scheme.{u}).toSpecΓ ((Scheme.Modules.pullback U.ι).obj S.X₁)

omit hU in

theorem isQuasicoherent_F
    (htriv : ∀ p : X, ∃ W : X.Opens, p ∈ W ∧
      Nonempty ((Scheme.Modules.pullback W.ι).obj S.X₁ ≅ SheafOfModules.unit W.toScheme.ringCatSheaf)) :
    (F S U).IsQuasicoherent := by
  refine OModulePresheaf.isQuasicoherent_ofModules_of_locallyTrivial _ _ fun y => ?_
  have hinv : Scheme.Modules.IsInvertible S.X₁ := ⟨htriv⟩
  obtain ⟨V, sV, hxV, hfr⟩ := hinv.exists_isFrameOn (U.ι.base y)

  let V' : X.Opens := V ⊓ U
  have hV'r : V' ≤ U.ι.opensRange := by rw [Scheme.Opens.opensRange_ι]; exact inf_le_right
  have hfr' : IsFrameOn (S.X₁.presheaf.map (homOfLE (inf_le_left : V' ≤ V)).op sV) V' :=
    (hfr.map (homOfLE (inf_le_left : V' ≤ V))).mono inf_le_left
  have hfr'' := isFrameOn_pull U.ι S.X₁ hV'r _ hfr'
  have hy : y ∈ U.ι ⁻¹ᵁ V' := ⟨hxV, y.2⟩
  exact ⟨U.ι ⁻¹ᵁ V', hy, hfr''.nonempty_pullback_iso_unit (U.ι ⁻¹ᵁ V') le_rfl le_rfl⟩

variable (u : ∀ i j, Γ(S.X₁, D2 U f i j))

theorem inter_le_pre (σ : (cover U hU f hcov).Idx 1) :
    (cover U hU f hcov).inter σ ≤ U.ι ⁻¹ᵁ D2 U f (σ.1 0).down (σ.1 1).down := fun y hy =>
  ⟨(cover U hU f hcov).inter_le σ 0 hy, (cover U hU f hcov).inter_le σ 1 hy⟩

def u' : (F S U).cochain (cover U hU f hcov) 1 := fun σ =>
  ((Scheme.Modules.pullback U.ι).obj S.X₁).presheaf.map (homOfLE (inter_le_pre U hU f hcov σ)).op
    (pull U.ι S.X₁ (D2 U f (σ.1 0).down (σ.1 1).down) (u (σ.1 0).down (σ.1 1).down))

theorem F_res_apply {O O' : (U : Scheme.{u}).Opens} (h : O ≤ O') (x : (F S U).obj O') :
    (F S U).res h x = ((Scheme.Modules.pullback U.ι).obj S.X₁).presheaf.map (homOfLE h).op x :=
  OModulePresheaf.ofModules_res_apply _ _ h x

set_option maxHeartbeats 6400000 in

theorem res_u'_eq (τ : (cover U hU f hcov).Idx 2) (j : Fin 3) (a b : Fin n)
    (e0 : (((cover U hU f hcov).face τ j).1 0).down = a) (e1 : (((cover U hU f hcov).face τ j).1 1).down = b)
    (h3 : (cover U hU f hcov).inter τ ≤ U.ι ⁻¹ᵁ D3 U f (τ.1 0).down (τ.1 1).down (τ.1 2).down)
    (hab3 : D3 U f (τ.1 0).down (τ.1 1).down (τ.1 2).down ≤ D2 U f a b) :
    (F S U).res ((cover U hU f hcov).inter_le_inter_face τ j) (u' S U hU f hcov u ((cover U hU f hcov).face τ j))
      = ((Scheme.Modules.pullback U.ι).obj S.X₁).presheaf.map (homOfLE h3).op
          (pull U.ι S.X₁ (D3 U f (τ.1 0).down (τ.1 1).down (τ.1 2).down) (S.X₁.presheaf.map (homOfLE hab3).op (u a b))) := by
  subst e0; subst e1
  rw [F_res_apply, u', ← map_pull]
  simp only [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, homOfLE_comp]

theorem face_val (τ : (cover U hU f hcov).Idx 2) (j : Fin 3) (k : Fin 2) :
    ((cover U hU f hcov).face τ j).1 k = τ.1 (j.succAbove k) := rfl

theorem d_u' (hcoc : ∀ i j k : Fin n,
      S.X₁.presheaf.map (homOfLE (le_inf (tripleOverlap_le_mid U f i j k) (tripleOverlap_le_right U f i j k))).op (u j k)
        - S.X₁.presheaf.map (homOfLE (le_inf (tripleOverlap_le_left U f i j k) (tripleOverlap_le_right U f i j k))).op (u i k)
        + S.X₁.presheaf.map (homOfLE (le_inf (tripleOverlap_le_left U f i j k) (tripleOverlap_le_mid U f i j k))).op (u i j) = 0) :
    (F S U).d (cover U hU f hcov) 1 (u' S U hU f hcov u) = 0 := by
  funext τ
  have h3 : (cover U hU f hcov).inter τ ≤ U.ι ⁻¹ᵁ D3 U f (τ.1 0).down (τ.1 1).down (τ.1 2).down := fun y hy =>
    ⟨⟨(cover U hU f hcov).inter_le τ 0 hy, (cover U hU f hcov).inter_le τ 1 hy⟩, (cover U hU f hcov).inter_le τ 2 hy⟩
  rw [OModulePresheaf.d_apply, Fin.sum_univ_three]
  rw [res_u'_eq S U hU f hcov u τ 0 (τ.1 1).down (τ.1 2).down rfl rfl h3
      (le_inf (tripleOverlap_le_mid U f _ _ _) (tripleOverlap_le_right U f _ _ _)),
    res_u'_eq S U hU f hcov u τ 1 (τ.1 0).down (τ.1 2).down rfl rfl h3
      (le_inf (tripleOverlap_le_left U f _ _ _) (tripleOverlap_le_right U f _ _ _)),
    res_u'_eq S U hU f hcov u τ 2 (τ.1 0).down (τ.1 1).down rfl rfl h3
      (le_inf (tripleOverlap_le_left U f _ _ _) (tripleOverlap_le_mid U f _ _ _))]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, one_smul, neg_one_smul, Pi.zero_apply]
  rw [show ((-1 : ℤ) ^ 2) = 1 by norm_num, one_smul, ← sub_eq_add_neg]
  have key2 := congrArg (pull U.ι S.X₁ (D3 U f (τ.1 0).down (τ.1 1).down (τ.1 2).down))
    (hcoc (τ.1 0).down (τ.1 1).down (τ.1 2).down)
  rw [pull_add, pull_sub, pull_zero] at key2
  have key3 := congrArg (((Scheme.Modules.pullback U.ι).obj S.X₁).presheaf.map (homOfLE h3).op) key2
  rw [map_add, map_sub, map_zero] at key3
  exact key3

def idx0 (i : Fin n) : (cover U hU f hcov).Idx 0 :=
  ⟨fun _ => ⟨i⟩, fun a b h => absurd (Subsingleton.elim (α := Fin 1) a b) (ne_of_lt h)⟩

theorem pre_le_inter_idx0 (i : Fin n) : U.ι ⁻¹ᵁ D U f i ≤ (cover U hU f hcov).inter (idx0 U hU f hcov i) :=
  le_iInf fun _ => le_rfl

def idx1 {a b : Fin n} (hab : a < b) : (cover U hU f hcov).Idx 1 :=
  ⟨![(⟨a⟩ : ULift.{u} (Fin n)), ⟨b⟩], by
    intro x y hxy
    fin_cases x <;> fin_cases y
    · exact absurd hxy (lt_irrefl _)
    · change a < b
      exact hab
    · exact absurd hxy (by decide)
    · exact absurd hxy (lt_irrefl _)⟩

theorem face_idx1_zero {a b : Fin n} (hab : a < b) :
    (cover U hU f hcov).face (idx1 U hU f hcov hab) 0 = idx0 U hU f hcov b := by
  apply Subtype.ext; funext k; fin_cases k; rfl

theorem face_idx1_one {a b : Fin n} (hab : a < b) :
    (cover U hU f hcov).face (idx1 U hU f hcov hab) 1 = idx0 U hU f hcov a := by
  apply Subtype.ext; funext k; fin_cases k; rfl

theorem inter_idx1 {a b : Fin n} (hab : a < b) :
    (cover U hU f hcov).inter (idx1 U hU f hcov hab) = U.ι ⁻¹ᵁ D2 U f a b := by
  refine le_antisymm (inter_le_pre U hU f hcov _) (le_iInf fun k => ?_)
  fin_cases k
  · exact fun y hy => hy.1
  · exact fun y hy => hy.2

theorem res_at_eq (c : (F S U).cochain (cover U hU f hcov) 0) {σ τ : (cover U hU f hcov).Idx 0} (e : σ = τ)
    {O : (U : Scheme.{u}).Opens} (hσ : O ≤ (cover U hU f hcov).inter σ) (hτ : O ≤ (cover U hU f hcov).inter τ) :
    (F S U).res hσ (c σ) = (F S U).res hτ (c τ) := by
  subst e; rfl

theorem map_injective_of_eq (N : (U : Scheme.{u}).Modules) {W W' : (U : Scheme.{u}).Opens} (h : W = W') (hle : W ≤ W') :
    Function.Injective (N.presheaf.map (homOfLE hle).op) := by
  subst h
  intro a b hab
  have : (homOfLE hle) = 𝟙 W := rfl
  rw [this, op_id, N.presheaf.map_id] at hab
  exact hab

theorem exists_v (v' : (F S U).cochain (cover U hU f hcov) 0)
    (hv' : (F S U).d (cover U hU f hcov) 0 v' = u' S U hU f hcov u) :
    ∃ v : ∀ i, Γ(S.X₁, D U f i), ∀ a b : Fin n, a < b →
      u a b = S.X₁.presheaf.map (homOfLE inf_le_right).op (v b) - S.X₁.presheaf.map (homOfLE inf_le_left).op (v a) := by
  have hDr : ∀ i, D U f i ≤ U.ι.opensRange := fun i => by
    rw [Scheme.Opens.opensRange_ι]; exact X.basicOpen_le _

  let w : ∀ i, Γ((Scheme.Modules.pullback U.ι).obj S.X₁, U.ι ⁻¹ᵁ D U f i) := fun i =>
    (F S U).res (pre_le_inter_idx0 U hU f hcov i) (v' (idx0 U hU f hcov i))
  choose v hv using fun i => (pull_bijective U.ι S.X₁ (D U f i) (hDr i)).2 (w i)
  refine ⟨v, fun a b hab => ?_⟩

  have hcomp := congrFun hv' (idx1 U hU f hcov hab)
  rw [OModulePresheaf.d_apply, Fin.sum_univ_two] at hcomp
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_one_smul] at hcomp
  have hle2 : (cover U hU f hcov).inter (idx1 U hU f hcov hab) ≤ U.ι ⁻¹ᵁ D2 U f a b :=
    (inter_idx1 U hU f hcov hab).le

  have hb' : (F S U).res ((cover U hU f hcov).inter_le_inter_face (idx1 U hU f hcov hab) 0)
        (v' ((cover U hU f hcov).face (idx1 U hU f hcov hab) 0))
      = ((Scheme.Modules.pullback U.ι).obj S.X₁).presheaf.map (homOfLE hle2).op
          (pull U.ι S.X₁ (D2 U f a b) (S.X₁.presheaf.map (homOfLE inf_le_right).op (v b))) := by
    rw [res_at_eq S U hU f hcov v' (face_idx1_zero U hU f hcov hab) _
      (hle2.trans (((Opens.map U.ι.base).monotone inf_le_right).trans (pre_le_inter_idx0 U hU f hcov b))),
      ← (F S U).res_res ((hle2.trans ((Opens.map U.ι.base).monotone inf_le_right))) (pre_le_inter_idx0 U hU f hcov b)]
    change (F S U).res _ (w b) = _
    rw [← hv b, F_res_apply, ← map_pull]
    simp only [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, homOfLE_comp]
  have ha' : (F S U).res ((cover U hU f hcov).inter_le_inter_face (idx1 U hU f hcov hab) 1)
        (v' ((cover U hU f hcov).face (idx1 U hU f hcov hab) 1))
      = ((Scheme.Modules.pullback U.ι).obj S.X₁).presheaf.map (homOfLE hle2).op
          (pull U.ι S.X₁ (D2 U f a b) (S.X₁.presheaf.map (homOfLE inf_le_left).op (v a))) := by
    rw [res_at_eq S U hU f hcov v' (face_idx1_one U hU f hcov hab) _
      (hle2.trans (((Opens.map U.ι.base).monotone inf_le_left).trans (pre_le_inter_idx0 U hU f hcov a))),
      ← (F S U).res_res ((hle2.trans ((Opens.map U.ι.base).monotone inf_le_left))) (pre_le_inter_idx0 U hU f hcov a)]
    change (F S U).res _ (w a) = _
    rw [← hv a, F_res_apply, ← map_pull]
    simp only [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, homOfLE_comp]
  rw [hb', ha'] at hcomp

  have hu' : u' S U hU f hcov u (idx1 U hU f hcov hab)
      = ((Scheme.Modules.pullback U.ι).obj S.X₁).presheaf.map (homOfLE hle2).op
          (pull U.ι S.X₁ (D2 U f a b) (u a b)) := rfl
  rw [hu', ← sub_eq_add_neg] at hcomp
  have hcomp' : ((Scheme.Modules.pullback U.ι).obj S.X₁).presheaf.map (homOfLE hle2).op
        (pull U.ι S.X₁ (D2 U f a b)
          (S.X₁.presheaf.map (homOfLE inf_le_right).op (v b) - S.X₁.presheaf.map (homOfLE inf_le_left).op (v a)))
      = ((Scheme.Modules.pullback U.ι).obj S.X₁).presheaf.map (homOfLE hle2).op
          (pull U.ι S.X₁ (D2 U f a b) (u a b)) := by
    rw [pull_sub, map_sub]
    exact hcomp
  have hinj1 := map_injective_of_eq U ((Scheme.Modules.pullback U.ι).obj S.X₁) (inter_idx1 U hU f hcov hab) hle2
  have hinj2 := (pull_bijective U.ι S.X₁ (D2 U f a b) ((inf_le_left).trans (hDr a))).1
  exact (hinj2 (hinj1 hcomp')).symm

end Transport

section Glue

variable (S : ShortComplex X.Modules) (U : X.Opens) {n : ℕ} (f : Fin n → Γ(X, U))
  (t : ∀ i, Γ(S.X₂, D U f i)) (v : ∀ i, Γ(S.X₁, D U f i)) (s : Γ(S.X₃, U))

theorem surjective_aux (hcov : U ≤ ⨆ i, X.basicOpen (f i))
    (ht : ∀ i, S.g.app _ (t i) = S.X₃.presheaf.map (homOfLE (X.basicOpen_le (f i))).op s)
    (u : ∀ i j, Γ(S.X₁, D2 U f i j)) (hu : ∀ i j, S.f.app _ (u i j) = c S U f t i j)
    (huv : ∀ a b : Fin n, a < b →
      u a b = S.X₁.presheaf.map (homOfLE inf_le_right).op (v b) - S.X₁.presheaf.map (homOfLE inf_le_left).op (v a)) :
    ∃ tU : Γ(S.X₂, U), S.g.app U tU = s := by

  let t' : ∀ i, Γ(S.X₂, D U f i) := fun i => t i + S.f.app _ (v i)

  have hlt : ∀ a b : Fin n, a < b →
      S.X₂.presheaf.map (homOfLE (inf_le_left : D2 U f a b ≤ D U f a)).op (t' a)
        = S.X₂.presheaf.map (homOfLE (inf_le_right : D2 U f a b ≤ D U f b)).op (t' b) := by
    intro a b hab
    have h1 := hu a b
    rw [huv a b hab, map_sub, ← app_naturality, ← app_naturality] at h1

    simp only [t', map_add]
    rw [sub_eq_sub_iff_add_eq_add] at h1
    exact h1.symm.trans (add_comm _ _)
  let Obj39 : TopCat.Sheaf Ab X := ⟨S.X₂.presheaf, S.X₂.isSheaf⟩
  let Obj40 : TopCat.Sheaf Ab X := ⟨S.X₃.presheaf, S.X₃.isSheaf⟩
  let ι : Type u := ULift.{u} (Fin n)
  let Dι : ι → X.Opens := fun i => D U f i.down
  have hcovι : U ≤ iSup Dι := by
    intro x hx
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (hcov hx)
    exact Opens.mem_iSup.mpr ⟨⟨i⟩, hi⟩
  have hcompat : TopCat.Presheaf.IsCompatible Obj39.1 Dι (fun i => t' i.down) := by
    rintro ⟨a⟩ ⟨b⟩
    rcases lt_trichotomy a b with hab | rfl | hba
    · exact hlt a b hab
    · rfl
    · have := congrArg (S.X₂.presheaf.map (homOfLE (le_of_eq (inf_comm (D U f a) (D U f b)))).op) (hlt b a hba)
      simp only [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, homOfLE_comp] at this
      exact this.symm
  obtain ⟨tU, htU, -⟩ := Obj39.existsUnique_gluing' Dι U (fun i => homOfLE (X.basicOpen_le (f i.down))) hcovι
    (fun i => t' i.down) hcompat
  refine ⟨tU, ?_⟩
  apply Obj40.eq_of_locally_eq' Dι U (fun i => homOfLE (X.basicOpen_le (f i.down))) hcovι
  rintro ⟨i⟩
  change S.X₃.presheaf.map _ (S.g.app U tU) = S.X₃.presheaf.map _ s
  rw [app_naturality]
  change S.g.app _ (S.X₂.presheaf.map (homOfLE (X.basicOpen_le (f i))).op tU) = _
  rw [show S.X₂.presheaf.map (homOfLE (X.basicOpen_le (f i))).op tU = t' i from htU ⟨i⟩]
  simp only [t', map_add, ht]
  rw [← comp_app_apply, S.zero, zero_app_apply, add_zero]

end Glue

theorem surjective_app (S : ShortComplex X.Modules) (hS : S.ShortExact)
    (htriv : ∀ p : X, ∃ W : X.Opens, p ∈ W ∧
      Nonempty ((Scheme.Modules.pullback W.ι).obj S.X₁ ≅ SheafOfModules.unit W.toScheme.ringCatSheaf))
    (U : X.Opens) (hU : IsAffineOpen U) :
    Function.Surjective (S.g.app U) := by
  intro s
  obtain ⟨n, f, t, hcov, ht⟩ := exists_lifts S U hS hU s
  have hg := g_c S U f t s ht
  choose u hu using exists_u S U f t hS hg
  have hcoc := cocycle S U f t hS u hu

  haveI : IsAffine (U : Scheme.{u}) := hU
  have hF := isQuasicoherent_F S U htriv
  have hd : (F S U).d (cover U hU f hcov) 1 (u' S U hU f hcov u) = 0 := d_u' S U hU f hcov u hcoc
  obtain ⟨v', hv'⟩ := OModulePresheaf.ker_d_succ_le_range_d_of_isQuasicoherent (F S U) hF (cover U hU f hcov) 0
    (LinearMap.mem_ker.mpr hd)
  obtain ⟨v, huv⟩ := exists_v S U hU f hcov u v' hv'
  exact surjective_aux S U f t v s hcov ht u hu huv

end AlgebraicGeometry.Scheme.Modules.ShortExactAffineSections

end

open CategoryTheory CategoryTheory.Limits _root_.CategoryTheory.MonoidalCategory _root_.AlgebraicGeometry _root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_surjective_app_of_shortExact_of_locallyTrivial.AlgebraicGeometry in
theorem solution
    {X : Scheme.{u}} (S : ShortComplex X.Modules) (hS : S.ShortExact)
    (htriv : ∀ p : X, ∃ W : X.Opens, p ∈ W ∧
      Nonempty ((Scheme.Modules.pullback W.ι).obj S.X₁ ≅ SheafOfModules.unit W.toScheme.ringCatSheaf))
    (U : X.Opens) (hU : IsAffineOpen U) :
    Function.Surjective (S.g.app U) :=
  Scheme.Modules.ShortExactAffineSections.surjective_app S hS htriv U hU
end S_AlgebraicGeometry_Scheme_Modules_surjective_app_of_shortExact_of_locallyTrivial
end FermatProofs
end
section
attribute [-instance] AlgebraicGeometry.OModulePresheaf.isScalarTower AlgebraicGeometry.Scheme.OrderedAffineCover.instLinearOrder AlgebraicGeometry.OModulePresheaf.module AlgebraicGeometry.Scheme.OrderedAffineCover.instFintype AlgebraicGeometry.Scheme.OrderedAffineCover.instFintypeIdx AlgebraicGeometry.OModulePresheaf.addCommGroup AlgebraicGeometry.Scheme.OrderedAffineCover.instDecidableEqIdx AlgebraicGeometry.OModulePresheaf.moduleSections TwoChartCech.Sections.M0_moduleA TwoChartCech.Sections.M1_module TwoChartCech.Cover.A01_algebra TwoChartCech.Cover.A0_algebra TwoChartCech.Cover.A1_commRing TwoChartCech.Cover.A1_algebra TwoChartCech.Sections.M01_module TwoChartCech.Sections.M0_addCommGroup TwoChartCech.Sections.M0_tower TwoChartCech.Sections.M01_addCommGroup TwoChartCech.Cover.A0_commRing TwoChartCech.Sections.M1_tower TwoChartCech.Sections.M01_moduleA TwoChartCech.Sections.M0_module TwoChartCech.Sections.M1_moduleA TwoChartCech.Sections.M1_addCommGroup TwoChartCech.Cover.A01_commRing TwoChartCech.Sections.M01_tower CoherentBaseChange.TwoTermComplex.C0_module CoherentBaseChange.TwoTermComplex.C0_addCommGroup CoherentBaseChange.TwoTermComplex.C1_module CoherentBaseChange.TwoTermComplex.C1_addCommGroup CoherentBaseChange.TwoTermComplex.C0_free CoherentBaseChange.TwoTermComplex.C1_finite CoherentBaseChange.TwoTermComplex.C0_finite CoherentBaseChange.TwoTermComplex.C1_free PresheafOfModules.instMonoidalClosed PresheafOfModules.InternalHom.instModuleCarrierObjOppositeCommRingCatSubtypePiFamilyMemAddSubgroupNaturalFamilies PresheafOfModules.InternalHom.instModuleCarrierObjOppositeRingCatCompCommRingCatForget₂RingHomCarrierCarrierAbPresheaf PresheafOfModules.InternalHom.instSMulCarrierObjOppositeCommRingCatSubtypePiFamilyMemAddSubgroupNaturalFamilies AlgebraicGeometry.Scheme.PresheafOfModules.symmetricCategory SheafOfModules.instFaithfulRingSheafPModToPMod
attribute [-instance] SheafOfModules.symmetricCategory AlgebraicGeometry.Scheme.PresheafOfModules.monoidalCategory AlgebraicGeometry.Scheme.PresheafOfModules.monoidalClosed SheafOfModules.instFullRingSheafPModToPMod SheafOfModules.monoidalCategory AlgebraicGeometry.Scheme.Modules.symmetricCategory SheafOfModules.monoidalClosed SheafOfModules.instIsLocalizationPModRingSheafSheafifyFunctorPresheafW SheafOfModules.sheafifyFunctor_monoidal AlgebraicGeometry.Scheme.Modules.monoidalClosed AlgebraicGeometry.instMonoidalPresheafOfModulesModulesSheafify AlgebraicGeometry.Scheme.Modules.monoidalCategory AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx AlgebraicGeometry.Scheme.Hom.opensMapFinal AlgebraicGeometry.RelPicard.RigidifiedLineBundle.setoid AlgebraicGeometry.RelPicard.RigidifiedLineBundle.instInhabited
attribute [-simp] AlgebraicGeometry.Scheme.OrderedAffineCover.mk.injEq AlgebraicGeometry.OModulePresheaf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.sizeOf_spec AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U1 AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U0 TwoChartCech.Sections.mk.injEq TwoChartCech.Cover.mk.injEq TwoChartCech.GrothendieckComplex.mk.injEq TwoChartCech.Sections.mk.sizeOf_spec TwoChartCech.Cover.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r0_apply TwoChartCech.GrothendieckComplex.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r1_apply CoherentBaseChange.TwoTermComplex.mk.sizeOf_spec CoherentBaseChange.TwoTermComplex.mk.injEq AlgebraicGeometry.Scheme.Modules.tensorSections_zero_right AlgebraicGeometry.Scheme.Modules.map_unitSection AlgebraicGeometry.Scheme.Modules.tensorSectionsBilin_apply AlgebraicGeometry.Scheme.Modules.tensorPowSection_zero AlgebraicGeometry.Scheme.Modules.tensorSections_zero_left PresheafOfModules.InternalHom.presheaf_map_apply PresheafOfModules.InternalHom.curryFamily_app PresheafOfModules.InternalHom.add_app PresheafOfModules.InternalHom.smul_app PresheafOfModules.InternalHom.zero_app PresheafOfModules.ihomObj_map_val PresheafOfModules.ihomFunctor_map PresheafOfModules.InternalHom.restrict_app PresheafOfModules.InternalHom.postcomp_app PresheafOfModules.InternalHom.neg_app PresheafOfModules.curry'_app_val PresheafOfModules.InternalHom.presheaf_obj PresheafOfModules.ihomFunctor_obj PresheafOfModules.ihomObj_obj PresheafOfModules.InternalHom.sub_app PresheafOfModules.ihomMap_app_val SheafOfModules.tensorUnit_eq
attribute [-simp] AlgebraicGeometry.Scheme.Modules.tensorUnit_eq AlgebraicGeometry.Scheme.Modules.tensorPow_zero AlgebraicGeometry.Scheme.Modules.tensorPow_succ AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq AlgebraicGeometry.RelPicard.RigidifiedLineBundle.mk.sizeOf_spec AlgebraicGeometry.RelPicard.RigidifiedLineBundle.mk.injEq NeronModelInfra.specGenericFibreInclusion_eq NeronModelInfra.genericFibreRestrict_coe_comp_snd NeronModelInfra.genericFibreRestrict_coe_comp_fst

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry

theorem AlgebraicGeometry.Scheme.Modules.surjective_app_of_shortExact_of_locallyTrivial
    {X : Scheme.{u}} (S : ShortComplex X.Modules) (hS : S.ShortExact)
    (htriv : ∀ p : X, ∃ W : X.Opens, p ∈ W ∧
      Nonempty ((Scheme.Modules.pullback W.ι).obj S.X₁ ≅ SheafOfModules.unit W.toScheme.ringCatSheaf))
    (U : X.Opens) (hU : IsAffineOpen U) :
    Function.Surjective (S.g.app U) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_surjective_app_of_shortExact_of_locallyTrivial.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_IdealSheafData_IsInvertible_eulerChar_sectionsOf_tensor_invModule_eq
attribute [-instance] AlgebraicGeometry.Scheme.Modules.preservesBinaryProducts_opensMap AlgebraicGeometry.Scheme.Modules.pullback_monoidal AlgebraicGeometry.Scheme.Modules.sheafify_isLocalization' AlgebraicGeometry.Scheme.Modules.preservesTerminal_opensMap AlgebraicGeometry.Scheme.Modules.pullback₀_monoidal AlgebraicGeometry.Scheme.Modules.preservesFiniteProducts_opensMap AlgebraicGeometry.Scheme.Modules.instLiftingPresheafOfModulesSheafifyPresheafWOpensCarrierCarrierCommRingCatGrothendieckTopologyObjFunctorOppositeIsSheafSheafCompPullback₀Pullback PresheafOfModules.PullbackMonoidal.pullback_monoidal PresheafOfModules.PullbackMonoidal.isIso_δ PresheafOfModules.pushforward_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_η PresheafOfModules.free_monoidal PresheafOfModules.restrictScalars_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_pullback_oplax_tensorator PresheafOfModules.pullback_oplaxMonoidal PresheafOfModules.PullbackMonoidal.instPreservesColimitsOfSizeCompOppositeCommRingCatRingCatForget₂RingHomCarrierCarrierPb PresheafOfModules.pullback_monoidal' SheafOfModules.isIso_ihomModelToIhom AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I AlgebraicGeometry.ChowDatum.hι_closed AlgebraicGeometry.ChowDatumProj.hιN_closed
attribute [-instance] AlgebraicGeometry.ChowDatumProj.hp_proper AlgebraicGeometry.ChowDatum.hp_isoU AlgebraicGeometry.ChowDatum.hp_proper AlgebraicGeometry.ProjSpace.algebraAway AlgebraicGeometry.ProjSpace.instIsProperProdOverπ AlgebraicGeometry.ChowDatumProj.hp_isoU AlgebraicGeometry.ProjSpace.isProper_π AlgebraicGeometry.ProjSpace.finiteType_mvPolynomial ProjSpaceCech.GradedModule.H.module ProjSpaceCech.GradedModule.H.addCommGroup ProjSpaceCech.GradedModule.sec.instAdd ProjSpaceCech.GradedModule.sec.instNeg ProjSpaceCech.GradedModule.addCommGroup₂ ProjSpaceCech.GradedModule.Frac.setoid ProjSpaceCech.GradedModule.modR ProjSpaceCech.GradedModule.sec.instModule ProjSpaceCech.GradedModule.sec.instAddCommGroup ProjSpaceCech.GradedModule.sec.instZero ProjSpaceCech.GradedModule.Presentation.fJ ProjSpaceCech.GradedModule.sec.instSMul ProjSpaceCech.Twist.H.module ProjSpaceCech.Idx.instFintype ProjSpaceCech.Twist.H.addCommGroup ProjSpaceCech.Idx.instDecidableEq ProjSpaceCech.Twist.Mon.instDecidableEq ProjSpaceCech.Twist.cochain.instAddCommGroup ProjSpaceCech.Twist.cochain.instModule
attribute [-simp] PresheafOfModules.freeεIso_hom_app PresheafOfModules.freeμIso_hom_app AlgebraicGeometry.Scheme.Modules.tensorPow_zero AlgebraicGeometry.Scheme.Modules.tensorPow_succ AlgebraicGeometry.Scheme.Modules.tensorSections_zero_right AlgebraicGeometry.Scheme.Modules.map_unitSection AlgebraicGeometry.Scheme.Modules.tensorSectionsBilin_apply AlgebraicGeometry.Scheme.Modules.tensorPowSection_zero AlgebraicGeometry.Scheme.Modules.tensorSections_zero_left AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_neg AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_zero AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_sub AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_add PresheafOfModules.InternalHom.IsSheafAux.appAt_toPresheafHom SheafOfModules.ihomSectionsEquivFamily_unit AlgebraicGeometry.Scheme.Modules.restrictHomEquivFamily_apply SheafOfModules.ihomEval_unit_app AlgebraicGeometry.Scheme.Modules.ihomEval_zero_right AlgebraicGeometry.Scheme.Modules.ihomEval_zero_left AlgebraicGeometry.Scheme.Modules.homOfFamily_app_apply SheafOfModules.unit_ihomSectionsEquivFamily AlgebraicGeometry.Scheme.Modules.familyOfHom_app AlgebraicGeometry.Scheme.Modules.restrictUnitIso_hom_app_apply AlgebraicGeometry.Scheme.Modules.restrictUnitIso_inv_app_apply AlgebraicGeometry.Scheme.Modules.restrictHomOfFamily_app_apply AlgebraicGeometry.Scheme.Modules.restrictHomEquivFamily_symm_apply AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec
attribute [-simp] AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq AlgebraicGeometry.OModulePresheaf.prod_obj AlgebraicGeometry.OModulePresheaf.restrOpen_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq AlgebraicGeometry.OModulePresheaf.pushforward_obj AlgebraicGeometry.OModulePresheaf.im_obj AlgebraicGeometry.OModulePresheaf.pow_obj AlgebraicGeometry.OModulePresheaf.fstHom_app AlgebraicGeometry.OModulePresheaf.ker_obj AlgebraicGeometry.OModulePresheaf.coker_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U AlgebraicGeometry.OModulePresheaf.sndHom_app AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq AlgebraicGeometry.ChowDatumProj.mk.sizeOf_spec AlgebraicGeometry.ChowDatum.mk.sizeOf_spec AlgebraicGeometry.ChowDatumProj.mk.injEq AlgebraicGeometry.ChowDatum.mk.injEq ProjSpaceCech.GradedModule.mk.injEq ProjSpaceCech.GradedModule.mk.sizeOf_spec ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec ProjSpaceCech.GradedModule.Presentation.mk.injEq ProjSpaceCech.GradedModule.Frac.mk.injEq ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.shift_toLinearMap ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.mk.injEq

set_option autoImplicit false

universe u

p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry"

namespace EulerCharInvertibleIdealTwist

variable {k : Type u} [Field k] {X : Scheme.{u}}

theorem app_naturality {M N : X.Modules} (φ : M ⟶ N) {U V : X.Opens} (i : V ⟶ U) (m : Γ(M, U)) :
    φ.app V (M.presheaf.map i.op m) = N.presheaf.map i.op (φ.app U m) :=
  PresheafOfModules.naturality_apply φ.val i.op m

noncomputable def appₗ (x : X ⟶ Spec (CommRingCat.of k)) {M N : X.Modules} (φ : M ⟶ N) (U : X.Opens) :
    letI := Scheme.TwoAffineOpenCover.moduleSectionsOfHom x M U
    letI := Scheme.TwoAffineOpenCover.moduleSectionsOfHom x N U
    Γ(M, U) →ₗ[k] Γ(N, U) :=
  letI := Scheme.TwoAffineOpenCover.moduleSectionsOfHom x M U
  letI := Scheme.TwoAffineOpenCover.moduleSectionsOfHom x N U
  { toFun := fun m => φ.app U m
    map_add' := fun a b => map_add _ a b
    map_smul' := fun r m => by
      show φ.app U ((Scheme.TwoAffineOpenCover.algebraOfHom x U).algebraMap r • m)
        = (Scheme.TwoAffineOpenCover.algebraOfHom x U).algebraMap r • φ.app U m
      exact Scheme.Modules.Hom.app_smul φ _ m }

variable (x : X ⟶ Spec (CommRingCat.of k)) (𝒱 : X.TwoAffineOpenCover)

noncomputable def app0 {M N : X.Modules} (φ : M ⟶ N) : (𝒱.sectionsOf x M).M0 →ₗ[k] (𝒱.sectionsOf x N).M0 :=
  appₗ x φ 𝒱.U0

noncomputable def appChartOne {M N : X.Modules} (φ : M ⟶ N) : (𝒱.sectionsOf x M).M1 →ₗ[k] (𝒱.sectionsOf x N).M1 :=
  appₗ x φ 𝒱.U1

noncomputable def appOverlap {M N : X.Modules} (φ : M ⟶ N) : (𝒱.sectionsOf x M).M01 →ₗ[k] (𝒱.sectionsOf x N).M01 :=
  appₗ x φ (𝒱.U0 ⊓ 𝒱.U1)

theorem appChartZero_apply {M N : X.Modules} (φ : M ⟶ N) (m : Γ(M, 𝒱.U0)) :
    app0 x 𝒱 φ (show (𝒱.sectionsOf x M).M0 from m) = φ.app 𝒱.U0 m := rfl
theorem appChartOne_apply {M N : X.Modules} (φ : M ⟶ N) (m : Γ(M, 𝒱.U1)) :
    appChartOne x 𝒱 φ (show (𝒱.sectionsOf x M).M1 from m) = φ.app 𝒱.U1 m := rfl
theorem appOverlap_apply {M N : X.Modules} (φ : M ⟶ N) (m : Γ(M, 𝒱.U0 ⊓ 𝒱.U1)) :
    appOverlap x 𝒱 φ (show (𝒱.sectionsOf x M).M01 from m) = φ.app (𝒱.U0 ⊓ 𝒱.U1) m := rfl

theorem appOverlap_comp_cechDiff {M N : X.Modules} (φ : M ⟶ N) :
    appOverlap x 𝒱 φ ∘ₗ (𝒱.sectionsOf x M).cechDiff
      = (𝒱.sectionsOf x N).cechDiff ∘ₗ (app0 x 𝒱 φ).prodMap (appChartOne x 𝒱 φ) := by
  refine LinearMap.ext fun s => ?_
  obtain ⟨s0, s1⟩ := s
  simp only [LinearMap.comp_apply, LinearMap.prodMap_apply, TwoChartCech.Sections.cechDiff_apply, map_sub]
  congr 1
  · exact app_naturality φ (homOfLE inf_le_right) s1
  · exact app_naturality φ (homOfLE inf_le_left) s0

theorem injective_app_of_mono {M N : X.Modules} (φ : M ⟶ N) [Mono φ] (U : X.Opens) :
    Function.Injective (φ.app U) := by
  have h : Mono ((Scheme.Modules.toPresheaf X).map φ) := inferInstance
  have h' : @Mono ((X.Opens)ᵒᵖ ⥤ Ab.{u}) _ _ _ ((Scheme.Modules.toPresheaf X).map φ) := h
  have hU := (NatTrans.mono_iff_mono_app ((Scheme.Modules.toPresheaf X).map φ)).mp h' (Opposite.op U)
  exact (AddCommGrpCat.mono_iff_injective _).mp hU

theorem exact_app (S : ShortComplex X.Modules) (hS : S.Exact) [Mono S.f] (U : X.Opens) :
    Function.Exact (S.f.app U) (S.g.app U) := by
  intro m
  constructor
  · intro hm
    obtain ⟨e, he⟩ := Scheme.Modules.exists_app_eq_of_exact_of_app_eq_zero S hS U m hm
    exact ⟨e, he⟩
  · rintro ⟨e, rfl⟩
    change (S.f.app U ≫ S.g.app U) e = 0
    rw [← Scheme.Modules.Hom.comp_app, S.zero, Scheme.Modules.Hom.zero_app]
    rfl

omit [Field k] in
theorem exact_prodMap {A₁ A₂ A₃ B₁ B₂ B₃ : Type u} {R : Type u} [CommRing R]
    [AddCommGroup A₁] [Module R A₁] [AddCommGroup A₂] [Module R A₂] [AddCommGroup A₃] [Module R A₃]
    [AddCommGroup B₁] [Module R B₁] [AddCommGroup B₂] [Module R B₂] [AddCommGroup B₃] [Module R B₃]
    {f₁ : A₁ →ₗ[R] A₂} {f₂ : A₂ →ₗ[R] A₃} {g₁ : B₁ →ₗ[R] B₂} {g₂ : B₂ →ₗ[R] B₃}
    (hf : Function.Exact f₁ f₂) (hg : Function.Exact g₁ g₂) :
    Function.Exact (f₁.prodMap g₁) (f₂.prodMap g₂) := by
  rintro ⟨a, b⟩
  constructor
  · intro h
    rw [LinearMap.prodMap_apply, Prod.mk_eq_zero] at h
    obtain ⟨a', rfl⟩ := (hf a).mp h.1
    obtain ⟨b', rfl⟩ := (hg b).mp h.2
    exact ⟨(a', b'), rfl⟩
  · rintro ⟨⟨a', b'⟩, h⟩
    rw [LinearMap.prodMap_apply, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [LinearMap.prodMap_apply, Prod.mk_eq_zero]
    exact ⟨(hf _).mpr ⟨a', rfl⟩, (hg _).mpr ⟨b', rfl⟩⟩

theorem injective_appChartZero {M N : X.Modules} (φ : M ⟶ N) [Mono φ] : Function.Injective (app0 x 𝒱 φ) :=
  injective_app_of_mono φ 𝒱.U0
theorem injective_appChartOne {M N : X.Modules} (φ : M ⟶ N) [Mono φ] : Function.Injective (appChartOne x 𝒱 φ) :=
  injective_app_of_mono φ 𝒱.U1
theorem injective_appOverlap {M N : X.Modules} (φ : M ⟶ N) [Mono φ] : Function.Injective (appOverlap x 𝒱 φ) :=
  injective_app_of_mono φ _

theorem exact_appChartZero (S : ShortComplex X.Modules) (hS : S.Exact) [Mono S.f] :
    Function.Exact (app0 x 𝒱 S.f) (app0 x 𝒱 S.g) := exact_app S hS 𝒱.U0
theorem exact_appChartOne (S : ShortComplex X.Modules) (hS : S.Exact) [Mono S.f] :
    Function.Exact (appChartOne x 𝒱 S.f) (appChartOne x 𝒱 S.g) := exact_app S hS 𝒱.U1
theorem exact_appOverlap (S : ShortComplex X.Modules) (hS : S.Exact) [Mono S.f] :
    Function.Exact (appOverlap x 𝒱 S.f) (appOverlap x 𝒱 S.g) := exact_app S hS _

theorem chi_additive (S : ShortComplex X.Modules) (hS : S.ShortExact)
    (htriv : ∀ p : X, ∃ W : X.Opens, p ∈ W ∧
      Nonempty ((Scheme.Modules.pullback W.ι).obj S.X₁ ≅ SheafOfModules.unit W.toScheme.ringCatSheaf))
    [FiniteDimensional k (𝒱.sectionsOf x S.X₁).H0] [FiniteDimensional k (𝒱.sectionsOf x S.X₁).H1]
    [FiniteDimensional k (𝒱.sectionsOf x S.X₃).H0] [FiniteDimensional k (𝒱.sectionsOf x S.X₃).H1] :
    (Module.finrank k (𝒱.sectionsOf x S.X₂).H0 : ℤ) - Module.finrank k (𝒱.sectionsOf x S.X₂).H1
      = ((Module.finrank k (𝒱.sectionsOf x S.X₁).H0 : ℤ) - Module.finrank k (𝒱.sectionsOf x S.X₁).H1)
        + ((Module.finrank k (𝒱.sectionsOf x S.X₃).H0 : ℤ) - Module.finrank k (𝒱.sectionsOf x S.X₃).H1) := by
  haveI : Mono S.f := hS.mono_f
  have hsurj : ∀ U : X.Opens, IsAffineOpen U → Function.Surjective (S.g.app U) := fun U hU =>
    Scheme.Modules.surjective_app_of_shortExact_of_locallyTrivial S hS htriv U hU
  have hf₁ : Function.Injective ((app0 x 𝒱 S.f).prodMap (appChartOne x 𝒱 S.f)) := by
    rw [LinearMap.coe_prodMap]
    exact (injective_appChartZero x 𝒱 S.f).prodMap (injective_appChartOne x 𝒱 S.f)
  have hf₂ : Function.Surjective ((app0 x 𝒱 S.g).prodMap (appChartOne x 𝒱 S.g)) := by
    rw [LinearMap.coe_prodMap]
    exact Function.Surjective.prodMap (hsurj 𝒱.U0 𝒱.isAffineOpen_U0) (hsurj 𝒱.U1 𝒱.isAffineOpen_U1)
  have hg₂ : Function.Surjective (appOverlap x 𝒱 S.g) := hsurj _ 𝒱.isAffineOpen_inf
  have h := LinearMap.finrank_ker_sub_finrank_quotient_range_eq_add_of_exact
    (𝒱.sectionsOf x S.X₁).cechDiff (𝒱.sectionsOf x S.X₂).cechDiff (𝒱.sectionsOf x S.X₃).cechDiff
    ((app0 x 𝒱 S.f).prodMap (appChartOne x 𝒱 S.f)) ((app0 x 𝒱 S.g).prodMap (appChartOne x 𝒱 S.g))
    (appOverlap x 𝒱 S.f) (appOverlap x 𝒱 S.g)
    hf₁ (exact_prodMap (exact_appChartZero x 𝒱 S hS.exact) (exact_appChartOne x 𝒱 S hS.exact)) hf₂
    (injective_appOverlap x 𝒱 S.f) (exact_appOverlap x 𝒱 S hS.exact) hg₂
    (appOverlap_comp_cechDiff x 𝒱 S.f) (appOverlap_comp_cechDiff x 𝒱 S.g)
  exact h.2.2

theorem nonempty_linearEquiv_of_iso {M M' : X.Modules} (e : M ≅ M') :
    Nonempty ((𝒱.sectionsOf x M).H0 ≃ₗ[k] (𝒱.sectionsOf x M').H0) ∧
      Nonempty ((𝒱.sectionsOf x M).H1 ≃ₗ[k] (𝒱.sectionsOf x M').H1) := by
  obtain ⟨𝒱₀, h0, h1, ⟨f0⟩, ⟨f1⟩⟩ :=
    Scheme.TwoAffineOpenCover.exists_linearEquiv_sectionsOf_of_iso x x (Iso.refl X) (Category.id_comp x)
      𝒱 M' M (e ≪≫ ((Scheme.Modules.pullbackId X).app M').symm)
  obtain ⟨U0, U1, a0, a1, hsup, hinf⟩ := 𝒱₀
  obtain ⟨V0, V1, b0, b1, hsup', hinf'⟩ := 𝒱
  simp only [Iso.refl_hom, Scheme.Hom.id_preimage] at h0 h1
  subst h0 h1
  exact ⟨⟨f0⟩, ⟨f1⟩⟩

noncomputable def kerModuleIso (I : X.IdealSheafData) : I.subschemeι.ker.module ≅ I.module :=
  eqToIso (by rw [Scheme.IdealSheafData.ker_subschemeι])

set_option maxHeartbeats 3200000 in

noncomputable def tensorTwistIso (I : X.IdealSheafData) (L : X.Modules)
    (eId : I.module ⊗ Scheme.Modules.dual I.module ≅ 𝟙_ X.Modules) :
    I.subschemeι.ker.module ⊗ (L ⊗ I.invModule) ≅ L :=
  whiskerRightIso (kerModuleIso I) _ ≪≫ (α_ I.module L I.invModule).symm ≪≫
    whiskerRightIso (β_ I.module L) _ ≪≫ α_ L I.module I.invModule ≪≫ whiskerLeftIso L eId ≪≫ ρ_ L

end EulerCharInvertibleIdealTwist

noncomputable def EulerCharInvertibleIdealTwist.pt (k : Type u) [Field k] : Spec (CommRingCat.of k) := IsLocalRing.closedPoint k

theorem solution
    {k : Type u} [Field k] {X : Scheme.{u}} (x : X ⟶ Spec (CommRingCat.of k)) [IsProper x]
    {I : X.IdealSheafData} (hI : I.IsInvertible) {r : ℕ}
    (hZ : IsFinite (I.subschemeι ≫ x))
    (hdeg : ∀ t : Spec (CommRingCat.of k), (I.subschemeι ≫ x).finrank t = r)
    (L : X.Modules) (hL : Scheme.Modules.IsInvertible L)
    (𝒱 : X.TwoAffineOpenCover) :
    (Module.finrank k (𝒱.sectionsOf x (L ⊗ I.invModule)).H0 : ℤ)
        - Module.finrank k (𝒱.sectionsOf x (L ⊗ I.invModule)).H1
      = (Module.finrank k (𝒱.sectionsOf x L).H0 : ℤ) - Module.finrank k (𝒱.sectionsOf x L).H1 + r := by

  have hIinv : Scheme.Modules.IsInvertible I.invModule := hI.isInvertible_invModule
  have hImod : Scheme.Modules.IsInvertible I.module := hI.isInvertible_module
  have hF : Scheme.Modules.IsInvertible (L ⊗ I.invModule) := hL.tensor hIinv
  have hF1 : Scheme.Modules.IsLocallyFreeOfRank 1 (L ⊗ I.invModule) :=
    (Scheme.Modules.isLocallyFreeOfRank_one_iff_isInvertible _).mpr hF

  obtain ⟨S, hS, ⟨e₁⟩, ⟨e₂⟩, ⟨e₃⟩⟩ :=
    Scheme.Modules.exists_shortExact_ker_module_tensor_of_isClosedImmersion I.subschemeι (L ⊗ I.invModule) hF1

  obtain ⟨-, ⟨eId⟩⟩ := hImod.dual
  have e₁' : S.X₁ ≅ L := e₁ ≪≫ EulerCharInvertibleIdealTwist.tensorTwistIso I L eId
  have htriv : ∀ p : X, ∃ W : X.Opens, p ∈ W ∧
      Nonempty ((Scheme.Modules.pullback W.ι).obj S.X₁ ≅ SheafOfModules.unit W.toScheme.ringCatSheaf) := by
    intro p
    obtain ⟨W, hp, ⟨t⟩⟩ := hL.exists_trivialization p
    exact ⟨W, hp, ⟨(Scheme.Modules.pullback W.ι).mapIso e₁' ≪≫ t⟩⟩

  have hN : Scheme.Modules.IsInvertible
      ((Scheme.Modules.pullback I.subschemeι).obj (L ⊗ I.invModule)) := hF.pullback I.subschemeι
  obtain ⟨hfin3, hsub3, hdeg3⟩ :=
    Scheme.TwoAffineOpenCover.finite_H0_and_subsingleton_H1_sectionsOf_pushforward_of_isFinite
      x I.subschemeι hZ _ hN 𝒱

  have hfinL : Module.Finite k (𝒱.sectionsOf x L).H0 ∧ Module.Finite k (𝒱.sectionsOf x L).H1 :=
    (OModulePresheaf.cechFinite_toOrderedAffineCover_iff (OModulePresheaf.ofModules x L) 𝒱).mp
      (OModulePresheaf.cechFinite_ofModules_of_locallyTrivial x L hL.exists_trivialization
        𝒱.toOrderedAffineCover)

  obtain ⟨⟨t1₀⟩, ⟨t1₁⟩⟩ := EulerCharInvertibleIdealTwist.nonempty_linearEquiv_of_iso x 𝒱 e₁'
  obtain ⟨⟨t2₀⟩, ⟨t2₁⟩⟩ := EulerCharInvertibleIdealTwist.nonempty_linearEquiv_of_iso x 𝒱 e₂
  obtain ⟨⟨t3₀⟩, ⟨t3₁⟩⟩ := EulerCharInvertibleIdealTwist.nonempty_linearEquiv_of_iso x 𝒱 e₃
  haveI : FiniteDimensional k (𝒱.sectionsOf x S.X₁).H0 :=
    haveI := hfinL.1; Module.Finite.equiv t1₀.symm
  haveI : FiniteDimensional k (𝒱.sectionsOf x S.X₁).H1 :=
    haveI := hfinL.2; Module.Finite.equiv t1₁.symm
  haveI : FiniteDimensional k (𝒱.sectionsOf x S.X₃).H0 :=
    haveI := hfin3; Module.Finite.equiv t3₀.symm
  haveI hsub3' : Subsingleton (𝒱.sectionsOf x S.X₃).H1 := haveI := hsub3; t3₁.toEquiv.subsingleton
  haveI : FiniteDimensional k (𝒱.sectionsOf x S.X₃).H1 := inferInstance

  have hχ := EulerCharInvertibleIdealTwist.chi_additive x 𝒱 S hS htriv

  have h3 : Module.finrank k (𝒱.sectionsOf x S.X₃).H0 = r := by
    rw [t3₀.finrank_eq, hdeg3 (EulerCharInvertibleIdealTwist.pt k), hdeg]
  have h3' : Module.finrank k (𝒱.sectionsOf x S.X₃).H1 = 0 := Module.finrank_zero_of_subsingleton
  rw [t1₀.finrank_eq, t1₁.finrank_eq, t2₀.finrank_eq, t2₁.finrank_eq, h3, h3'] at hχ
  omega
end S_AlgebraicGeometry_Scheme_IdealSheafData_IsInvertible_eulerChar_sectionsOf_tensor_invModule_eq
end FermatProofs
end
section
attribute [-instance] AlgebraicGeometry.OModulePresheaf.isScalarTower AlgebraicGeometry.Scheme.OrderedAffineCover.instLinearOrder AlgebraicGeometry.OModulePresheaf.module AlgebraicGeometry.Scheme.OrderedAffineCover.instFintype AlgebraicGeometry.Scheme.OrderedAffineCover.instFintypeIdx AlgebraicGeometry.OModulePresheaf.addCommGroup AlgebraicGeometry.Scheme.OrderedAffineCover.instDecidableEqIdx AlgebraicGeometry.OModulePresheaf.moduleSections AlgebraicGeometry.Scheme.Modules.preservesBinaryProducts_opensMap AlgebraicGeometry.Scheme.Modules.pullback_monoidal AlgebraicGeometry.Scheme.Modules.sheafify_isLocalization' AlgebraicGeometry.Scheme.Modules.preservesTerminal_opensMap AlgebraicGeometry.Scheme.Modules.pullback₀_monoidal AlgebraicGeometry.Scheme.Modules.preservesFiniteProducts_opensMap AlgebraicGeometry.Scheme.Modules.instLiftingPresheafOfModulesSheafifyPresheafWOpensCarrierCarrierCommRingCatGrothendieckTopologyObjFunctorOppositeIsSheafSheafCompPullback₀Pullback PresheafOfModules.PullbackMonoidal.pullback_monoidal PresheafOfModules.PullbackMonoidal.isIso_δ PresheafOfModules.pushforward_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_η PresheafOfModules.free_monoidal PresheafOfModules.restrictScalars_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_pullback_oplax_tensorator PresheafOfModules.pullback_oplaxMonoidal PresheafOfModules.PullbackMonoidal.instPreservesColimitsOfSizeCompOppositeCommRingCatRingCatForget₂RingHomCarrierCarrierPb PresheafOfModules.pullback_monoidal' SheafOfModules.isIso_ihomModelToIhom AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module
attribute [-instance] DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I AlgebraicGeometry.ChowDatum.hι_closed AlgebraicGeometry.ChowDatumProj.hιN_closed AlgebraicGeometry.ChowDatumProj.hp_proper AlgebraicGeometry.ChowDatum.hp_isoU AlgebraicGeometry.ChowDatum.hp_proper AlgebraicGeometry.ProjSpace.algebraAway AlgebraicGeometry.ProjSpace.instIsProperProdOverπ AlgebraicGeometry.ChowDatumProj.hp_isoU AlgebraicGeometry.ProjSpace.isProper_π AlgebraicGeometry.ProjSpace.finiteType_mvPolynomial ProjSpaceCech.GradedModule.H.module ProjSpaceCech.GradedModule.H.addCommGroup ProjSpaceCech.GradedModule.sec.instAdd ProjSpaceCech.GradedModule.sec.instNeg ProjSpaceCech.GradedModule.addCommGroup₂ ProjSpaceCech.GradedModule.Frac.setoid ProjSpaceCech.GradedModule.modR ProjSpaceCech.GradedModule.sec.instModule ProjSpaceCech.GradedModule.sec.instAddCommGroup ProjSpaceCech.GradedModule.sec.instZero ProjSpaceCech.GradedModule.Presentation.fJ ProjSpaceCech.GradedModule.sec.instSMul ProjSpaceCech.Twist.H.module ProjSpaceCech.Idx.instFintype ProjSpaceCech.Twist.H.addCommGroup ProjSpaceCech.Idx.instDecidableEq ProjSpaceCech.Twist.Mon.instDecidableEq ProjSpaceCech.Twist.cochain.instAddCommGroup ProjSpaceCech.Twist.cochain.instModule
attribute [-simp] AlgebraicGeometry.Scheme.OrderedAffineCover.mk.injEq AlgebraicGeometry.OModulePresheaf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.mk.injEq PresheafOfModules.freeεIso_hom_app PresheafOfModules.freeμIso_hom_app AlgebraicGeometry.Scheme.Modules.tensorPow_zero AlgebraicGeometry.Scheme.Modules.tensorPow_succ AlgebraicGeometry.Scheme.Modules.tensorSections_zero_right AlgebraicGeometry.Scheme.Modules.map_unitSection AlgebraicGeometry.Scheme.Modules.tensorSectionsBilin_apply AlgebraicGeometry.Scheme.Modules.tensorPowSection_zero AlgebraicGeometry.Scheme.Modules.tensorSections_zero_left AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_neg AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_zero AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_sub AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_add PresheafOfModules.InternalHom.IsSheafAux.appAt_toPresheafHom SheafOfModules.ihomSectionsEquivFamily_unit AlgebraicGeometry.Scheme.Modules.restrictHomEquivFamily_apply SheafOfModules.ihomEval_unit_app AlgebraicGeometry.Scheme.Modules.ihomEval_zero_right AlgebraicGeometry.Scheme.Modules.ihomEval_zero_left AlgebraicGeometry.Scheme.Modules.homOfFamily_app_apply SheafOfModules.unit_ihomSectionsEquivFamily AlgebraicGeometry.Scheme.Modules.familyOfHom_app AlgebraicGeometry.Scheme.Modules.restrictUnitIso_hom_app_apply AlgebraicGeometry.Scheme.Modules.restrictUnitIso_inv_app_apply AlgebraicGeometry.Scheme.Modules.restrictHomOfFamily_app_apply AlgebraicGeometry.Scheme.Modules.restrictHomEquivFamily_symm_apply AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe
attribute [-simp] AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq AlgebraicGeometry.OModulePresheaf.prod_obj AlgebraicGeometry.OModulePresheaf.restrOpen_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq AlgebraicGeometry.OModulePresheaf.pushforward_obj AlgebraicGeometry.OModulePresheaf.im_obj AlgebraicGeometry.OModulePresheaf.pow_obj AlgebraicGeometry.OModulePresheaf.fstHom_app AlgebraicGeometry.OModulePresheaf.ker_obj AlgebraicGeometry.OModulePresheaf.coker_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U AlgebraicGeometry.OModulePresheaf.sndHom_app AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq AlgebraicGeometry.ChowDatumProj.mk.sizeOf_spec AlgebraicGeometry.ChowDatum.mk.sizeOf_spec AlgebraicGeometry.ChowDatumProj.mk.injEq AlgebraicGeometry.ChowDatum.mk.injEq ProjSpaceCech.GradedModule.mk.injEq ProjSpaceCech.GradedModule.mk.sizeOf_spec ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec ProjSpaceCech.GradedModule.Presentation.mk.injEq ProjSpaceCech.GradedModule.Frac.mk.injEq ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.shift_toLinearMap
attribute [-simp] ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.mk.injEq

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry

theorem AlgebraicGeometry.Scheme.IdealSheafData.IsInvertible.eulerChar_sectionsOf_tensor_invModule_eq
    {k : Type u} [Field k] {X : Scheme.{u}} (x : X ⟶ Spec (CommRingCat.of k)) [IsProper x]
    {I : X.IdealSheafData} (hI : I.IsInvertible) {r : ℕ}
    (hZ : IsFinite (I.subschemeι ≫ x))
    (hdeg : ∀ t : Spec (CommRingCat.of k), (I.subschemeι ≫ x).finrank t = r)
    (L : X.Modules) (hL : Scheme.Modules.IsInvertible L)
    (𝒱 : X.TwoAffineOpenCover) :
    (Module.finrank k (𝒱.sectionsOf x (L ⊗ I.invModule)).H0 : ℤ)
        - Module.finrank k (𝒱.sectionsOf x (L ⊗ I.invModule)).H1
      = (Module.finrank k (𝒱.sectionsOf x L).H0 : ℤ) - Module.finrank k (𝒱.sectionsOf x L).H1 + r := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_IdealSheafData_IsInvertible_eulerChar_sectionsOf_tensor_invModule_eq.solution
end
