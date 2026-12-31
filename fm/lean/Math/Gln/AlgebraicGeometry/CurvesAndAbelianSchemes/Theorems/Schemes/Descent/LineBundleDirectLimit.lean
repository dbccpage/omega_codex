import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheavesOfModules.SectionsTensor
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheavesOfModules.GluingOfCocycle
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.RelativePicard.Functor
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheavesOfModules.PullbackLocalSection
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Frames.GluingOfCocycle
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Frames.Pullback
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheafOfModules.PresheafInternalHom
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.CategoryTheory.PresheavesOfModules.LocalIsomorphismsMonoidal
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheafOfModules.Monoidal
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheavesOfModules.TensorPowerBasic
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Frames.Trivialisation
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.Algebra.DirectLimit
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Limits.SectionDescentDirectLimit
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Limits.SectionEqualityDirectLimit
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Limits.OpenCoverDirectLimit
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Frames.ExistsFrame
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Frames.IsomorphismOfCoveringFrames
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_Modules_exists_pullback_glueOfCocycle_iso
attribute [-instance] SheafOfModules.isIso_ihomModelToIhom PresheafOfModules.PullbackMonoidal.pullback_monoidal PresheafOfModules.PullbackMonoidal.isIso_δ PresheafOfModules.pushforward_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_η PresheafOfModules.free_monoidal PresheafOfModules.restrictScalars_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_pullback_oplax_tensorator PresheafOfModules.pullback_oplaxMonoidal PresheafOfModules.PullbackMonoidal.instPreservesColimitsOfSizeCompOppositeCommRingCatRingCatForget₂RingHomCarrierCarrierPb PresheafOfModules.pullback_monoidal' AlgebraicGeometry.Scheme.Modules.preservesBinaryProducts_opensMap AlgebraicGeometry.Scheme.Modules.pullback_monoidal AlgebraicGeometry.Scheme.Modules.sheafify_isLocalization' AlgebraicGeometry.Scheme.Modules.preservesTerminal_opensMap AlgebraicGeometry.Scheme.Modules.pullback₀_monoidal AlgebraicGeometry.Scheme.Modules.preservesFiniteProducts_opensMap AlgebraicGeometry.Scheme.Modules.instLiftingPresheafOfModulesSheafifyPresheafWOpensCarrierCarrierCommRingCatGrothendieckTopologyObjFunctorOppositeIsSheafSheafCompPullback₀Pullback
attribute [-simp] PresheafOfModules.InternalHom.IsSheafAux.appAt_toPresheafHom SheafOfModules.ihomSectionsEquivFamily_unit AlgebraicGeometry.Scheme.Modules.restrictHomEquivFamily_apply SheafOfModules.ihomEval_unit_app AlgebraicGeometry.Scheme.Modules.ihomEval_zero_right AlgebraicGeometry.Scheme.Modules.ihomEval_zero_left AlgebraicGeometry.Scheme.Modules.homOfFamily_app_apply SheafOfModules.unit_ihomSectionsEquivFamily AlgebraicGeometry.Scheme.Modules.familyOfHom_app AlgebraicGeometry.Scheme.Modules.restrictUnitIso_hom_app_apply AlgebraicGeometry.Scheme.Modules.restrictUnitIso_inv_app_apply AlgebraicGeometry.Scheme.Modules.restrictHomOfFamily_app_apply AlgebraicGeometry.Scheme.Modules.restrictHomEquivFamily_symm_apply PresheafOfModules.freeεIso_hom_app PresheafOfModules.freeμIso_hom_app

set_option autoImplicit false

p2m_open "CategoryTheory Opposite TopologicalSpace CategoryTheory.MonoidalCategory AlgebraicGeometry"

universe u

open AlgebraicGeometry.Scheme.Modules in
theorem solution
    {X X' : Scheme.{u}} (g : X' ⟶ X) {ι : Type u} {U : ι → X.Opens} (hU : ⨆ i, U i = ⊤)
    (c : Scheme.Modules.UnitCocycle U) :
    ∃ φ : (Scheme.Modules.pullback g).obj (Scheme.Modules.glueOfCocycle c) ≅ Scheme.Modules.glueOfCocycle (c.comap g),
      ∀ i, φ.hom.app (g ⁻¹ᵁ U i) (Scheme.Modules.pullbackLocalSection g (Scheme.Modules.glueFrame c i)) =
        Scheme.Modules.glueFrame (c.comap g) i := by

  have hU' : ⨆ i, g ⁻¹ᵁ U i = ⊤ := by
    rw [← Scheme.Hom.preimage_iSup, hU]
    rfl

  let e : ∀ i, Γ((Scheme.Modules.pullback g).obj (glueOfCocycle c), g ⁻¹ᵁ U i) :=
    fun i => pullbackLocalSection g (glueFrame c i)
  have he : ∀ i, IsFrameOn (e i) (g ⁻¹ᵁ U i) := fun i => (isFrameOn_glueFrame c i).pullbackLocalSection g

  have htrans : ∀ i j,
      ((Scheme.Modules.pullback g).obj (glueOfCocycle c)).presheaf.map
          (homOfLE (inf_le_right : g ⁻¹ᵁ U i ⊓ g ⁻¹ᵁ U j ≤ g ⁻¹ᵁ U j)).op (e j) =
        (c.comap g).u i j •
          ((Scheme.Modules.pullback g).obj (glueOfCocycle c)).presheaf.map
            (homOfLE (inf_le_left : g ⁻¹ᵁ U i ⊓ g ⁻¹ᵁ U j ≤ g ⁻¹ᵁ U i)).op (e i) := by
    intro i j
    have h1 : ((Scheme.Modules.pullback g).obj (glueOfCocycle c)).presheaf.map
        (homOfLE (inf_le_right : g ⁻¹ᵁ U i ⊓ g ⁻¹ᵁ U j ≤ g ⁻¹ᵁ U j)).op (e j) =
        pullbackLocalSection g ((glueOfCocycle c).presheaf.map (homOfLE (inf_le_right : U i ⊓ U j ≤ U j)).op
          (glueFrame c j)) :=
      map_homOfLE_pullbackLocalSection g (inf_le_right : U i ⊓ U j ≤ U j) (glueFrame c j)
    have h2 : ((Scheme.Modules.pullback g).obj (glueOfCocycle c)).presheaf.map
        (homOfLE (inf_le_left : g ⁻¹ᵁ U i ⊓ g ⁻¹ᵁ U j ≤ g ⁻¹ᵁ U i)).op (e i) =
        pullbackLocalSection g ((glueOfCocycle c).presheaf.map (homOfLE (inf_le_left : U i ⊓ U j ≤ U i)).op
          (glueFrame c i)) :=
      map_homOfLE_pullbackLocalSection g (inf_le_left : U i ⊓ U j ≤ U i) (glueFrame c i)
    rw [h1, h2, map_glueFrame_eq_smul c i j, pullbackLocalSection_smul]
    rfl
  obtain ⟨φ, hφ⟩ := exists_iso_glueOfCocycle_app_eq_glueFrame hU' (c.comap g) e he htrans
  exact ⟨φ, hφ⟩
end S_AlgebraicGeometry_Scheme_Modules_exists_pullback_glueOfCocycle_iso
end FermatProofs
end
section
attribute [-instance] AlgebraicGeometry.Scheme.Hom.opensMapFinal AlgebraicGeometry.RelPicard.RigidifiedLineBundle.setoid AlgebraicGeometry.RelPicard.RigidifiedLineBundle.instInhabited SheafOfModules.isIso_ihomModelToIhom PresheafOfModules.PullbackMonoidal.pullback_monoidal PresheafOfModules.PullbackMonoidal.isIso_δ PresheafOfModules.pushforward_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_η PresheafOfModules.free_monoidal PresheafOfModules.restrictScalars_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_pullback_oplax_tensorator PresheafOfModules.pullback_oplaxMonoidal PresheafOfModules.PullbackMonoidal.instPreservesColimitsOfSizeCompOppositeCommRingCatRingCatForget₂RingHomCarrierCarrierPb PresheafOfModules.pullback_monoidal' AlgebraicGeometry.Scheme.Modules.preservesBinaryProducts_opensMap AlgebraicGeometry.Scheme.Modules.pullback_monoidal AlgebraicGeometry.Scheme.Modules.sheafify_isLocalization' AlgebraicGeometry.Scheme.Modules.preservesTerminal_opensMap AlgebraicGeometry.Scheme.Modules.pullback₀_monoidal AlgebraicGeometry.Scheme.Modules.preservesFiniteProducts_opensMap AlgebraicGeometry.Scheme.Modules.instLiftingPresheafOfModulesSheafifyPresheafWOpensCarrierCarrierCommRingCatGrothendieckTopologyObjFunctorOppositeIsSheafSheafCompPullback₀Pullback
attribute [-simp] AlgebraicGeometry.RelPicard.RigidifiedLineBundle.mk.sizeOf_spec AlgebraicGeometry.RelPicard.RigidifiedLineBundle.mk.injEq NeronModelInfra.specGenericFibreInclusion_eq NeronModelInfra.genericFibreRestrict_coe_comp_snd NeronModelInfra.genericFibreRestrict_coe_comp_fst PresheafOfModules.InternalHom.IsSheafAux.appAt_toPresheafHom SheafOfModules.ihomSectionsEquivFamily_unit AlgebraicGeometry.Scheme.Modules.restrictHomEquivFamily_apply SheafOfModules.ihomEval_unit_app AlgebraicGeometry.Scheme.Modules.ihomEval_zero_right AlgebraicGeometry.Scheme.Modules.ihomEval_zero_left AlgebraicGeometry.Scheme.Modules.homOfFamily_app_apply SheafOfModules.unit_ihomSectionsEquivFamily AlgebraicGeometry.Scheme.Modules.familyOfHom_app AlgebraicGeometry.Scheme.Modules.restrictUnitIso_hom_app_apply AlgebraicGeometry.Scheme.Modules.restrictUnitIso_inv_app_apply AlgebraicGeometry.Scheme.Modules.restrictHomOfFamily_app_apply AlgebraicGeometry.Scheme.Modules.restrictHomEquivFamily_symm_apply PresheafOfModules.freeεIso_hom_app PresheafOfModules.freeμIso_hom_app

set_option autoImplicit false

open CategoryTheory Opposite TopologicalSpace MonoidalCategory AlgebraicGeometry

universe u

theorem AlgebraicGeometry.Scheme.Modules.exists_pullback_glueOfCocycle_iso
    {X X' : Scheme.{u}} (g : X' ⟶ X) {ι : Type u} {U : ι → X.Opens} (hU : ⨆ i, U i = ⊤)
    (c : Scheme.Modules.UnitCocycle U) :
    ∃ φ : (Scheme.Modules.pullback g).obj (Scheme.Modules.glueOfCocycle c) ≅ Scheme.Modules.glueOfCocycle (c.comap g),
      ∀ i, φ.hom.app (g ⁻¹ᵁ U i) (Scheme.Modules.pullbackLocalSection g (Scheme.Modules.glueFrame c i)) =
        Scheme.Modules.glueFrame (c.comap g) i := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_exists_pullback_glueOfCocycle_iso.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_Modules_isInvertible_of_forall_exists_isFrameOn

universe u

p2m_open "CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry"

set_option autoImplicit false

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules in

theorem solution {X : AlgebraicGeometry.Scheme.{u}} {M : X.Modules}
    (h : ∀ x : X, ∃ (U : X.Opens) (s : Γ(M, U)), x ∈ U ∧ AlgebraicGeometry.Scheme.Modules.IsFrameOn s U) :
    AlgebraicGeometry.Scheme.Modules.IsInvertible M := by
  refine ⟨fun x => ?_⟩
  obtain ⟨U, s, hx, hs⟩ := h x
  exact ⟨U, hx, AlgebraicGeometry.Scheme.Modules.IsFrameOn.nonempty_pullback_iso_unit hs U le_rfl le_rfl⟩
end S_AlgebraicGeometry_Scheme_Modules_isInvertible_of_forall_exists_isFrameOn
end FermatProofs
end
section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry

theorem AlgebraicGeometry.Scheme.Modules.isInvertible_of_forall_exists_isFrameOn
    {X : AlgebraicGeometry.Scheme.{u}} {M : X.Modules}
    (h : ∀ x : X, ∃ (U : X.Opens) (s : Γ(M, U)), x ∈ U ∧ AlgebraicGeometry.Scheme.Modules.IsFrameOn s U) :
    AlgebraicGeometry.Scheme.Modules.IsInvertible M := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_isInvertible_of_forall_exists_isFrameOn.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_Modules_isInvertible_glueOfCocycle

set_option autoImplicit false

p2m_open "CategoryTheory Opposite TopologicalSpace CategoryTheory.MonoidalCategory AlgebraicGeometry"

universe u

theorem solution
    {X : Scheme.{u}} {ι : Type u} {U : ι → X.Opens} (hU : ⨆ i, U i = ⊤) (c : Scheme.Modules.UnitCocycle U) :
    Scheme.Modules.IsInvertible (Scheme.Modules.glueOfCocycle c) := by
  apply AlgebraicGeometry.Scheme.Modules.isInvertible_of_forall_exists_isFrameOn
  intro x
  have hx : x ∈ (⨆ i, U i) := by rw [hU]; trivial
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx
  exact ⟨U i, Scheme.Modules.glueFrame c i, hi, Scheme.Modules.isFrameOn_glueFrame c i⟩
end S_AlgebraicGeometry_Scheme_Modules_isInvertible_glueOfCocycle
end FermatProofs
end
section

set_option autoImplicit false

open CategoryTheory Opposite TopologicalSpace MonoidalCategory AlgebraicGeometry

universe u

theorem AlgebraicGeometry.Scheme.Modules.isInvertible_glueOfCocycle
    {X : Scheme.{u}} {ι : Type u} {U : ι → X.Opens} (hU : ⨆ i, U i = ⊤) (c : Scheme.Modules.UnitCocycle U) :
    Scheme.Modules.IsInvertible (Scheme.Modules.glueOfCocycle c) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_isInvertible_glueOfCocycle.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_Modules_UnitCocycle_exists_comap_eq_of_isDirectLimit
attribute [-instance] TwoChartCech.Sections.M0_moduleA TwoChartCech.Sections.M1_module TwoChartCech.Cover.A01_algebra TwoChartCech.Cover.A0_algebra TwoChartCech.Cover.A1_commRing TwoChartCech.Cover.A1_algebra TwoChartCech.Sections.M01_module TwoChartCech.Sections.M0_addCommGroup TwoChartCech.Sections.M0_tower TwoChartCech.Sections.M01_addCommGroup TwoChartCech.Cover.A0_commRing TwoChartCech.Sections.M1_tower TwoChartCech.Sections.M01_moduleA TwoChartCech.Sections.M0_module TwoChartCech.Sections.M1_moduleA TwoChartCech.Sections.M1_addCommGroup TwoChartCech.Cover.A01_commRing TwoChartCech.Sections.M01_tower CoherentBaseChange.TwoTermComplex.C0_module CoherentBaseChange.TwoTermComplex.C0_addCommGroup CoherentBaseChange.TwoTermComplex.C1_module CoherentBaseChange.TwoTermComplex.C1_addCommGroup CoherentBaseChange.TwoTermComplex.C0_free CoherentBaseChange.TwoTermComplex.C1_finite CoherentBaseChange.TwoTermComplex.C0_finite CoherentBaseChange.TwoTermComplex.C1_free
attribute [-simp] AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.sizeOf_spec AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U1 AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U0 TwoChartCech.Sections.mk.injEq TwoChartCech.Cover.mk.injEq TwoChartCech.GrothendieckComplex.mk.injEq TwoChartCech.Sections.mk.sizeOf_spec TwoChartCech.Cover.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r0_apply TwoChartCech.GrothendieckComplex.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r1_apply CoherentBaseChange.TwoTermComplex.mk.sizeOf_spec CoherentBaseChange.TwoTermComplex.mk.injEq

set_option autoImplicit false

p2m_open "CategoryTheory CategoryTheory.Limits AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_Scheme_Modules_UnitCocycle_exists_comap_eq_of_isDirectLimit.AlgebraicGeometry TopologicalSpace Opposite"

universe u

noncomputable section

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "Spec.map_comp Scheme.Hom.congr_app quasiSeparatedSpace_of_quasiSeparated Scheme.Hom QuasiCompact Spec Spec.map Scheme Scheme.Hom.preimage_mono Scheme.Hom.comp_app Scheme.Modules QuasiSeparated Scheme.Hom.comp_preimage Scheme.Modules.UnitCocycle Scheme.exists_app_eq_of_isCompact_of_isDirectLimit Scheme.exists_app_eq_app_of_isCompact_of_isDirectLimit Scheme.exists_iSup_preimage_eq_top_of_isDirectLimit"
namespace CocycleFil
p2m_open "AlgebraicGeometry"

p2m_open "AlgebraicGeometry.Scheme.Modules"

section Setup

variable {ι : Type u} [Preorder ι] [Nonempty ι] [IsDirected ι (· ≤ ·)]
  {G : ι → Type u} [∀ i, CommRing (G i)] (φ : ∀ i j : ι, i ≤ j → G i →+* G j)
  [DirectedSystem G fun i j h => ⇑(φ i j h)]
  {R : Type u} [CommRing R] (g : ∀ i, G i →+* R)
  (hR : IsDirectLimit (fun i j h => ⇑(φ i j h)) fun i => ⇑(g i))
  (i : ι) {X : Scheme.{u}} (fX : X ⟶ Spec (CommRingCat.of (G i)))

include hR

theorem comp_eq (a b : ι) (h : a ≤ b) : (g b).comp (φ a b h) = g a :=
  RingHom.ext fun x => hR.compatibility a b h x

omit hR in
theorem comp_eq' (a b c : ι) (hab : a ≤ b) (hbc : b ≤ c) : (φ b c hbc).comp (φ a b hab) = φ a c (hab.trans hbc) :=
  RingHom.ext fun x => DirectedSystem.map_map' (f := φ) hab hbc x

theorem spec_comp (a b : ι) (h : a ≤ b) :
    Spec.map (CommRingCat.ofHom (g b)) ≫ Spec.map (CommRingCat.ofHom (φ a b h)) = Spec.map (CommRingCat.ofHom (g a)) := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, comp_eq φ g hR]

omit hR in
theorem spec_comp' (a b c : ι) (hab : a ≤ b) (hbc : b ≤ c) :
    Spec.map (CommRingCat.ofHom (φ b c hbc)) ≫ Spec.map (CommRingCat.ofHom (φ a b hab)) =
      Spec.map (CommRingCat.ofHom (φ a c (hab.trans hbc))) := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, comp_eq' φ]

abbrev XR : Scheme.{u} := Limits.pullback fX (Spec.map (CommRingCat.ofHom (g i)))

abbrev XS (j : ι) (h : i ≤ j) : Scheme.{u} := Limits.pullback fX (Spec.map (CommRingCat.ofHom (φ i j h)))
abbrev prR : XR g i fX ⟶ X := Limits.pullback.fst _ _
abbrev prS (j : ι) (h : i ≤ j) : XS φ i fX j h ⟶ X := Limits.pullback.fst _ _

def cc (j : ι) (h : i ≤ j) : XR g i fX ⟶ XS φ i fX j h :=
  Limits.pullback.lift (Limits.pullback.fst _ _) (Limits.pullback.snd _ _ ≫ Spec.map (CommRingCat.ofHom (g j)))
    (by rw [Category.assoc, spec_comp φ g hR, Limits.pullback.condition])

theorem cc_fst (j : ι) (h : i ≤ j) : cc φ g hR i fX j h ≫ Limits.pullback.fst _ _ = Limits.pullback.fst _ _ :=
  Limits.pullback.lift_fst _ _ _
theorem cc_snd (j : ι) (h : i ≤ j) :
    cc φ g hR i fX j h ≫ Limits.pullback.snd _ _ = Limits.pullback.snd _ _ ≫ Spec.map (CommRingCat.ofHom (g j)) :=
  Limits.pullback.lift_snd _ _ _

theorem cc_unique (j : ι) (h : i ≤ j) (c : XR g i fX ⟶ XS φ i fX j h)
    (h1 : c ≫ Limits.pullback.fst _ _ = Limits.pullback.fst _ _)
    (h2 : c ≫ Limits.pullback.snd _ _ = Limits.pullback.snd _ _ ≫ Spec.map (CommRingCat.ofHom (g j))) :
    c = cc φ g hR i fX j h := by
  apply Limits.pullback.hom_ext
  · rw [h1, cc_fst]
  · rw [h2, cc_snd]

omit hR in

def dd (k l : ι) (hk : i ≤ k) (hkl : k ≤ l) : XS φ i fX l (hk.trans hkl) ⟶ XS φ i fX k hk :=
  Limits.pullback.lift (Limits.pullback.fst _ _) (Limits.pullback.snd _ _ ≫ Spec.map (CommRingCat.ofHom (φ k l hkl)))
    (by rw [Category.assoc, spec_comp' φ, Limits.pullback.condition])

omit hR in
theorem auxiliaryMap_fst (k l : ι) (hk : i ≤ k) (hkl : k ≤ l) : dd φ i fX k l hk hkl ≫ Limits.pullback.fst _ _ = Limits.pullback.fst _ _ :=
  Limits.pullback.lift_fst _ _ _
omit hR in
theorem pullbackTransition_comp_snd (k l : ι) (hk : i ≤ k) (hkl : k ≤ l) :
    dd φ i fX k l hk hkl ≫ Limits.pullback.snd _ _ = Limits.pullback.snd _ _ ≫ Spec.map (CommRingCat.ofHom (φ k l hkl)) :=
  Limits.pullback.lift_snd _ _ _

theorem limitProj_comp_transition (k l : ι) (hk : i ≤ k) (hkl : k ≤ l) :
    cc φ g hR i fX l (hk.trans hkl) ≫ dd φ i fX k l hk hkl = cc φ g hR i fX k hk := by
  apply Limits.pullback.hom_ext
  · rw [Category.assoc, auxiliaryMap_fst, cc_fst, cc_fst]
  · rw [Category.assoc, pullbackTransition_comp_snd, ← Category.assoc, cc_snd, Category.assoc, spec_comp φ g hR, cc_snd]

omit hR in
theorem dd_dd (k l m : ι) (hk : i ≤ k) (hkl : k ≤ l) (hlm : l ≤ m) :
    dd φ i fX l m (hk.trans hkl) hlm ≫ dd φ i fX k l hk hkl = dd φ i fX k m hk (hkl.trans hlm) := by
  apply Limits.pullback.hom_ext
  · rw [Category.assoc, auxiliaryMap_fst, auxiliaryMap_fst, auxiliaryMap_fst]
  · rw [Category.assoc, pullbackTransition_comp_snd, ← Category.assoc, pullbackTransition_comp_snd, Category.assoc, spec_comp' φ, pullbackTransition_comp_snd]

abbrev castSections {Y : Scheme.{u}} {U V : Y.Opens} (e : U = V) : Γ(Y, V) →+* Γ(Y, U) :=
  (Y.presheaf.map (eqToHom e).op).hom

omit hR in
theorem castSections_castSections {Y : Scheme.{u}} {U V W : Y.Opens} (e : U = V) (e' : V = W) (x : Γ(Y, W)) :
    castSections e (castSections e' x) = castSections (e.trans e') x := by
  change (Y.presheaf.map (eqToHom e').op ≫ Y.presheaf.map (eqToHom e).op) x = _
  rw [← Functor.map_comp, ← op_comp, eqToHom_trans]

omit hR in
theorem castSections_rfl {Y : Scheme.{u}} {U : Y.Opens} (x : Γ(Y, U)) : castSections (rfl : U = U) x = x := by
  change (Y.presheaf.map (eqToHom rfl).op) x = x
  rw [eqToHom_refl, op_id, Y.presheaf.map_id]; rfl

theorem pre_cc (j : ι) (h : i ≤ j) (V : X.Opens) :
    prR g i fX ⁻¹ᵁ V = cc φ g hR i fX j h ⁻¹ᵁ (prS φ i fX j h ⁻¹ᵁ V) := by
  rw [← Scheme.Hom.comp_preimage]; exact congrArg (· ⁻¹ᵁ V) (cc_fst φ g hR i fX j h).symm

omit hR in
theorem preimage_transition_preimage_proj (k l : ι) (hk : i ≤ k) (hkl : k ≤ l) (V : X.Opens) :
    prS φ i fX l (hk.trans hkl) ⁻¹ᵁ V = dd φ i fX k l hk hkl ⁻¹ᵁ (prS φ i fX k hk ⁻¹ᵁ V) := by
  rw [← Scheme.Hom.comp_preimage]; exact congrArg (· ⁻¹ᵁ V) (auxiliaryMap_fst φ i fX k l hk hkl).symm

omit hR in
theorem app_castSections {Y Z : Scheme.{u}} (f : Y ⟶ Z) {U V : Z.Opens} (e : U = V) (y : Γ(Z, V)) :
    f.app U (castSections e y) = castSections (show f ⁻¹ᵁ U = f ⁻¹ᵁ V by rw [e]) (f.app V y) := by
  subst e
  rw [castSections_rfl, castSections_rfl]

omit hR in
theorem comp_app_apply {Y Z T : Scheme.{u}} (f : Y ⟶ Z) (h : Z ⟶ T) (U : T.Opens) (y : Γ(T, U)) :
    (f ≫ h).app U y = f.app (h ⁻¹ᵁ U) (h.app U y) := by
  rw [Scheme.Hom.comp_app]; rfl

def val (k : ι) (hk : i ≤ k) (V : X.Opens) : Γ(XS φ i fX k hk, prS φ i fX k hk ⁻¹ᵁ V) →+* Γ(XR g i fX, prR g i fX ⁻¹ᵁ V) :=
  (castSections (pre_cc φ g hR i fX k hk V)).comp ((cc φ g hR i fX k hk).app (prS φ i fX k hk ⁻¹ᵁ V)).hom

omit hR in

def push (k l : ι) (hk : i ≤ k) (hkl : k ≤ l) (V : X.Opens) :
    Γ(XS φ i fX k hk, prS φ i fX k hk ⁻¹ᵁ V) →+* Γ(XS φ i fX l (hk.trans hkl), prS φ i fX l (hk.trans hkl) ⁻¹ᵁ V) :=
  (castSections (preimage_transition_preimage_proj φ i fX k l hk hkl V)).comp ((dd φ i fX k l hk hkl).app (prS φ i fX k hk ⁻¹ᵁ V)).hom

theorem val_push (k l : ι) (hk : i ≤ k) (hkl : k ≤ l) (V : X.Opens) (t : Γ(XS φ i fX k hk, prS φ i fX k hk ⁻¹ᵁ V)) :
    val φ g hR i fX l (hk.trans hkl) V (push φ i fX k l hk hkl V t) = val φ g hR i fX k hk V t := by

  have h := congrArg (fun φ' => (ConcreteCategory.hom φ') t)
    (Scheme.Hom.congr_app (limitProj_comp_transition φ g hR i fX k l hk hkl) (prS φ i fX k hk ⁻¹ᵁ V))
  simp only [CategoryTheory.comp_apply] at h
  rw [comp_app_apply] at h
  change castSections _ ((cc φ g hR i fX l (hk.trans hkl)).app _ (castSections _ ((dd φ i fX k l hk hkl).app _ t))) =
    castSections _ ((cc φ g hR i fX k hk).app _ t)
  rw [app_castSections, h]
  change castSections _ (castSections _ (castSections _ _)) = _
  rw [castSections_castSections, castSections_castSections]

omit hR in
theorem app_rO {Y Z : Scheme.{u}} (f : Y ⟶ Z) {U U' : Z.Opens} (hU : U' ≤ U) (y : Γ(Z, U)) :
    GlueOfCocycle.rO (Scheme.Hom.preimage_mono f hU) (f.app U y) = f.app U' (GlueOfCocycle.rO hU y) := by
  have := congrArg (fun k => (ConcreteCategory.hom k) y) (f.naturality (homOfLE hU).op)
  simp only [CategoryTheory.comp_apply] at this
  exact this.symm

omit hR in
theorem restrictSection_castSection {Y : Scheme.{u}} {U V U' V' : Y.Opens} (e : U = V) (e' : U' = V') (hU : U' ≤ U) (hV : V' ≤ V)
    (y : Γ(Y, V)) : GlueOfCocycle.rO hU (castSections e y) = castSections e' (GlueOfCocycle.rO hV y) := by
  subst e e'
  rw [castSections_rfl, castSections_rfl]

theorem val_restrictOpen (k : ι) (hk : i ≤ k) {V V' : X.Opens} (hV : V' ≤ V) (t : Γ(XS φ i fX k hk, prS φ i fX k hk ⁻¹ᵁ V)) :
    val φ g hR i fX k hk V' (GlueOfCocycle.rO (Scheme.Hom.preimage_mono _ hV) t) =
      GlueOfCocycle.rO (Scheme.Hom.preimage_mono _ hV) (val φ g hR i fX k hk V t) := by
  change castSections _ ((cc φ g hR i fX k hk).app _ (GlueOfCocycle.rO _ t)) = GlueOfCocycle.rO _ (castSections _ ((cc φ g hR i fX k hk).app _ t))
  rw [← app_rO, restrictSection_castSection]

omit hR in
theorem push_restrictOpen (k l : ι) (hk : i ≤ k) (hkl : k ≤ l) {V V' : X.Opens} (hV : V' ≤ V)
    (t : Γ(XS φ i fX k hk, prS φ i fX k hk ⁻¹ᵁ V)) :
    push φ i fX k l hk hkl V' (GlueOfCocycle.rO (Scheme.Hom.preimage_mono _ hV) t) =
      GlueOfCocycle.rO (Scheme.Hom.preimage_mono _ hV) (push φ i fX k l hk hkl V t) := by
  change castSections _ ((dd φ i fX k l hk hkl).app _ (GlueOfCocycle.rO _ t)) = GlueOfCocycle.rO _ (castSections _ ((dd φ i fX k l hk hkl).app _ t))
  rw [← app_rO, restrictSection_castSection]

omit hR in
theorem push_push (k l m : ι) (hk : i ≤ k) (hkl : k ≤ l) (hlm : l ≤ m) (V : X.Opens)
    (t : Γ(XS φ i fX k hk, prS φ i fX k hk ⁻¹ᵁ V)) :
    push φ i fX l m (hk.trans hkl) hlm V (push φ i fX k l hk hkl V t) = push φ i fX k m hk (hkl.trans hlm) V t := by
  have h := congrArg (fun φ' => (ConcreteCategory.hom φ') t)
    (Scheme.Hom.congr_app (dd_dd φ i fX k l m hk hkl hlm) (prS φ i fX k hk ⁻¹ᵁ V))
  simp only [CategoryTheory.comp_apply] at h
  rw [comp_app_apply] at h
  change castSections _ ((dd φ i fX l m (hk.trans hkl) hlm).app _ (castSections _ ((dd φ i fX k l hk hkl).app _ t))) =
    castSections _ ((dd φ i fX k m hk (hkl.trans hlm)).app _ t)
  rw [app_castSections, h]
  change castSections _ (castSections _ (castSections _ _)) = _
  rw [castSections_castSections, castSections_castSections]

omit hR in
theorem castSections_injective {Y : Scheme.{u}} {U V : Y.Opens} (e : U = V) : Function.Injective (castSections e) := by
  subst e; intro a b h; rwa [castSections_rfl, castSections_rfl] at h

theorem exists_val_eq [QuasiCompact fX] [QuasiSeparated fX] (V : X.Opens) (hV : IsCompact (V : Set X))
    (s : Γ(XR g i fX, prR g i fX ⁻¹ᵁ V)) :
    ∃ (k : ι) (hk : i ≤ k) (t : Γ(XS φ i fX k hk, prS φ i fX k hk ⁻¹ᵁ V)), val φ g hR i fX k hk V t = s := by
  obtain ⟨k, hk, t, H⟩ := AlgebraicGeometry.Scheme.exists_app_eq_of_isCompact_of_isDirectLimit φ g hR i fX V hV s
  exact ⟨k, hk, t, H (cc φ g hR i fX k hk) (cc_fst φ g hR i fX k hk) (cc_snd φ g hR i fX k hk) _⟩

theorem exists_push_eq [QuasiCompact fX] [QuasiSeparated fX] (V : X.Opens) (hV : IsCompact (V : Set X))
    (k : ι) (hk : i ≤ k) (t t' : Γ(XS φ i fX k hk, prS φ i fX k hk ⁻¹ᵁ V))
    (h : val φ g hR i fX k hk V t = val φ g hR i fX k hk V t') :
    ∃ (l : ι) (hkl : k ≤ l), push φ i fX k l hk hkl V t = push φ i fX k l hk hkl V t' := by
  obtain ⟨l, hkl, H⟩ := AlgebraicGeometry.Scheme.exists_app_eq_app_of_isCompact_of_isDirectLimit φ g hR i fX V hV k hk t t'
    (by
      intro c h1 h2
      obtain rfl := cc_unique φ g hR i fX k hk c h1 h2
      exact castSections_injective (pre_cc φ g hR i fX k hk V) h)
  exact ⟨l, hkl, congrArg (castSections (preimage_transition_preimage_proj φ i fX k l hk hkl V))
    (H (dd φ i fX k l hk hkl) (auxiliaryMap_fst φ i fX k l hk hkl) (pullbackTransition_comp_snd φ i fX k l hk hkl))⟩

theorem exists_cover [QuasiCompact fX] [QuasiSeparated fX] {κ : Type u} (W : κ → X.Opens)
    (hcov : (⨆ k, prR g i fX ⁻¹ᵁ W k) = ⊤) :
    ∃ (k : ι) (hk : i ≤ k), ∀ (l : ι) (hkl : k ≤ l), (⨆ q, prS φ i fX l (hk.trans hkl) ⁻¹ᵁ W q) = ⊤ := by
  obtain ⟨k, hk, H⟩ := AlgebraicGeometry.Scheme.exists_iSup_preimage_eq_top_of_isDirectLimit φ g hR i fX W hcov
  refine ⟨k, hk, fun l hkl => ?_⟩
  rw [show (fun q => prS φ i fX l (hk.trans hkl) ⁻¹ᵁ W q) = fun q => dd φ i fX k l hk hkl ⁻¹ᵁ (prS φ i fX k hk ⁻¹ᵁ W q) from
    funext fun q => preimage_transition_preimage_proj φ i fX k l hk hkl (W q)]
  exact (dd φ i fX k l hk hkl).iSup_preimage_eq_top H

end Setup

section Main

variable {ι : Type u} [Preorder ι] [Nonempty ι] [IsDirected ι (· ≤ ·)]
  {G : ι → Type u} [∀ i, CommRing (G i)] (φ : ∀ i j : ι, i ≤ j → G i →+* G j)
  [DirectedSystem G fun i j h => ⇑(φ i j h)]
  {R : Type u} [CommRing R] (g : ∀ i, G i →+* R)
  (hR : IsDirectLimit (fun i j h => ⇑(φ i j h)) fun i => ⇑(g i))
  (i : ι) {X : Scheme.{u}} (fX : X ⟶ Spec (CommRingCat.of (G i))) [QuasiCompact fX] [QuasiSeparated fX]

abbrev l12 {κ : Type u} (W : κ → X.Opens) (a b c : κ) : W a ⊓ W b ⊓ W c ≤ W a ⊓ W b :=
  le_inf (inf_le_left.trans inf_le_left) (inf_le_left.trans inf_le_right)
abbrev l23 {κ : Type u} (W : κ → X.Opens) (a b c : κ) : W a ⊓ W b ⊓ W c ≤ W b ⊓ W c :=
  le_inf (inf_le_left.trans inf_le_right) inf_le_right
abbrev l13 {κ : Type u} (W : κ → X.Opens) (a b c : κ) : W a ⊓ W b ⊓ W c ≤ W a ⊓ W c :=
  le_inf (inf_le_left.trans inf_le_left) inf_le_right

include hR in
theorem main {κ : Type u} [Finite κ] (W : κ → X.Opens) (hW : ∀ k, IsCompact (W k : Set X))
    (hcov : (⨆ k, prR g i fX ⁻¹ᵁ W k) = ⊤)
    (gc : UnitCocycle fun k => prR g i fX ⁻¹ᵁ W k) :
    ∃ (j : ι) (hij : i ≤ j) (cu : ∀ a b, Γ(XS φ i fX j hij, prS φ i fX j hij ⁻¹ᵁ (W a ⊓ W b))),
      (∀ a, cu a a = 1) ∧
      (∀ a b c, GlueOfCocycle.rO (Scheme.Hom.preimage_mono _ (l12 W a b c)) (cu a b) *
          GlueOfCocycle.rO (Scheme.Hom.preimage_mono _ (l23 W a b c)) (cu b c) =
        GlueOfCocycle.rO (Scheme.Hom.preimage_mono _ (l13 W a b c)) (cu a c)) ∧
      (⨆ k, prS φ i fX j hij ⁻¹ᵁ W k) = ⊤ ∧
      ∀ a b, val φ g hR i fX j hij (W a ⊓ W b) (cu a b) =
        (show Γ(XR g i fX, prR g i fX ⁻¹ᵁ (W a ⊓ W b)) from gc.u a b) := by
  classical
  haveI : Fintype κ := Fintype.ofFinite κ
  haveI : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated fX
  have hW2 : ∀ a b, IsCompact ((W a ⊓ W b : X.Opens) : Set X) := fun a b =>
    (hW a).inter_of_isOpen (hW b) (W a).isOpen (W b).isOpen
  have hW3 : ∀ a b c, IsCompact ((W a ⊓ W b ⊓ W c : X.Opens) : Set X) := fun a b c =>
    (hW2 a b).inter_of_isOpen (hW c) (W a ⊓ W b).isOpen (W c).isOpen

  have A : ∀ a b, ∃ (k : ι) (hk : i ≤ k) (t : Γ(XS φ i fX k hk, prS φ i fX k hk ⁻¹ᵁ (W a ⊓ W b))),
      val φ g hR i fX k hk (W a ⊓ W b) t = (show Γ(XR g i fX, prR g i fX ⁻¹ᵁ (W a ⊓ W b)) from gc.u a b) :=
    fun a b => exists_val_eq φ g hR i fX (W a ⊓ W b) (hW2 a b) _
  choose jab hjab t ht using A

  obtain ⟨j₁, hj₁⟩ := Finset.exists_le (insert i (Finset.univ.image fun p : κ × κ => jab p.1 p.2))
  have hij₁ : i ≤ j₁ := hj₁ i (Finset.mem_insert_self _ _)
  have hjab₁ : ∀ a b, jab a b ≤ j₁ := fun a b =>
    hj₁ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem (fun p : κ × κ => jab p.1 p.2) (Finset.mem_univ (a, b))))
  let u : ∀ a b, Γ(XS φ i fX j₁ hij₁, prS φ i fX j₁ hij₁ ⁻¹ᵁ (W a ⊓ W b)) := fun a b =>
    push φ i fX (jab a b) j₁ (hjab a b) (hjab₁ a b) (W a ⊓ W b) (t a b)
  have hu : ∀ a b, val φ g hR i fX j₁ hij₁ (W a ⊓ W b) (u a b) =
      (show Γ(XR g i fX, prR g i fX ⁻¹ᵁ (W a ⊓ W b)) from gc.u a b) := fun a b =>
    (val_push φ g hR i fX (jab a b) j₁ (hjab a b) (hjab₁ a b) (W a ⊓ W b) (t a b)).trans (ht a b)

  have B : ∀ a, ∃ (l : ι) (hl : j₁ ≤ l), push φ i fX j₁ l hij₁ hl (W a ⊓ W a) (u a a) = 1 := by
    intro a
    obtain ⟨l, hl, h⟩ := exists_push_eq φ g hR i fX (W a ⊓ W a) (hW2 a a) j₁ hij₁ (u a a) 1 (by
      rw [hu, map_one]; exact gc.refl a)
    exact ⟨l, hl, by rw [h, map_one]⟩
  choose la hla hB using B

  have C : ∀ a b c, ∃ (l : ι) (hl : j₁ ≤ l),
      push φ i fX j₁ l hij₁ hl (W a ⊓ W b ⊓ W c)
        (GlueOfCocycle.rO (Scheme.Hom.preimage_mono _ (l12 W a b c)) (u a b) *
          GlueOfCocycle.rO (Scheme.Hom.preimage_mono _ (l23 W a b c)) (u b c)) =
      push φ i fX j₁ l hij₁ hl (W a ⊓ W b ⊓ W c)
        (GlueOfCocycle.rO (Scheme.Hom.preimage_mono _ (l13 W a b c)) (u a c)) := by
    intro a b c
    apply exists_push_eq φ g hR i fX (W a ⊓ W b ⊓ W c) (hW3 a b c)
    rw [map_mul, val_restrictOpen, val_restrictOpen, val_restrictOpen, hu, hu, hu]
    · exact gc.cocycle a b c
    all_goals first
      | exact l12 W a b c
      | exact l23 W a b c
      | exact l13 W a b c
  choose labc hlabc hC using C

  obtain ⟨jc, hijc, hcovS⟩ := exists_cover φ g hR i fX W hcov
  obtain ⟨j₂, hj₂⟩ := Finset.exists_le ({j₁, jc} : Finset ι)
  have hj₁₂ : j₁ ≤ j₂ := hj₂ _ (by simp)
  have hjc₂ : jc ≤ j₂ := hj₂ _ (by simp)

  obtain ⟨js, hjs⟩ := Finset.exists_le (insert j₂ ((Finset.univ.image la) ∪ (Finset.univ.image fun p : κ × κ × κ => labc p.1 p.2.1 p.2.2)))
  have hj₂s : j₂ ≤ js := hjs _ (Finset.mem_insert_self _ _)
  have hj₁s : j₁ ≤ js := hj₁₂.trans hj₂s
  have hlas : ∀ a, la a ≤ js := fun a =>
    hjs _ (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem la (Finset.mem_univ a))))
  have hlabcs : ∀ a b c, labc a b c ≤ js := fun a b c =>
    hjs _ (Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_image_of_mem (fun p : κ × κ × κ => labc p.1 p.2.1 p.2.2) (Finset.mem_univ (a, b, c)))))
  let cu : ∀ a b, Γ(XS φ i fX js (hij₁.trans hj₁s), prS φ i fX js (hij₁.trans hj₁s) ⁻¹ᵁ (W a ⊓ W b)) := fun a b =>
    push φ i fX j₁ js hij₁ hj₁s (W a ⊓ W b) (u a b)
  refine ⟨js, hij₁.trans hj₁s, cu, fun a => ?_, fun a b c => ?_, hcovS js (hjc₂.trans hj₂s), fun a b => ?_⟩
  · change push φ i fX j₁ js hij₁ hj₁s (W a ⊓ W a) (u a a) = 1
    rw [← push_push φ i fX j₁ (la a) js hij₁ (hla a) (hlas a), hB a, map_one]
  · change GlueOfCocycle.rO _ (push φ i fX j₁ js hij₁ hj₁s _ (u a b)) * GlueOfCocycle.rO _ (push φ i fX j₁ js hij₁ hj₁s _ (u b c)) =
      GlueOfCocycle.rO _ (push φ i fX j₁ js hij₁ hj₁s _ (u a c))
    rw [← push_restrictOpen φ i fX j₁ js hij₁ hj₁s (l12 W a b c), ← push_restrictOpen φ i fX j₁ js hij₁ hj₁s (l23 W a b c),
      ← push_restrictOpen φ i fX j₁ js hij₁ hj₁s (l13 W a b c), ← map_mul,
      ← push_push φ i fX j₁ (labc a b c) js hij₁ (hlabc a b c) (hlabcs a b c), hC a b c, push_push]
  · exact (val_push φ g hR i fX j₁ js hij₁ hj₁s (W a ⊓ W b) (u a b)).trans (hu a b)

end Main

end AlgebraicGeometry.CocycleFil

end

open AlgebraicGeometry.CocycleFil _root_.AlgebraicGeometry.Scheme.Modules in
theorem solution
    {ι : Type u} [Preorder ι] [Nonempty ι] [IsDirected ι (· ≤ ·)]
    {G : ι → Type u} [∀ i, CommRing (G i)] (φ : ∀ i j : ι, i ≤ j → G i →+* G j)
    [DirectedSystem G fun i j h => ⇑(φ i j h)]
    {R : Type u} [CommRing R] (g : ∀ i, G i →+* R)
    (hR : IsDirectLimit (fun i j h => ⇑(φ i j h)) fun i => ⇑(g i))
    (i : ι) {X : Scheme.{u}} (fX : X ⟶ Spec (CommRingCat.of (G i))) [QuasiCompact fX] [QuasiSeparated fX]
    {κ : Type u} [Finite κ] (W : κ → X.Opens) (hW : ∀ k, IsCompact (W k : Set X))
    (hcov : (⨆ k, (Limits.pullback.fst fX (Spec.map (CommRingCat.ofHom (g i)))) ⁻¹ᵁ W k) = ⊤)
    (gc : Scheme.Modules.UnitCocycle fun k => (Limits.pullback.fst fX (Spec.map (CommRingCat.ofHom (g i)))) ⁻¹ᵁ W k) :
    ∃ (j : ι) (hij : i ≤ j) (c : Scheme.Modules.UnitCocycle fun k => (Limits.pullback.fst fX (Spec.map (CommRingCat.ofHom (φ i j hij)))) ⁻¹ᵁ W k),
      (⨆ k, (Limits.pullback.fst fX (Spec.map (CommRingCat.ofHom (φ i j hij)))) ⁻¹ᵁ W k) = ⊤ ∧
      ∀ (cX : Limits.pullback fX (Spec.map (CommRingCat.ofHom (g i))) ⟶ Limits.pullback fX (Spec.map (CommRingCat.ofHom (φ i j hij)))),
        cX ≫ Limits.pullback.fst fX (Spec.map (CommRingCat.ofHom (φ i j hij))) = Limits.pullback.fst fX (Spec.map (CommRingCat.ofHom (g i))) →
        cX ≫ Limits.pullback.snd fX (Spec.map (CommRingCat.ofHom (φ i j hij))) = Limits.pullback.snd fX (Spec.map (CommRingCat.ofHom (g i))) ≫ Spec.map (CommRingCat.ofHom (g j)) →
        ∀ (a b : κ)
          (e : (Limits.pullback.fst fX (Spec.map (CommRingCat.ofHom (g i)))) ⁻¹ᵁ W a ⊓ (Limits.pullback.fst fX (Spec.map (CommRingCat.ofHom (g i)))) ⁻¹ᵁ W b =
            cX ⁻¹ᵁ ((Limits.pullback.fst fX (Spec.map (CommRingCat.ofHom (φ i j hij)))) ⁻¹ᵁ W a) ⊓ cX ⁻¹ᵁ ((Limits.pullback.fst fX (Spec.map (CommRingCat.ofHom (φ i j hij)))) ⁻¹ᵁ W b)),
          (Limits.pullback fX (Spec.map (CommRingCat.ofHom (g i)))).presheaf.map (eqToHom e).op ((c.comap cX).u a b) = gc.u a b := by
  obtain ⟨j, hij, cu, hrefl, hcoc, hcovj, hval⟩ := AlgebraicGeometry.CocycleFil.main φ g hR i fX W hW hcov gc
  refine ⟨j, hij, { u := fun a b => cu a b, refl := hrefl, cocycle := hcoc }, hcovj, fun cX h1 h2 a b e => ?_⟩
  obtain rfl := AlgebraicGeometry.CocycleFil.cc_unique φ g hR i fX j hij cX h1 h2
  exact hval a b
end S_AlgebraicGeometry_Scheme_Modules_UnitCocycle_exists_comap_eq_of_isDirectLimit
end FermatProofs
end
section
attribute [-instance] TwoChartCech.Sections.M0_moduleA TwoChartCech.Sections.M1_module TwoChartCech.Cover.A01_algebra TwoChartCech.Cover.A0_algebra TwoChartCech.Cover.A1_commRing TwoChartCech.Cover.A1_algebra TwoChartCech.Sections.M01_module TwoChartCech.Sections.M0_addCommGroup TwoChartCech.Sections.M0_tower TwoChartCech.Sections.M01_addCommGroup TwoChartCech.Cover.A0_commRing TwoChartCech.Sections.M1_tower TwoChartCech.Sections.M01_moduleA TwoChartCech.Sections.M0_module TwoChartCech.Sections.M1_moduleA TwoChartCech.Sections.M1_addCommGroup TwoChartCech.Cover.A01_commRing TwoChartCech.Sections.M01_tower CoherentBaseChange.TwoTermComplex.C0_module CoherentBaseChange.TwoTermComplex.C0_addCommGroup CoherentBaseChange.TwoTermComplex.C1_module CoherentBaseChange.TwoTermComplex.C1_addCommGroup CoherentBaseChange.TwoTermComplex.C0_free CoherentBaseChange.TwoTermComplex.C1_finite CoherentBaseChange.TwoTermComplex.C0_finite CoherentBaseChange.TwoTermComplex.C1_free
attribute [-simp] AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.sizeOf_spec AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U1 AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U0 TwoChartCech.Sections.mk.injEq TwoChartCech.Cover.mk.injEq TwoChartCech.GrothendieckComplex.mk.injEq TwoChartCech.Sections.mk.sizeOf_spec TwoChartCech.Cover.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r0_apply TwoChartCech.GrothendieckComplex.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r1_apply CoherentBaseChange.TwoTermComplex.mk.sizeOf_spec CoherentBaseChange.TwoTermComplex.mk.injEq

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite

universe u

theorem AlgebraicGeometry.Scheme.Modules.UnitCocycle.exists_comap_eq_of_isDirectLimit
    {ι : Type u} [Preorder ι] [Nonempty ι] [IsDirected ι (· ≤ ·)]
    {G : ι → Type u} [∀ i, CommRing (G i)] (φ : ∀ i j : ι, i ≤ j → G i →+* G j)
    [DirectedSystem G fun i j h => ⇑(φ i j h)]
    {R : Type u} [CommRing R] (g : ∀ i, G i →+* R)
    (hR : IsDirectLimit (fun i j h => ⇑(φ i j h)) fun i => ⇑(g i))
    (i : ι) {X : Scheme.{u}} (fX : X ⟶ Spec (CommRingCat.of (G i))) [QuasiCompact fX] [QuasiSeparated fX]
    {κ : Type u} [Finite κ] (W : κ → X.Opens) (hW : ∀ k, IsCompact (W k : Set X))
    (hcov : (⨆ k, (Limits.pullback.fst fX (Spec.map (CommRingCat.ofHom (g i)))) ⁻¹ᵁ W k) = ⊤)
    (gc : Scheme.Modules.UnitCocycle fun k => (Limits.pullback.fst fX (Spec.map (CommRingCat.ofHom (g i)))) ⁻¹ᵁ W k) :
    ∃ (j : ι) (hij : i ≤ j) (c : Scheme.Modules.UnitCocycle fun k => (Limits.pullback.fst fX (Spec.map (CommRingCat.ofHom (φ i j hij)))) ⁻¹ᵁ W k),
      (⨆ k, (Limits.pullback.fst fX (Spec.map (CommRingCat.ofHom (φ i j hij)))) ⁻¹ᵁ W k) = ⊤ ∧
      ∀ (cX : Limits.pullback fX (Spec.map (CommRingCat.ofHom (g i))) ⟶ Limits.pullback fX (Spec.map (CommRingCat.ofHom (φ i j hij)))),
        cX ≫ Limits.pullback.fst fX (Spec.map (CommRingCat.ofHom (φ i j hij))) = Limits.pullback.fst fX (Spec.map (CommRingCat.ofHom (g i))) →
        cX ≫ Limits.pullback.snd fX (Spec.map (CommRingCat.ofHom (φ i j hij))) = Limits.pullback.snd fX (Spec.map (CommRingCat.ofHom (g i))) ≫ Spec.map (CommRingCat.ofHom (g j)) →
        ∀ (a b : κ)
          (e : (Limits.pullback.fst fX (Spec.map (CommRingCat.ofHom (g i)))) ⁻¹ᵁ W a ⊓ (Limits.pullback.fst fX (Spec.map (CommRingCat.ofHom (g i)))) ⁻¹ᵁ W b =
            cX ⁻¹ᵁ ((Limits.pullback.fst fX (Spec.map (CommRingCat.ofHom (φ i j hij)))) ⁻¹ᵁ W a) ⊓ cX ⁻¹ᵁ ((Limits.pullback.fst fX (Spec.map (CommRingCat.ofHom (φ i j hij)))) ⁻¹ᵁ W b)),
          (Limits.pullback fX (Spec.map (CommRingCat.ofHom (g i)))).presheaf.map (eqToHom e).op ((c.comap cX).u a b) = gc.u a b := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_UnitCocycle_exists_comap_eq_of_isDirectLimit.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_exists_isAffineOpen_isFrameOn_preimage_of_isDirectLimit

set_option autoImplicit false

p2m_open "CategoryTheory CategoryTheory.Limits AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_exists_isAffineOpen_isFrameOn_preimage_of_isDirectLimit.AlgebraicGeometry TopologicalSpace Opposite"

universe u

namespace DirLimSpread

section Ring

variable {κ : Type u} [Preorder κ]
  {G : κ → Type u} [∀ j, CommRing (G j)] (φ : ∀ j k : κ, j ≤ k → G j →+* G k)
  [DirectedSystem G fun j k h => ⇑(φ j k h)]
  {R : Type u} [CommRing R] (g : ∀ j, G j →+* R)

theorem φ_self (j : κ) : φ j j le_rfl = RingHom.id (G j) :=
  RingHom.ext fun x => DirectedSystem.map_self (f := fun j k h => ⇑(φ j k h)) x

theorem φ_comp {j k l : κ} (hjk : j ≤ k) (hkl : k ≤ l) : (φ k l hkl).comp (φ j k hjk) = φ j l (hjk.trans hkl) :=
  RingHom.ext fun x => DirectedSystem.map_map (f := fun j k h => ⇑(φ j k h)) hjk hkl x

@[simps]
def ringDiag : κ ⥤ CommRingCat.{u} where
  obj j := CommRingCat.of (G j)
  map {j k} h := CommRingCat.ofHom (φ j k (leOfHom h))
  map_id j := by rw [← CommRingCat.ofHom_id]; congr 1; exact φ_self φ j
  map_comp {j k l} h h' := by rw [← CommRingCat.ofHom_comp]; congr 1; exact (φ_comp φ _ _).symm

@[simps]
def ringCocone (hRc : ∀ i j hij x, g j (φ i j hij x) = g i x) : Cocone (ringDiag φ) where
  pt := CommRingCat.of R
  ι := { app := fun j => CommRingCat.ofHom (g j)
         naturality := fun {j k} h => by
           apply CommRingCat.hom_ext; ext x
           have h__af := hRc j k (leOfHom h) x
           simp at h__af ⊢
           exact h__af }

noncomputable def specDiag : κᵒᵖ ⥤ Scheme.{u} := (ringDiag φ).op ⋙ Scheme.Spec

theorem specDiag_obj (j : κᵒᵖ) : (specDiag φ).obj j = Spec (CommRingCat.of (G j.unop)) := rfl

theorem specDiag_map {j k : κᵒᵖ} (h : j ⟶ k) :
    (specDiag φ).map h = Spec.map (CommRingCat.ofHom (φ k.unop j.unop (leOfHom h.unop))) := rfl

scoped instance isAffine_specDiag_obj (j : κᵒᵖ) : IsAffine ((specDiag φ).obj j) := (inferInstance : IsAffine (Spec _))

scoped instance isAffineHom_specDiag_map {j k : κᵒᵖ} (h : j ⟶ k) : IsAffineHom ((specDiag φ).map h) :=
  (inferInstance : IsAffineHom (Spec.map _))

variable [Nonempty κ] [IsDirectedOrder κ] (hR : IsDirectLimit (fun j k h => ⇑(φ j k h)) fun j => ⇑(g j))

noncomputable def isColimitRingCocone : IsColimit (ringCocone φ g hR.compatibility) := by
  have hT : IsColimit ((forget CommRingCat.{u}).mapCocone (ringCocone φ g hR.compatibility)) := by
    refine Types.FilteredColimit.isColimitOf _ _ (fun x => ?_) (fun j k xj xk h => ?_)
    · obtain ⟨j, xj, hx⟩ := hR.surj x
      exact ⟨j, xj, by have h__af := hx.symm; simp at h__af ⊢; exact h__af⟩
    · have h' : g j xj = g k xk := by simp at h; exact h
      obtain ⟨l, hjl, hkl, e⟩ := hR.inj j k xj xk h'
      exact ⟨l, homOfLE hjl, homOfLE hkl, by simp at e ⊢; exact e⟩
  haveI : ReflectsColimit (ringDiag φ) (forget CommRingCat.{u}) :=
    reflectsColimit_of_reflectsIsomorphisms _ _
  exact isColimitOfReflects (forget CommRingCat.{u}) hT

noncomputable def specCone : Cone (specDiag φ) := Scheme.Spec.mapCone (ringCocone φ g hR.compatibility).op

theorem specCone_pt : (specCone φ g hR).pt = Spec (CommRingCat.of R) := rfl

theorem specCone_π (j : κᵒᵖ) : (specCone φ g hR).π.app j = Spec.map (CommRingCat.ofHom (g j.unop)) := rfl

noncomputable def isLimitSpecCone : IsLimit (specCone φ g hR) :=
  haveI : PreservesLimitsOfSize.{u, u} Scheme.Spec.{u} := ΓSpec.adjunction.rightAdjoint_preservesLimits
  isLimitOfPreserves Scheme.Spec (isColimitRingCocone φ g hR).op

end Ring

section BaseChange

variable {κ : Type u} [Preorder κ]
  {G : κ → Type u} [∀ j, CommRing (G j)] (φ : ∀ j k : κ, j ≤ k → G j →+* G k)
  {R : Type u} [CommRing R] (g : ∀ j, G j →+* R)

noncomputable abbrev sφ {j k : κ} (h : j ≤ k) : Spec (CommRingCat.of (G k)) ⟶ Spec (CommRingCat.of (G j)) :=
  Spec.map (CommRingCat.ofHom (φ j k h))

noncomputable abbrev sg (j : κ) : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of (G j)) :=
  Spec.map (CommRingCat.ofHom (g j))

theorem sφ_irrel {j k : κ} (h h' : j ≤ k) : sφ φ h = sφ φ h' := rfl

theorem specLimitMap_comp_specTransition (hRc : ∀ i j hij x, g j (φ i j hij x) = g i x) {j k : κ} (hjk : j ≤ k) :
    sg g k ≫ sφ φ hjk = sg g j := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 2
  exact RingHom.ext fun x => hRc j k hjk x

variable [DirectedSystem G fun j k h => ⇑(φ j k h)]

theorem sφ_comp {j k l : κ} (hjk : j ≤ k) (hkl : k ≤ l) : sφ φ hkl ≫ sφ φ hjk = sφ φ (hjk.trans hkl) := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, φ_comp φ hjk hkl]

theorem sφ_self (j : κ) : sφ φ (le_refl j) = 𝟙 _ := by
  rw [← Spec.map_id]
  change Spec.map (CommRingCat.ofHom (φ _ _ le_rfl)) = _
  rw [φ_self φ]
  rfl

variable (b : κ) (hb : ∀ j, b ≤ j) {X : Scheme.{u}} (fX : X ⟶ Spec (CommRingCat.of (G b)))

noncomputable def D : κᵒᵖ ⥤ Scheme.{u} where
  obj j := pullback fX (sφ φ (hb j.unop))
  map {j k} f := pullback.map fX (sφ φ (hb j.unop)) fX (sφ φ (hb k.unop)) (𝟙 X) (sφ φ (leOfHom f.unop)) (𝟙 _)
      (by rw [Category.comp_id, Category.id_comp]) (by rw [Category.comp_id, sφ_comp])
  map_id j := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst, Category.id_comp, Category.comp_id]
    · rw [pullback.lift_snd, Category.id_comp]
      convert Category.comp_id _
      exact sφ_self φ _
  map_comp {j k l} f f' := by
    apply pullback.hom_ext
    · simp only [pullback.lift_fst, Category.assoc, Category.comp_id]
    · simp only [pullback.lift_snd, Category.assoc, pullback.lift_snd_assoc]
      rw [sφ_comp]

noncomputable def t : D φ b hb fX ⟶ (Functor.const _).obj (Spec (CommRingCat.of (G b))) where
  app j := pullback.fst fX (sφ φ (hb j.unop)) ≫ fX
  naturality {j k} f := by
    simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.comp_id, D]
    rw [← Category.assoc, pullback.lift_fst, Category.comp_id]

theorem D_obj (j : κᵒᵖ) : (D φ b hb fX).obj j = pullback fX (sφ φ (hb j.unop)) := rfl

theorem D_map_fst {j k : κᵒᵖ} (f : j ⟶ k) :
    (D φ b hb fX).map f ≫ pullback.fst fX (sφ φ (hb k.unop)) = pullback.fst fX (sφ φ (hb j.unop)) :=
  (pullback.lift_fst _ _ _).trans (Category.comp_id _)

theorem D_map_snd {j k : κᵒᵖ} (f : j ⟶ k) :
    (D φ b hb fX).map f ≫ pullback.snd fX (sφ φ (hb k.unop)) =
      pullback.snd fX (sφ φ (hb j.unop)) ≫ sφ φ (leOfHom f.unop) :=
  pullback.lift_snd _ _ _

theorem t_app (j : κᵒᵖ) : (t φ b hb fX).app j = pullback.fst fX (sφ φ (hb j.unop)) ≫ fX := rfl

theorem isPullback_D_map {j k : κᵒᵖ} (f : j ⟶ k) :
    IsPullback ((D φ b hb fX).map f) (pullback.snd fX (sφ φ (hb j.unop))) (pullback.snd fX (sφ φ (hb k.unop)))
      (sφ φ (leOfHom f.unop)) :=
  IsPullback.of_right (by have h__af := (IsPullback.of_hasPullback fX (sφ φ (hb j.unop))); simp only [D_map_fst, sφ_comp] at h__af ⊢; exact h__af)
    (D_map_snd φ b hb fX f) (IsPullback.of_hasPullback _ _)

scoped instance isAffineHom_D_map {j k : κᵒᵖ} (f : j ⟶ k) : IsAffineHom ((D φ b hb fX).map f) :=
  MorphismProperty.of_isPullback (P := @IsAffineHom) (isPullback_D_map φ b hb fX f).flip inferInstance

scoped instance compactSpace_pullback_sφ [CompactSpace X] (j : κ) : CompactSpace ↥(pullback fX (sφ φ (hb j))) := by
  haveI : IsAffineHom (sφ φ (hb j)) := inferInstance
  haveI : QuasiCompact (sφ φ (hb j)) := inferInstance
  infer_instance

scoped instance compactSpace_D_obj [CompactSpace X] (j : κᵒᵖ) : CompactSpace ((D φ b hb fX).obj j) :=
  compactSpace_pullback_sφ φ b hb fX j.unop

scoped instance quasiSeparatedSpace_pullback_sφ [QuasiSeparatedSpace X] (j : κ) :
    QuasiSeparatedSpace ↥(pullback fX (sφ φ (hb j))) := by
  haveI : QuasiSeparated (pullback.fst fX (sφ φ (hb j))) := inferInstance
  exact quasiSeparatedSpace_of_quasiSeparated (pullback.fst fX (sφ φ (hb j)))

scoped instance quasiSeparatedSpace_D_obj [QuasiSeparatedSpace X] (j : κᵒᵖ) : QuasiSeparatedSpace ((D φ b hb fX).obj j) :=
  quasiSeparatedSpace_pullback_sφ φ b hb fX j.unop

noncomputable def α : D φ b hb fX ⟶ specDiag φ where
  app j := pullback.snd fX (sφ φ (hb j.unop))
  naturality {j k} f := D_map_snd φ b hb fX f

section Cone

variable (hRc : ∀ i j hij x, g j (φ i j hij x) = g i x)

noncomputable def c : Cone (D φ b hb fX) where
  pt := pullback fX (sg g b)
  π :=
    { app := fun j => pullback.map fX (sg g b) fX (sφ φ (hb j.unop)) (𝟙 X) (sg g j.unop) (𝟙 _)
          (by rw [Category.comp_id, Category.id_comp]) (by rw [Category.comp_id, specLimitMap_comp_specTransition φ g hRc])
      naturality := by
        intro j k f
        simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.id_comp, D]
        apply pullback.hom_ext
        · simp only [Category.assoc, pullback.lift_fst, Category.comp_id]
        · simp only [Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc]
          rw [specLimitMap_comp_specTransition φ g hRc] }

theorem c_pt : (c φ g b hb fX hRc).pt = pullback fX (sg g b) := rfl

theorem c_π_fst (j : κᵒᵖ) :
    (c φ g b hb fX hRc).π.app j ≫ pullback.fst fX (sφ φ (hb j.unop)) = pullback.fst fX (sg g b) :=
  (pullback.lift_fst _ _ _).trans (Category.comp_id _)

theorem c_π_snd (j : κᵒᵖ) :
    (c φ g b hb fX hRc).π.app j ≫ pullback.snd fX (sφ φ (hb j.unop)) = pullback.snd fX (sg g b) ≫ sg g j.unop :=
  pullback.lift_snd _ _ _

theorem isPullback_c_π (j : κᵒᵖ) :
    IsPullback ((c φ g b hb fX hRc).π.app j) (pullback.snd fX (sg g b)) (pullback.snd fX (sφ φ (hb j.unop)))
      (sg g j.unop) :=
  IsPullback.of_right (by have h__af := (IsPullback.of_hasPullback fX (sg g b)); simp only [c_π_fst, specLimitMap_comp_specTransition φ g hRc] at h__af ⊢; exact h__af)
    (c_π_snd φ g b hb fX hRc j) (IsPullback.of_hasPullback _ _)

end Cone

variable [Nonempty κ] [IsDirectedOrder κ] (hR : IsDirectLimit (fun j k h => ⇑(φ j k h)) fun j => ⇑(g j))

noncomputable def isLimitCone : IsLimit (c φ g b hb fX hR.compatibility) :=
  haveI : IsConnected κᵒᵖ := by
    haveI : IsConnected κ := IsFiltered.isConnected κ
    infer_instance
  isLimitOfIsPullbackOfIsConnected (α φ b hb fX) _ (specCone φ g hR)
    { hom := pullback.snd fX (sg g b)
      w := fun j => (c_π_snd φ g b hb fX hR.compatibility j).symm }
    (fun j => isPullback_c_π φ g b hb fX hR.compatibility j) (isLimitSpecCone φ g hR)

end BaseChange

section FlatFamilyAndSectionProperties

variable {κ : Type u} [Preorder κ]
  {G : κ → Type u} [∀ j, CommRing (G j)] {φ : ∀ j k : κ, j ≤ k → G j →+* G k}
  [DirectedSystem G fun j k h => ⇑(φ j k h)]
  {R : Type u} [CommRing R] {g : ∀ j, G j →+* R}
  {b : κ} {hb : ∀ j, b ≤ j} {X : Scheme.{u}} {fX : X ⟶ Spec (CommRingCat.of (G b))}
  {hRc : ∀ i j hij x, g j (φ i j hij x) = g i x}

noncomputable def proj (φ : ∀ j k : κ, j ≤ k → G j →+* G k) [DirectedSystem G fun j k h => ⇑(φ j k h)]
    (g : ∀ j, G j →+* R) (hb : ∀ j, b ≤ j)
    (fX : X ⟶ Spec (CommRingCat.of (G b))) (hRc : ∀ i j hij x, g j (φ i j hij x) = g i x) (j : κ) :
    pullback fX (sg g b) ⟶ (D φ b hb fX).obj (op j) :=
  (c φ g b hb fX hRc).π.app (op j)

noncomputable def fstL (φ : ∀ j k : κ, j ≤ k → G j →+* G k) [DirectedSystem G fun j k h => ⇑(φ j k h)]
    (hb : ∀ j, b ≤ j) (fX : X ⟶ Spec (CommRingCat.of (G b))) (j : κ) : (D φ b hb fX).obj (op j) ⟶ X :=
  pullback.fst fX (sφ φ (hb j))

noncomputable def sndL (φ : ∀ j k : κ, j ≤ k → G j →+* G k) [DirectedSystem G fun j k h => ⇑(φ j k h)]
    (hb : ∀ j, b ≤ j) (fX : X ⟶ Spec (CommRingCat.of (G b))) (j : κ) :
    (D φ b hb fX).obj (op j) ⟶ Spec (CommRingCat.of (G j)) :=
  pullback.snd fX (sφ φ (hb j))

theorem proj_def (j : κ) : (c φ g b hb fX hRc).π.app (op j) = proj φ g hb fX hRc j := rfl
theorem fstL_def (j : κ) : pullback.fst fX (sφ φ (hb j)) = fstL φ hb fX j := rfl
theorem sndL_def (j : κ) : pullback.snd fX (sφ φ (hb j)) = sndL φ hb fX j := rfl
theorem structureMap_app_eq_levelFst_comp (j : κ) : (t φ b hb fX).app (op j) = fstL φ hb fX j ≫ fX := rfl

theorem level_hom_ext {j : κ} {W : Scheme.{u}} {a a' : W ⟶ (D φ b hb fX).obj (op j)}
    (h₁ : a ≫ fstL φ hb fX j = a' ≫ fstL φ hb fX j) (h₂ : a ≫ sndL φ hb fX j = a' ≫ sndL φ hb fX j) : a = a' :=
  pullback.hom_ext h₁ h₂

theorem conditionL (j : κ) : fstL φ hb fX j ≫ fX = sndL φ hb fX j ≫ sφ φ (hb j) := pullback.condition

noncomputable def liftL (φ : ∀ j k : κ, j ≤ k → G j →+* G k) [DirectedSystem G fun j k h => ⇑(φ j k h)]
    (hb : ∀ j, b ≤ j) (fX : X ⟶ Spec (CommRingCat.of (G b))) (j : κ) {W : Scheme.{u}} (a : W ⟶ X)
    (a' : W ⟶ Spec (CommRingCat.of (G j))) (w : a ≫ fX = a' ≫ sφ φ (hb j)) : W ⟶ (D φ b hb fX).obj (op j) :=
  pullback.lift a a' w

theorem levelLift_levelFst (j : κ) {W : Scheme.{u}} (a : W ⟶ X) (a' : W ⟶ Spec (CommRingCat.of (G j)))
    (w : a ≫ fX = a' ≫ sφ φ (hb j)) : liftL φ hb fX j a a' w ≫ fstL φ hb fX j = a :=
  pullback.lift_fst _ _ _

theorem levelLift_levelSnd (j : κ) {W : Scheme.{u}} (a : W ⟶ X) (a' : W ⟶ Spec (CommRingCat.of (G j)))
    (w : a ≫ fX = a' ≫ sφ φ (hb j)) : liftL φ hb fX j a a' w ≫ sndL φ hb fX j = a' :=
  pullback.lift_snd _ _ _

theorem D_map_eq {j j' : κ} (f f' : (op j' : κᵒᵖ) ⟶ op j) : (D φ b hb fX).map f = (D φ b hb fX).map f' := by
  rw [Subsingleton.elim f f']

theorem D_map_fstL {j j' : κ} (f : (op j' : κᵒᵖ) ⟶ op j) : (D φ b hb fX).map f ≫ fstL φ hb fX j = fstL φ hb fX j' :=
  D_map_fst φ b hb fX f

theorem D_map_sndL {j j' : κ} (f : (op j' : κᵒᵖ) ⟶ op j) :
    (D φ b hb fX).map f ≫ sndL φ hb fX j = sndL φ hb fX j' ≫ sφ φ (leOfHom f.unop) :=
  D_map_snd φ b hb fX f

theorem D_map_map {j j' j'' : κ} (f : (op j' : κᵒᵖ) ⟶ op j) (f' : (op j'' : κᵒᵖ) ⟶ op j') (f'' : (op j'' : κᵒᵖ) ⟶ op j) :
    (D φ b hb fX).map f' ≫ (D φ b hb fX).map f = (D φ b hb fX).map f'' := by
  rw [← Functor.map_comp, Subsingleton.elim (f' ≫ f) f'']

theorem proj_map {j j' : κ} (f : (op j' : κᵒᵖ) ⟶ op j) : proj φ g hb fX hRc j' ≫ (D φ b hb fX).map f = proj φ g hb fX hRc j :=
  (c φ g b hb fX hRc).w f

theorem proj_fstL (j : κ) : proj φ g hb fX hRc j ≫ fstL φ hb fX j = pullback.fst fX (sg g b) := c_π_fst φ g b hb fX hRc _

theorem proj_sndL (j : κ) : proj φ g hb fX hRc j ≫ sndL φ hb fX j = pullback.snd fX (sg g b) ≫ sg g j :=
  c_π_snd φ g b hb fX hRc _

def homOp {j j' : κ} (h : j ≤ j') : (op j' : κᵒᵖ) ⟶ op j := (homOfLE h).op

end FlatFamilyAndSectionProperties

section Core

variable {κ : Type u} [Preorder κ] [Nonempty κ] [IsDirectedOrder κ]
  {G : κ → Type u} [∀ j, CommRing (G j)] (φ : ∀ j k : κ, j ≤ k → G j →+* G k)
  [DirectedSystem G fun j k h => ⇑(φ j k h)]
  {R : Type u} [CommRing R] (g : ∀ j, G j →+* R)
  (hR : IsDirectLimit (fun j k h => ⇑(φ j k h)) fun j => ⇑(g j))
  (b : κ) (hb : ∀ j, b ≤ j)

include hR in

theorem exists_open_core {X : Scheme.{u}} (fX : X ⟶ Spec (CommRingCat.of (G b)))
    (U : (pullback fX (sg g b)).Opens) (hU : IsCompact (U : Set ↥(pullback fX (sg g b)))) :
    ∃ (j : κ) (V : ((D φ b hb fX).obj (op j)).Opens),
      IsCompact (V : Set ↥((D φ b hb fX).obj (op j))) ∧ proj φ g hb fX hR.compatibility j ⁻¹ᵁ V = U := by
  obtain ⟨j, V, hV, e⟩ := exists_preimage_eq (D φ b hb fX) (c φ g b hb fX hR.compatibility) (isLimitCone φ g b hb fX hR) U hU
  obtain ⟨j⟩ := j
  exact ⟨j, V, hV, e⟩

end Core

section Reindex

variable {ι : Type u} [Preorder ι]
  {G : ι → Type u} [∀ i, CommRing (G i)] (φ : ∀ i j : ι, i ≤ j → G i →+* G j)
  {R : Type u} [CommRing R] (g : ∀ i, G i →+* R) (i : ι)

abbrev J (i : ι) : Type u := {j : ι // i ≤ j}

abbrev φ' (j k : J i) (h : j ≤ k) : G j.1 →+* G k.1 := φ j.1 k.1 h

abbrev g' (j : J i) : G j.1 →+* R := g j.1

abbrev bot : J i := ⟨i, le_rfl⟩

theorem bot_le (j : J i) : bot i ≤ j := j.2

scoped instance directedSystem' [DirectedSystem G fun i j h => ⇑(φ i j h)] :
    DirectedSystem (fun j : J i => G j.1) fun j k h => ⇑(φ' φ i j k h) where
  map_self := fun j x => DirectedSystem.map_self (f := fun i j h => ⇑(φ i j h)) x
  map_map := fun _ _ _ hjk hkl x => DirectedSystem.map_map (f := fun i j h => ⇑(φ i j h)) hjk hkl x

scoped instance nonempty' : Nonempty (J i) := ⟨bot i⟩

scoped instance isDirectedOrder' [IsDirectedOrder ι] : IsDirectedOrder (J i) :=
  ⟨fun j k => by
    obtain ⟨m, hjm, hkm⟩ := exists_ge_ge j.1 k.1
    exact ⟨⟨m, j.2.trans hjm⟩, hjm, hkm⟩⟩

theorem isDirectLimit' [DirectedSystem G fun i j h => ⇑(φ i j h)] [IsDirectedOrder ι]
    (hR : IsDirectLimit (fun i j h => ⇑(φ i j h)) fun i => ⇑(g i)) :
    IsDirectLimit (fun j k h => ⇑(φ' φ i j k h)) fun j => ⇑(g' g i j) where
  surj x := by
    obtain ⟨l, xl, hx⟩ := hR.surj x
    obtain ⟨m, him, hlm⟩ := exists_ge_ge i l
    exact ⟨⟨m, him⟩, φ l m hlm xl, (hR.compatibility l m hlm xl).trans hx⟩
  inj j k xj xk h := by
    obtain ⟨m, hjm, hkm, e⟩ := hR.inj j.1 k.1 xj xk h
    exact ⟨⟨m, j.2.trans hjm⟩, hjm, hkm, e⟩
  compatibility j k h x := hR.compatibility j.1 k.1 h x

end Reindex

end DirLimSpread
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_exists_isAffineOpen_isFrameOn_preimage_of_isDirectLimit.DirLimSpread"

namespace AlgebraicGeometry p2m_export "AlgebraicGeometry" "Spec.map_comp Surjective quasiSeparatedSpace_of_quasiSeparated Scheme.exists_isOpenCover_and_isAffine QuasiCompact IsAffine Spec Spec.map Scheme QuasiCompact.compactSpace_of_compactSpace ΓSpec.adjunction Spec.map_id Scheme.Spec IsAffineOpen Scheme.Modules QuasiSeparated exists_preimage_eq IsAffineHom Scheme.Modules.IsFrameOn Scheme.Modules.IsInvertible" namespace Scheme p2m_export "AlgebraicGeometry.Scheme" "forget exists_isOpenCover_and_isAffine mk Γ isBasis_affineOpens Modules Opens Modules.IsFrameOn Modules.IsInvertible" namespace Modules p2m_export "AlgebraicGeometry.Scheme.Modules" "hom_ext pullback presheaf IsFrameOn IsInvertible IsInvertible.exists_isFrameOn" end AlgebraicGeometry.Scheme.Modules
p2m_open_scoped "AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.Modules" in
theorem AlgebraicGeometry.Scheme.Modules.exists_isFrameOn_congr {Y : Scheme.{u}} {M : Y.Modules}
    {U U' : Y.Opens} (h : U = U') (hU : ∃ s : Γ(M, U), Scheme.Modules.IsFrameOn s U) :
    ∃ s : Γ(M, U'), Scheme.Modules.IsFrameOn s U' := by
  subst h
  exact hU

open DirLimSpread in

theorem solution
    {ι : Type u} [Preorder ι] [Nonempty ι] [IsDirected ι (· ≤ ·)]
    {G : ι → Type u} [∀ i, CommRing (G i)] (φ : ∀ i j : ι, i ≤ j → G i →+* G j)
    [DirectedSystem G fun i j h => ⇑(φ i j h)]
    {R : Type u} [CommRing R] (g : ∀ i, G i →+* R)
    (hR : IsDirectLimit (fun i j h => ⇑(φ i j h)) fun i => ⇑(g i))
    (i : ι) {X : Scheme.{u}} (fX : X ⟶ Spec (CommRingCat.of (G i))) [QuasiCompact fX] [QuasiSeparated fX]
    (𝓛 : (Limits.pullback fX (Spec.map (CommRingCat.ofHom (g i)))).Modules) (h𝓛 : Scheme.Modules.IsInvertible 𝓛) :
    ∃ (j : ι) (hij : i ≤ j) (n : ℕ) (W : ULift.{u} (Fin n) → (Limits.pullback fX (Spec.map (CommRingCat.ofHom (φ i j hij)))).Opens),
      (∀ k, IsAffineOpen (W k)) ∧
      ∀ (c : Limits.pullback fX (Spec.map (CommRingCat.ofHom (g i))) ⟶ Limits.pullback fX (Spec.map (CommRingCat.ofHom (φ i j hij)))),
        c ≫ Limits.pullback.fst fX (Spec.map (CommRingCat.ofHom (φ i j hij))) = Limits.pullback.fst fX (Spec.map (CommRingCat.ofHom (g i))) →
        c ≫ Limits.pullback.snd fX (Spec.map (CommRingCat.ofHom (φ i j hij))) = Limits.pullback.snd fX (Spec.map (CommRingCat.ofHom (g i))) ≫ Spec.map (CommRingCat.ofHom (g j)) →
        (⨆ k, c ⁻¹ᵁ W k) = ⊤ ∧
        ∃ s : ∀ k, Γ(𝓛, c ⁻¹ᵁ W k), ∀ k, Scheme.Modules.IsFrameOn (s k) (c ⁻¹ᵁ W k) := by
  classical
  haveI : IsDirectedOrder ι := ‹IsDirected ι (· ≤ ·)›
  have hR' := isDirectLimit' φ g i hR
  haveI : CompactSpace ↥X := QuasiCompact.compactSpace_of_compactSpace fX
  haveI : QuasiSeparatedSpace ↥X := quasiSeparatedSpace_of_quasiSeparated fX

  have hc := isLimitCone (φ' φ i) (g' g i) (bot i) (bot_le i) fX hR'

  let XR : Scheme.{u} := Limits.pullback fX (Spec.map (CommRingCat.ofHom (g i)))
  let Jt : Type u := {A : XR.Opens // IsAffineOpen A ∧ ∃ s : Γ(𝓛, A), Scheme.Modules.IsFrameOn s A}
  have hcov : IsOpenCover (fun A : Jt => (A.1 : XR.Opens)) := by
    refine IsOpenCover.mk (top_le_iff.mp fun x _ => ?_)
    obtain ⟨U, s, hxU, hs⟩ := h𝓛.exists_isFrameOn x
    obtain ⟨_, ⟨A, hA, rfl⟩, hxA, hAU⟩ := XR.isBasis_affineOpens.exists_subset_of_mem_open hxU U.isOpen
    have hsA : Scheme.Modules.IsFrameOn (𝓛.presheaf.map (homOfLE hAU).op s) A := (hs.map (homOfLE hAU)).mono hAU
    exact Opens.mem_iSup.mpr ⟨⟨A, hA, _, hsA⟩, hxA⟩
  obtain ⟨jo, S, V, hV, hVU⟩ :=
    Scheme.exists_isOpenCover_and_isAffine (D (φ' φ i) (bot i) (bot_le i) fX)
      (DirLimSpread.c (φ' φ i) (g' g i) (bot i) (bot_le i) fX hR'.compatibility) hc
      (fun A : Jt => (A.1 : XR.Opens)) hcov (fun A => A.2.1)
  obtain ⟨j⟩ := jo

  let e : ULift.{u} (Fin S.card) → ↥S := fun k => S.equivFin.symm k.down
  have he : Function.Surjective e := fun A => ⟨ULift.up (S.equivFin A), by simp [e]⟩
  refine ⟨j.1, j.2, S.card, fun k => V (e k), fun k => (hVU (e k)).1, fun cX hX₁ hX₂ => ?_⟩
  have ecX : cX = proj (φ' φ i) (g' g i) (bot_le i) fX hR'.compatibility j := by
    apply pullback.hom_ext
    · rw [hX₁]
      exact (proj_fstL (φ := φ' φ i) (g := g' g i) (hb := bot_le i) (fX := fX) (hRc := hR'.compatibility) j).symm
    · rw [hX₂]
      exact (proj_sndL (φ := φ' φ i) (g := g' g i) (hb := bot_le i) (fX := fX) (hRc := hR'.compatibility) j).symm

  have hpre : ∀ k, cX ⁻¹ᵁ V (e k) = (e k).1.1 := fun k => by
    rw [ecX]
    exact ((hVU (e k)).2).symm
  refine ⟨?_, ?_⟩
  ·
    refine top_le_iff.mp fun x _ => ?_
    have hx : cX.base x ∈ (⨆ A : ↥S, V A) := by
      rw [hV.iSup_eq_top]
      exact trivial
    obtain ⟨A, hA⟩ := Opens.mem_iSup.mp hx
    obtain ⟨k, rfl⟩ := he A
    exact Opens.mem_iSup.mpr ⟨k, show x ∈ cX ⁻¹ᵁ V (e k) from hA⟩
  ·
    have hex : ∀ k, ∃ s : Γ(𝓛, cX ⁻¹ᵁ V (e k)), Scheme.Modules.IsFrameOn s (cX ⁻¹ᵁ V (e k)) := fun k =>
      Scheme.Modules.exists_isFrameOn_congr (hpre k).symm (e k).1.2.2
    exact ⟨fun k => (hex k).choose, fun k => (hex k).choose_spec⟩
end S_AlgebraicGeometry_Scheme_Modules_IsInvertible_exists_isAffineOpen_isFrameOn_preimage_of_isDirectLimit
end FermatProofs
end
section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite

universe u

theorem AlgebraicGeometry.Scheme.Modules.IsInvertible.exists_isAffineOpen_isFrameOn_preimage_of_isDirectLimit
    {ι : Type u} [Preorder ι] [Nonempty ι] [IsDirected ι (· ≤ ·)]
    {G : ι → Type u} [∀ i, CommRing (G i)] (φ : ∀ i j : ι, i ≤ j → G i →+* G j)
    [DirectedSystem G fun i j h => ⇑(φ i j h)]
    {R : Type u} [CommRing R] (g : ∀ i, G i →+* R)
    (hR : IsDirectLimit (fun i j h => ⇑(φ i j h)) fun i => ⇑(g i))
    (i : ι) {X : Scheme.{u}} (fX : X ⟶ Spec (CommRingCat.of (G i))) [QuasiCompact fX] [QuasiSeparated fX]
    (𝓛 : (Limits.pullback fX (Spec.map (CommRingCat.ofHom (g i)))).Modules) (h𝓛 : Scheme.Modules.IsInvertible 𝓛) :
    ∃ (j : ι) (hij : i ≤ j) (n : ℕ) (W : ULift.{u} (Fin n) → (Limits.pullback fX (Spec.map (CommRingCat.ofHom (φ i j hij)))).Opens),
      (∀ k, IsAffineOpen (W k)) ∧
      ∀ (c : Limits.pullback fX (Spec.map (CommRingCat.ofHom (g i))) ⟶ Limits.pullback fX (Spec.map (CommRingCat.ofHom (φ i j hij)))),
        c ≫ Limits.pullback.fst fX (Spec.map (CommRingCat.ofHom (φ i j hij))) = Limits.pullback.fst fX (Spec.map (CommRingCat.ofHom (g i))) →
        c ≫ Limits.pullback.snd fX (Spec.map (CommRingCat.ofHom (φ i j hij))) = Limits.pullback.snd fX (Spec.map (CommRingCat.ofHom (g i))) ≫ Spec.map (CommRingCat.ofHom (g j)) →
        (⨆ k, c ⁻¹ᵁ W k) = ⊤ ∧
        ∃ s : ∀ k, Γ(𝓛, c ⁻¹ᵁ W k), ∀ k, Scheme.Modules.IsFrameOn (s k) (c ⁻¹ᵁ W k) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_exists_isAffineOpen_isFrameOn_preimage_of_isDirectLimit.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_Modules_exists_isInvertible_nonempty_pullback_iso_of_isInvertible_of_isDirectLimit
attribute [-instance] SheafOfModules.isIso_ihomModelToIhom PresheafOfModules.PullbackMonoidal.pullback_monoidal PresheafOfModules.PullbackMonoidal.isIso_δ PresheafOfModules.pushforward_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_η PresheafOfModules.free_monoidal PresheafOfModules.restrictScalars_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_pullback_oplax_tensorator PresheafOfModules.pullback_oplaxMonoidal PresheafOfModules.PullbackMonoidal.instPreservesColimitsOfSizeCompOppositeCommRingCatRingCatForget₂RingHomCarrierCarrierPb PresheafOfModules.pullback_monoidal' AlgebraicGeometry.Scheme.Modules.preservesBinaryProducts_opensMap AlgebraicGeometry.Scheme.Modules.pullback_monoidal AlgebraicGeometry.Scheme.Modules.sheafify_isLocalization' AlgebraicGeometry.Scheme.Modules.preservesTerminal_opensMap AlgebraicGeometry.Scheme.Modules.pullback₀_monoidal AlgebraicGeometry.Scheme.Modules.preservesFiniteProducts_opensMap AlgebraicGeometry.Scheme.Modules.instLiftingPresheafOfModulesSheafifyPresheafWOpensCarrierCarrierCommRingCatGrothendieckTopologyObjFunctorOppositeIsSheafSheafCompPullback₀Pullback TwoChartCech.Sections.M0_moduleA TwoChartCech.Sections.M1_module TwoChartCech.Cover.A01_algebra TwoChartCech.Cover.A0_algebra TwoChartCech.Cover.A1_commRing TwoChartCech.Cover.A1_algebra TwoChartCech.Sections.M01_module TwoChartCech.Sections.M0_addCommGroup TwoChartCech.Sections.M0_tower TwoChartCech.Sections.M01_addCommGroup TwoChartCech.Cover.A0_commRing TwoChartCech.Sections.M1_tower TwoChartCech.Sections.M01_moduleA TwoChartCech.Sections.M0_module TwoChartCech.Sections.M1_moduleA TwoChartCech.Sections.M1_addCommGroup TwoChartCech.Cover.A01_commRing TwoChartCech.Sections.M01_tower CoherentBaseChange.TwoTermComplex.C0_module CoherentBaseChange.TwoTermComplex.C0_addCommGroup CoherentBaseChange.TwoTermComplex.C1_module CoherentBaseChange.TwoTermComplex.C1_addCommGroup
attribute [-instance] CoherentBaseChange.TwoTermComplex.C0_free CoherentBaseChange.TwoTermComplex.C1_finite CoherentBaseChange.TwoTermComplex.C0_finite CoherentBaseChange.TwoTermComplex.C1_free
attribute [-simp] PresheafOfModules.InternalHom.IsSheafAux.appAt_toPresheafHom SheafOfModules.ihomSectionsEquivFamily_unit AlgebraicGeometry.Scheme.Modules.restrictHomEquivFamily_apply SheafOfModules.ihomEval_unit_app AlgebraicGeometry.Scheme.Modules.ihomEval_zero_right AlgebraicGeometry.Scheme.Modules.ihomEval_zero_left AlgebraicGeometry.Scheme.Modules.homOfFamily_app_apply SheafOfModules.unit_ihomSectionsEquivFamily AlgebraicGeometry.Scheme.Modules.familyOfHom_app AlgebraicGeometry.Scheme.Modules.restrictUnitIso_hom_app_apply AlgebraicGeometry.Scheme.Modules.restrictUnitIso_inv_app_apply AlgebraicGeometry.Scheme.Modules.restrictHomOfFamily_app_apply AlgebraicGeometry.Scheme.Modules.restrictHomEquivFamily_symm_apply PresheafOfModules.freeεIso_hom_app PresheafOfModules.freeμIso_hom_app AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.sizeOf_spec AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U1 AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U0 TwoChartCech.Sections.mk.injEq TwoChartCech.Cover.mk.injEq TwoChartCech.GrothendieckComplex.mk.injEq TwoChartCech.Sections.mk.sizeOf_spec TwoChartCech.Cover.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r0_apply TwoChartCech.GrothendieckComplex.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r1_apply CoherentBaseChange.TwoTermComplex.mk.sizeOf_spec CoherentBaseChange.TwoTermComplex.mk.injEq

set_option autoImplicit false

p2m_open "CategoryTheory CategoryTheory.Limits AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_Scheme_Modules_exists_isInvertible_nonempty_pullback_iso_of_isInvertible_of_isDirectLimit.AlgebraicGeometry TopologicalSpace Opposite"

universe u

noncomputable section

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "Spec.map_comp Scheme.Modules.pullback Scheme.Hom QuasiCompact Spec Spec.map Scheme Scheme.Hom.preimage_top Scheme.Modules.pullbackCongr Scheme.Modules.pullbackId Scheme.Modules QuasiSeparated Scheme.Hom.preimage_iSup Scheme.Hom.comp_preimage Scheme.Modules.map_smul Scheme.Modules.pullbackComp Scheme.Modules.UnitCocycle Scheme.Modules.IsInvertible Scheme.Modules.exists_pullback_glueOfCocycle_iso Scheme.Modules.exists_iso_app_eq_of_iSup_eq_top_of_forall_smul_eq Scheme.Modules.isInvertible_glueOfCocycle Scheme.Modules.UnitCocycle.exists_comap_eq_of_isDirectLimit Scheme.Modules.IsInvertible.exists_isAffineOpen_isFrameOn_preimage_of_isDirectLimit"
namespace LimitPic
p2m_open "AlgebraicGeometry"

p2m_open "AlgebraicGeometry.Scheme.Modules"

theorem coeff_unique {X : Scheme.{u}} {M : X.Modules} {U W : X.Opens} {s : Γ(M, U)} (hs : IsFrameOn s W)
    (hWU : W ≤ U) {g g' : Γ(X, W)}
    (h : g • M.presheaf.map (homOfLE hWU).op s = g' • M.presheaf.map (homOfLE hWU).op s) : g = g' :=
  (hs hWU le_rfl).1 h

theorem nonempty_pullback_glueOfCocycle_iso {X X' : Scheme.{u}} (π : X' ⟶ X) {ι : Type u} [LinearOrder ι]
    {U : ι → X.Opens} (hU : ⨆ i, U i = ⊤) (c : UnitCocycle U)
    (𝓛 : X'.Modules) (s : ∀ i, Γ(𝓛, π ⁻¹ᵁ U i)) (hs : ∀ i, IsFrameOn (s i) (π ⁻¹ᵁ U i))
    (htrans : ∀ i j, i < j →
      (c.comap π).u i j • 𝓛.presheaf.map (homOfLE (inf_le_left : π ⁻¹ᵁ U i ⊓ π ⁻¹ᵁ U j ≤ π ⁻¹ᵁ U i)).op (s i) =
        𝓛.presheaf.map (homOfLE (inf_le_right : π ⁻¹ᵁ U i ⊓ π ⁻¹ᵁ U j ≤ π ⁻¹ᵁ U j)).op (s j)) :
    Nonempty ((Scheme.Modules.pullback π).obj (glueOfCocycle c) ≅ 𝓛) := by
  obtain ⟨φ, -⟩ := AlgebraicGeometry.Scheme.Modules.exists_pullback_glueOfCocycle_iso π hU c
  have hT : ⨆ i, π ⁻¹ᵁ U i = ⊤ := π.iSup_preimage_eq_top hU
  let c' := c.comap π
  obtain ⟨e, -⟩ := AlgebraicGeometry.Scheme.Modules.exists_iso_app_eq_of_iSup_eq_top_of_forall_smul_eq
    (fun i => π ⁻¹ᵁ U i) hT (L := glueOfCocycle c') (L' := 𝓛) (fun i => glueFrame c' i) s
    (fun i => isFrameOn_glueFrame c' i) hs (by
      intro i j hij g hg
      have hu : (c'.u i j) • (glueOfCocycle c').presheaf.map (homOfLE inf_le_left).op (glueFrame c' i) =
          (glueOfCocycle c').presheaf.map (homOfLE inf_le_right).op (glueFrame c' j) :=
        (map_glueFrame_eq_smul c' i j).symm
      have hg' : g = c'.u i j :=
        coeff_unique ((isFrameOn_glueFrame c' i).mono inf_le_left) inf_le_left (hg.trans hu.symm)
      rw [hg']
      exact htrans i j hij)
  exact ⟨φ ≪≫ e⟩

theorem nonempty_pullback_glueOfCocycle_iso' {X X' : Scheme.{u}} (π : X' ⟶ X) {ι : Type u} [LinearOrder ι]
    {U : ι → X.Opens} (hU : ⨆ i, U i = ⊤) (c : UnitCocycle U)
    (V : ι → X'.Opens) (hV : ∀ i, π ⁻¹ᵁ U i = V i)
    (𝓛 : X'.Modules) (s : ∀ i, Γ(𝓛, V i)) (hs : ∀ i, IsFrameOn (s i) (V i))
    (htrans : ∀ i j, i < j →
      X'.presheaf.map (eqToHom (show V i ⊓ V j = π ⁻¹ᵁ U i ⊓ π ⁻¹ᵁ U j by rw [hV i, hV j])).op
          ((c.comap π).u i j) •
        𝓛.presheaf.map (homOfLE (inf_le_left : V i ⊓ V j ≤ V i)).op (s i) =
        𝓛.presheaf.map (homOfLE (inf_le_right : V i ⊓ V j ≤ V j)).op (s j)) :
    Nonempty ((Scheme.Modules.pullback π).obj (glueOfCocycle c) ≅ 𝓛) := by
  obtain rfl : V = fun i => π ⁻¹ᵁ U i := funext fun i => (hV i).symm
  refine nonempty_pullback_glueOfCocycle_iso π hU c 𝓛 s hs (fun i j hij => ?_)
  have h := htrans i j hij
  rw [eqToHom_refl, op_id, X'.presheaf.map_id] at h
  exact h

section FramesCocycle

variable {X : Scheme.{u}} {ι : Type u} (V : ι → X.Opens) (𝓛 : X.Modules)
  (s : ∀ i, Γ(𝓛, V i))

noncomputable abbrev rL {A B : X.Opens} (h : B ≤ A) : Γ(𝓛, A) → Γ(𝓛, B) :=
  fun x => 𝓛.presheaf.map (homOfLE h).op x

theorem lineBundleRestrict_trans {A B C : X.Opens} (hBA : B ≤ A) (hCB : C ≤ B) (x : Γ(𝓛, A)) :
    rL 𝓛 hCB (rL 𝓛 hBA x) = rL 𝓛 (hCB.trans hBA) x := by
  change (𝓛.presheaf.map (homOfLE hBA).op ≫ 𝓛.presheaf.map (homOfLE hCB).op) x = _
  rw [← Functor.map_comp]; rfl

theorem lineBundleRestrict_smul {A B : X.Opens} (h : B ≤ A) (g : Γ(X, A)) (x : Γ(𝓛, A)) :
    rL 𝓛 h (g • x) = GlueOfCocycle.rO h g • rL 𝓛 h x :=
  Scheme.Modules.map_smul 𝓛 (homOfLE h) g x

noncomputable def tr (hs : ∀ i, IsFrameOn (s i) (V i)) (i j : ι) : Γ(X, V i ⊓ V j) :=
  ((hs i).existsUnique (inf_le_left : V i ⊓ V j ≤ V i) inf_le_left (rL 𝓛 inf_le_right (s j))).choose

theorem tr_spec (hs : ∀ i, IsFrameOn (s i) (V i)) (i j : ι) : tr V 𝓛 s hs i j • rL 𝓛 (inf_le_left : V i ⊓ V j ≤ V i) (s i) = rL 𝓛 inf_le_right (s j) :=
  ((hs i).existsUnique (inf_le_left : V i ⊓ V j ≤ V i) inf_le_left (rL 𝓛 inf_le_right (s j))).choose_spec.1

theorem coeff_eq (hs : ∀ i, IsFrameOn (s i) (V i)) (i : ι) {W : X.Opens} (hW : W ≤ V i) {g g' : Γ(X, W)}
    (h : g • rL 𝓛 hW (s i) = g' • rL 𝓛 hW (s i)) : g = g' :=
  coeff_unique ((hs i).mono hW) hW h

theorem tr_spec_le (hs : ∀ i, IsFrameOn (s i) (V i)) (i j : ι) {W : X.Opens} (hW : W ≤ V i ⊓ V j) :
    GlueOfCocycle.rO hW (tr V 𝓛 s hs i j) • rL 𝓛 (hW.trans inf_le_left) (s i) = rL 𝓛 (hW.trans inf_le_right) (s j) := by
  have h := congrArg (rL 𝓛 hW) (tr_spec V 𝓛 s hs i j)
  rw [lineBundleRestrict_smul, lineBundleRestrict_trans, lineBundleRestrict_trans] at h
  exact h

theorem tr_refl (hs : ∀ i, IsFrameOn (s i) (V i)) (i : ι) : tr V 𝓛 s hs i i = 1 := by
  apply coeff_eq V 𝓛 s hs i (inf_le_left : V i ⊓ V i ≤ V i)
  rw [one_smul, tr_spec]

theorem tr_cocycle (hs : ∀ i, IsFrameOn (s i) (V i)) (i j k : ι) :
    GlueOfCocycle.rO (le_inf (inf_le_left.trans inf_le_left) (inf_le_left.trans inf_le_right) : V i ⊓ V j ⊓ V k ≤ V i ⊓ V j)
        (tr V 𝓛 s hs i j) *
      GlueOfCocycle.rO (le_inf (inf_le_left.trans inf_le_right) inf_le_right : V i ⊓ V j ⊓ V k ≤ V j ⊓ V k)
        (tr V 𝓛 s hs j k) =
    GlueOfCocycle.rO (le_inf (inf_le_left.trans inf_le_left) inf_le_right : V i ⊓ V j ⊓ V k ≤ V i ⊓ V k)
        (tr V 𝓛 s hs i k) := by

  have hWi : V i ⊓ V j ⊓ V k ≤ V i := inf_le_left.trans inf_le_left
  apply coeff_eq V 𝓛 s hs i hWi
  have h1 := tr_spec_le V 𝓛 s hs i j (W := V i ⊓ V j ⊓ V k)
    (le_inf (inf_le_left.trans inf_le_left) (inf_le_left.trans inf_le_right))
  have h2 := tr_spec_le V 𝓛 s hs j k (W := V i ⊓ V j ⊓ V k) (le_inf (inf_le_left.trans inf_le_right) inf_le_right)
  have h3 := tr_spec_le V 𝓛 s hs i k (W := V i ⊓ V j ⊓ V k) (le_inf (inf_le_left.trans inf_le_left) inf_le_right)
  rw [mul_comm, ← smul_smul]
  erw [h1, h2]
  exact h3.symm

theorem exists_unitCocycle_of_frames' (hs : ∀ i, IsFrameOn (s i) (V i)) :
    ∃ g : UnitCocycle V, ∀ i j,
      g.u i j • 𝓛.presheaf.map (homOfLE (inf_le_left : V i ⊓ V j ≤ V i)).op (s i) =
        𝓛.presheaf.map (homOfLE (inf_le_right : V i ⊓ V j ≤ V j)).op (s j) :=
  ⟨{ u := tr V 𝓛 s hs, refl := tr_refl V 𝓛 s hs, cocycle := tr_cocycle V 𝓛 s hs }, tr_spec V 𝓛 s hs⟩

end FramesCocycle

theorem isFrameOn_cast {X : Scheme.{u}} {𝓛 : X.Modules} {V V' : X.Opens} (e : V' = V) (s : Γ(𝓛, V))
    (hs : IsFrameOn s V) : IsFrameOn (𝓛.presheaf.map (eqToHom e).op s) V' := by
  subst e
  rw [eqToHom_refl, op_id, 𝓛.presheaf.map_id]
  exact hs

end AlgebraicGeometry.LimitPic

end

open AlgebraicGeometry.LimitPic _root_.AlgebraicGeometry.Scheme.Modules in
theorem solution
    {ι : Type u} [Preorder ι] [Nonempty ι] [IsDirected ι (· ≤ ·)]
    {G : ι → Type u} [∀ i, CommRing (G i)] (φ : ∀ i j : ι, i ≤ j → G i →+* G j)
    [DirectedSystem G fun i j h => ⇑(φ i j h)]
    {R : Type u} [CommRing R] (g : ∀ i, G i →+* R)
    (hR : IsDirectLimit (fun i j h => ⇑(φ i j h)) fun i => ⇑(g i))
    (i : ι) {X : Scheme.{u}} (fX : X ⟶ Spec (CommRingCat.of (G i))) [QuasiCompact fX] [QuasiSeparated fX]
    (𝓛 : (Limits.pullback fX (Spec.map (CommRingCat.ofHom (g i)))).Modules) (h𝓛 : Scheme.Modules.IsInvertible 𝓛) :
    ∃ (j : ι) (hij : i ≤ j) (𝓛j : (Limits.pullback fX (Spec.map (CommRingCat.ofHom (φ i j hij)))).Modules),
      Scheme.Modules.IsInvertible 𝓛j ∧
      ∀ cX : Limits.pullback fX (Spec.map (CommRingCat.ofHom (g i))) ⟶
          Limits.pullback fX (Spec.map (CommRingCat.ofHom (φ i j hij))),
        cX ≫ Limits.pullback.fst fX (Spec.map (CommRingCat.ofHom (φ i j hij))) =
          Limits.pullback.fst fX (Spec.map (CommRingCat.ofHom (g i))) →
        cX ≫ Limits.pullback.snd fX (Spec.map (CommRingCat.ofHom (φ i j hij))) =
          Limits.pullback.snd fX (Spec.map (CommRingCat.ofHom (g i))) ≫ Spec.map (CommRingCat.ofHom (g j)) →
        Nonempty ((Scheme.Modules.pullback cX).obj 𝓛j ≅ 𝓛) := by
  classical

  have hcompat : ∀ (a b : ι) (h : a ≤ b), (g b).comp (φ a b h) = g a := fun a b h =>
    RingHom.ext fun x => hR.compatibility a b h x
  have hφφ : ∀ (a b c : ι) (hab : a ≤ b) (hbc : b ≤ c), (φ b c hbc).comp (φ a b hab) = φ a c (hab.trans hbc) :=
    fun a b c hab hbc => RingHom.ext fun x => DirectedSystem.map_map' (f := φ) hab hbc x
  have hSpec : ∀ (a b : ι) (h : a ≤ b),
      Spec.map (CommRingCat.ofHom (g b)) ≫ Spec.map (CommRingCat.ofHom (φ a b h)) = Spec.map (CommRingCat.ofHom (g a)) :=
    fun a b h => by rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hcompat]
  have hSpecφ : ∀ (a b c : ι) (hab : a ≤ b) (hbc : b ≤ c),
      Spec.map (CommRingCat.ofHom (φ b c hbc)) ≫ Spec.map (CommRingCat.ofHom (φ a b hab)) =
        Spec.map (CommRingCat.ofHom (φ a c (hab.trans hbc))) :=
    fun a b c hab hbc => by rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hφφ]

  obtain ⟨j₀, hij₀, n, W, hW, HW⟩ :=
    AlgebraicGeometry.Scheme.Modules.IsInvertible.exists_isAffineOpen_isFrameOn_preimage_of_isDirectLimit
      φ g hR i fX 𝓛 h𝓛

  let XR := Limits.pullback fX (Spec.map (CommRingCat.ofHom (g i)))
  let prR := Limits.pullback.fst fX (Spec.map (CommRingCat.ofHom (g i)))
  let sndR := Limits.pullback.snd fX (Spec.map (CommRingCat.ofHom (g i)))
  let X₀ := Limits.pullback fX (Spec.map (CommRingCat.ofHom (φ i j₀ hij₀)))
  let pr₀ := Limits.pullback.fst fX (Spec.map (CommRingCat.ofHom (φ i j₀ hij₀)))
  let f₀ : X₀ ⟶ Spec (CommRingCat.of (G j₀)) := Limits.pullback.snd fX (Spec.map (CommRingCat.ofHom (φ i j₀ hij₀)))

  let c₀ : XR ⟶ X₀ := Limits.pullback.lift prR (sndR ≫ Spec.map (CommRingCat.ofHom (g j₀)))
    (by rw [Category.assoc, hSpec, Limits.pullback.condition])
  have hc₀₁ : c₀ ≫ pr₀ = prR := Limits.pullback.lift_fst _ _ _
  have hc₀₂ : c₀ ≫ f₀ = sndR ≫ Spec.map (CommRingCat.ofHom (g j₀)) := Limits.pullback.lift_snd _ _ _
  obtain ⟨hcov₀, s, hs⟩ := HW c₀ hc₀₁ hc₀₂

  haveI : QuasiCompact f₀ := inferInstance
  haveI : QuasiSeparated f₀ := inferInstance
  let X'R := Limits.pullback f₀ (Spec.map (CommRingCat.ofHom (g j₀)))
  let pr'R := Limits.pullback.fst f₀ (Spec.map (CommRingCat.ofHom (g j₀)))
  let snd'R := Limits.pullback.snd f₀ (Spec.map (CommRingCat.ofHom (g j₀)))
  let eh : X'R ⟶ XR := Limits.pullback.lift (pr'R ≫ pr₀) snd'R (by
    rw [Category.assoc, Limits.pullback.condition, ← Category.assoc, Limits.pullback.condition, Category.assoc, hSpec])
  let ei : XR ⟶ X'R := Limits.pullback.lift c₀ sndR hc₀₂
  have eh₁ : eh ≫ prR = pr'R ≫ pr₀ := Limits.pullback.lift_fst _ _ _
  have eh₂ : eh ≫ sndR = snd'R := Limits.pullback.lift_snd _ _ _
  have ei₁ : ei ≫ pr'R = c₀ := Limits.pullback.lift_fst _ _ _
  have ei₂ : ei ≫ snd'R = sndR := Limits.pullback.lift_snd _ _ _
  have heh_c₀ : eh ≫ c₀ = pr'R := by
    apply Limits.pullback.hom_ext
    · rw [Category.assoc, hc₀₁, eh₁]
    · rw [Category.assoc, hc₀₂, ← Category.assoc, eh₂, Limits.pullback.condition]
  let e : X'R ≅ XR :=
    { hom := eh, inv := ei
      hom_inv_id := by
        apply Limits.pullback.hom_ext
        · rw [Category.assoc, ei₁, heh_c₀, Category.id_comp]
        · rw [Category.assoc, ei₂, eh₂, Category.id_comp]
      inv_hom_id := by
        apply Limits.pullback.hom_ext
        · rw [Category.assoc, eh₁, ← Category.assoc, ei₁, hc₀₁, Category.id_comp]
        · rw [Category.assoc, eh₂, ei₂, Category.id_comp] }

  let 𝓛' : X'R.Modules := (Scheme.Modules.pullback e.hom).obj 𝓛
  have h𝓛' : IsInvertible 𝓛' := h𝓛.pullback e.hom
  have hO : ∀ k, pr'R ⁻¹ᵁ W k = e.hom ⁻¹ᵁ (c₀ ⁻¹ᵁ W k) := fun k => by
    rw [← Scheme.Hom.comp_preimage]; exact congrArg (· ⁻¹ᵁ W k) heh_c₀.symm
  let s' : ∀ k, Γ(𝓛', pr'R ⁻¹ᵁ W k) := fun k =>
    𝓛'.presheaf.map (eqToHom (hO k)).op (pullbackLocalSection e.hom (s k))
  have hs' : ∀ k, IsFrameOn (s' k) (pr'R ⁻¹ᵁ W k) := fun k =>
    isFrameOn_cast (hO k) _ ((hs k).pullbackLocalSection e.hom)

  obtain ⟨gc, hgc⟩ := exists_unitCocycle_of_frames' (fun k => pr'R ⁻¹ᵁ W k) 𝓛' s' hs'
  have hW' : ∀ k, IsCompact ((W k : X₀.Opens) : Set X₀) := fun k => (hW k).isCompact
  have hcov' : (⨆ k, pr'R ⁻¹ᵁ W k) = ⊤ := by
    rw [show (fun k => pr'R ⁻¹ᵁ W k) = fun k => e.hom ⁻¹ᵁ (c₀ ⁻¹ᵁ W k) from funext hO,
      ← Scheme.Hom.preimage_iSup, hcov₀, Scheme.Hom.preimage_top]
  obtain ⟨j, hj₀j, c, hcovj, Hc⟩ :=
    AlgebraicGeometry.Scheme.Modules.UnitCocycle.exists_comap_eq_of_isDirectLimit φ g hR j₀ f₀ W hW' hcov' gc

  let X'j := Limits.pullback f₀ (Spec.map (CommRingCat.ofHom (φ j₀ j hj₀j)))
  let pr'j := Limits.pullback.fst f₀ (Spec.map (CommRingCat.ofHom (φ j₀ j hj₀j)))
  let snd'j := Limits.pullback.snd f₀ (Spec.map (CommRingCat.ofHom (φ j₀ j hj₀j)))
  let cX' : X'R ⟶ X'j := Limits.pullback.lift pr'R (snd'R ≫ Spec.map (CommRingCat.ofHom (g j)))
    (by rw [Category.assoc, hSpec, Limits.pullback.condition])
  have hcX'₁ : cX' ≫ pr'j = pr'R := Limits.pullback.lift_fst _ _ _
  have hcX'₂ : cX' ≫ snd'j = snd'R ≫ Spec.map (CommRingCat.ofHom (g j)) := Limits.pullback.lift_snd _ _ _
  have hV : ∀ k, cX' ⁻¹ᵁ (pr'j ⁻¹ᵁ W k) = pr'R ⁻¹ᵁ W k := fun k => by
    rw [← Scheme.Hom.comp_preimage]; exact congrArg (· ⁻¹ᵁ W k) hcX'₁
  let 𝓛'j : X'j.Modules := glueOfCocycle c
  have h𝓛'j : IsInvertible 𝓛'j := AlgebraicGeometry.Scheme.Modules.isInvertible_glueOfCocycle hcovj c
  obtain ⟨iso₁⟩ : Nonempty ((Scheme.Modules.pullback cX').obj 𝓛'j ≅ 𝓛') := by
    refine nonempty_pullback_glueOfCocycle_iso' cX' hcovj c (fun k => pr'R ⁻¹ᵁ W k) hV 𝓛' s' hs' ?_
    intro a b hab
    rw [← hgc a b]
    congr 1
    exact Hc cX' hcX'₁ hcX'₂ a b _

  let Xj := Limits.pullback fX (Spec.map (CommRingCat.ofHom (φ i j (hij₀.trans hj₀j))))
  let prj := Limits.pullback.fst fX (Spec.map (CommRingCat.ofHom (φ i j (hij₀.trans hj₀j))))
  let sndj := Limits.pullback.snd fX (Spec.map (CommRingCat.ofHom (φ i j (hij₀.trans hj₀j))))

  let d : Xj ⟶ X₀ := Limits.pullback.lift prj (sndj ≫ Spec.map (CommRingCat.ofHom (φ j₀ j hj₀j)))
    (by rw [Category.assoc, hSpecφ, Limits.pullback.condition])
  have hd₁ : d ≫ pr₀ = prj := Limits.pullback.lift_fst _ _ _
  have hd₂ : d ≫ f₀ = sndj ≫ Spec.map (CommRingCat.ofHom (φ j₀ j hj₀j)) := Limits.pullback.lift_snd _ _ _
  let ejh : X'j ⟶ Xj := Limits.pullback.lift (pr'j ≫ pr₀) snd'j (by
    rw [Category.assoc, Limits.pullback.condition, ← Category.assoc, Limits.pullback.condition, Category.assoc, hSpecφ])
  let eji : Xj ⟶ X'j := Limits.pullback.lift d sndj hd₂
  have ejh₁ : ejh ≫ prj = pr'j ≫ pr₀ := Limits.pullback.lift_fst _ _ _
  have ejh₂ : ejh ≫ sndj = snd'j := Limits.pullback.lift_snd _ _ _
  have eji₁ : eji ≫ pr'j = d := Limits.pullback.lift_fst _ _ _
  have eji₂ : eji ≫ snd'j = sndj := Limits.pullback.lift_snd _ _ _
  have hejh_d : ejh ≫ d = pr'j := by
    apply Limits.pullback.hom_ext
    · rw [Category.assoc, hd₁, ejh₁]
    · rw [Category.assoc, hd₂, ← Category.assoc, ejh₂, Limits.pullback.condition]
  let ej : X'j ≅ Xj :=
    { hom := ejh, inv := eji
      hom_inv_id := by
        apply Limits.pullback.hom_ext
        · rw [Category.assoc, eji₁, hejh_d, Category.id_comp]
        · rw [Category.assoc, eji₂, ejh₂, Category.id_comp]
      inv_hom_id := by
        apply Limits.pullback.hom_ext
        · rw [Category.assoc, ejh₁, ← Category.assoc, eji₁, hd₁, Category.id_comp]
        · rw [Category.assoc, ejh₂, eji₂, Category.id_comp] }
  let 𝓛j : Xj.Modules := (Scheme.Modules.pullback ej.inv).obj 𝓛'j
  refine ⟨j, hij₀.trans hj₀j, 𝓛j, h𝓛'j.pullback ej.inv, fun cX h1 h2 => ?_⟩

  haveI : Mono ej.hom := (Iso.isIso_hom ej).mono_of_iso
  have hkey : cX ≫ ej.inv = e.inv ≫ cX' := by
    rw [← cancel_mono ej.hom, Category.assoc, ej.inv_hom_id, Category.comp_id, Category.assoc]
    apply Limits.pullback.hom_ext
    · rw [h1, Category.assoc, Category.assoc, ejh₁, ← Category.assoc cX', hcX'₁]
      change prR = e.inv ≫ pr'R ≫ pr₀
      rw [← eh₁, ← Category.assoc, e.inv_hom_id, Category.id_comp]
    · rw [h2, Category.assoc, Category.assoc, ejh₂, hcX'₂]
      change sndR ≫ _ = e.inv ≫ snd'R ≫ _
      rw [← eh₂, ← Category.assoc, ← Category.assoc, e.inv_hom_id, Category.id_comp]
  refine ⟨(Scheme.Modules.pullbackComp cX ej.inv).app 𝓛'j ≪≫ (Scheme.Modules.pullbackCongr hkey).app 𝓛'j ≪≫
    ((Scheme.Modules.pullbackComp e.inv cX').app 𝓛'j).symm ≪≫ (Scheme.Modules.pullback e.inv).mapIso iso₁ ≪≫
    (Scheme.Modules.pullbackComp e.inv e.hom).app 𝓛 ≪≫ (Scheme.Modules.pullbackCongr e.inv_hom_id).app 𝓛 ≪≫
    (Scheme.Modules.pullbackId XR).app 𝓛⟩
end S_AlgebraicGeometry_Scheme_Modules_exists_isInvertible_nonempty_pullback_iso_of_isInvertible_of_isDirectLimit
end FermatProofs
end
section
attribute [-instance] PresheafOfModules.instMonoidalClosed PresheafOfModules.InternalHom.instModuleCarrierObjOppositeCommRingCatSubtypePiFamilyMemAddSubgroupNaturalFamilies PresheafOfModules.InternalHom.instModuleCarrierObjOppositeRingCatCompCommRingCatForget₂RingHomCarrierCarrierAbPresheaf PresheafOfModules.InternalHom.instSMulCarrierObjOppositeCommRingCatSubtypePiFamilyMemAddSubgroupNaturalFamilies AlgebraicGeometry.Scheme.PresheafOfModules.symmetricCategory SheafOfModules.instFaithfulRingSheafPModToPMod SheafOfModules.symmetricCategory AlgebraicGeometry.Scheme.PresheafOfModules.monoidalCategory AlgebraicGeometry.Scheme.PresheafOfModules.monoidalClosed SheafOfModules.instFullRingSheafPModToPMod SheafOfModules.monoidalCategory AlgebraicGeometry.Scheme.Modules.symmetricCategory SheafOfModules.monoidalClosed SheafOfModules.instIsLocalizationPModRingSheafSheafifyFunctorPresheafW SheafOfModules.sheafifyFunctor_monoidal AlgebraicGeometry.Scheme.Modules.monoidalClosed AlgebraicGeometry.instMonoidalPresheafOfModulesModulesSheafify AlgebraicGeometry.Scheme.Modules.monoidalCategory AlgebraicGeometry.Scheme.Modules.GlueOfCocycle.instSMulCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensSubtypeForallMinMemAddSubgroupFamilies AlgebraicGeometry.Scheme.Modules.GlueOfCocycle.instModulePreGlue AlgebraicGeometry.Scheme.Modules.GlueOfCocycle.instModuleCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensSubtypeForallMinMemAddSubgroupFamilies SheafOfModules.isIso_ihomModelToIhom PresheafOfModules.PullbackMonoidal.pullback_monoidal PresheafOfModules.PullbackMonoidal.isIso_δ PresheafOfModules.pushforward_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_η PresheafOfModules.free_monoidal PresheafOfModules.restrictScalars_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_pullback_oplax_tensorator PresheafOfModules.pullback_oplaxMonoidal PresheafOfModules.PullbackMonoidal.instPreservesColimitsOfSizeCompOppositeCommRingCatRingCatForget₂RingHomCarrierCarrierPb PresheafOfModules.pullback_monoidal' AlgebraicGeometry.Scheme.Modules.preservesBinaryProducts_opensMap AlgebraicGeometry.Scheme.Modules.pullback_monoidal AlgebraicGeometry.Scheme.Modules.sheafify_isLocalization' AlgebraicGeometry.Scheme.Modules.preservesTerminal_opensMap AlgebraicGeometry.Scheme.Modules.pullback₀_monoidal AlgebraicGeometry.Scheme.Modules.preservesFiniteProducts_opensMap AlgebraicGeometry.Scheme.Modules.instLiftingPresheafOfModulesSheafifyPresheafWOpensCarrierCarrierCommRingCatGrothendieckTopologyObjFunctorOppositeIsSheafSheafCompPullback₀Pullback TwoChartCech.Sections.M0_moduleA
attribute [-instance] TwoChartCech.Sections.M1_module TwoChartCech.Cover.A01_algebra TwoChartCech.Cover.A0_algebra TwoChartCech.Cover.A1_commRing TwoChartCech.Cover.A1_algebra TwoChartCech.Sections.M01_module TwoChartCech.Sections.M0_addCommGroup TwoChartCech.Sections.M0_tower TwoChartCech.Sections.M01_addCommGroup TwoChartCech.Cover.A0_commRing TwoChartCech.Sections.M1_tower TwoChartCech.Sections.M01_moduleA TwoChartCech.Sections.M0_module TwoChartCech.Sections.M1_moduleA TwoChartCech.Sections.M1_addCommGroup TwoChartCech.Cover.A01_commRing TwoChartCech.Sections.M01_tower CoherentBaseChange.TwoTermComplex.C0_module CoherentBaseChange.TwoTermComplex.C0_addCommGroup CoherentBaseChange.TwoTermComplex.C1_module CoherentBaseChange.TwoTermComplex.C1_addCommGroup CoherentBaseChange.TwoTermComplex.C0_free CoherentBaseChange.TwoTermComplex.C1_finite CoherentBaseChange.TwoTermComplex.C0_finite CoherentBaseChange.TwoTermComplex.C1_free
attribute [-simp] AlgebraicGeometry.Scheme.Modules.tensorSections_zero_right AlgebraicGeometry.Scheme.Modules.map_unitSection AlgebraicGeometry.Scheme.Modules.tensorSectionsBilin_apply AlgebraicGeometry.Scheme.Modules.tensorPowSection_zero AlgebraicGeometry.Scheme.Modules.tensorSections_zero_left PresheafOfModules.InternalHom.presheaf_map_apply PresheafOfModules.InternalHom.curryFamily_app PresheafOfModules.InternalHom.add_app PresheafOfModules.InternalHom.smul_app PresheafOfModules.InternalHom.zero_app PresheafOfModules.ihomObj_map_val PresheafOfModules.ihomFunctor_map PresheafOfModules.InternalHom.restrict_app PresheafOfModules.InternalHom.postcomp_app PresheafOfModules.InternalHom.neg_app PresheafOfModules.curry'_app_val PresheafOfModules.InternalHom.presheaf_obj PresheafOfModules.ihomFunctor_obj PresheafOfModules.ihomObj_obj PresheafOfModules.InternalHom.sub_app PresheafOfModules.ihomMap_app_val SheafOfModules.tensorUnit_eq AlgebraicGeometry.Scheme.Modules.tensorUnit_eq AlgebraicGeometry.Scheme.Modules.tensorPow_zero AlgebraicGeometry.Scheme.Modules.tensorPow_succ AlgebraicGeometry.Scheme.Modules.glueComponent_glueMk AlgebraicGeometry.Scheme.Modules.UnitCocycle.mk.injEq AlgebraicGeometry.Scheme.Modules.UnitCocycle.mk.sizeOf_spec AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_neg AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_zero AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_sub AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_add PresheafOfModules.InternalHom.IsSheafAux.appAt_toPresheafHom SheafOfModules.ihomSectionsEquivFamily_unit AlgebraicGeometry.Scheme.Modules.restrictHomEquivFamily_apply SheafOfModules.ihomEval_unit_app AlgebraicGeometry.Scheme.Modules.ihomEval_zero_right AlgebraicGeometry.Scheme.Modules.ihomEval_zero_left AlgebraicGeometry.Scheme.Modules.homOfFamily_app_apply SheafOfModules.unit_ihomSectionsEquivFamily
attribute [-simp] AlgebraicGeometry.Scheme.Modules.familyOfHom_app AlgebraicGeometry.Scheme.Modules.restrictUnitIso_hom_app_apply AlgebraicGeometry.Scheme.Modules.restrictUnitIso_inv_app_apply AlgebraicGeometry.Scheme.Modules.restrictHomOfFamily_app_apply AlgebraicGeometry.Scheme.Modules.restrictHomEquivFamily_symm_apply PresheafOfModules.freeεIso_hom_app PresheafOfModules.freeμIso_hom_app AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.sizeOf_spec AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U1 AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U0 TwoChartCech.Sections.mk.injEq TwoChartCech.Cover.mk.injEq TwoChartCech.GrothendieckComplex.mk.injEq TwoChartCech.Sections.mk.sizeOf_spec TwoChartCech.Cover.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r0_apply TwoChartCech.GrothendieckComplex.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r1_apply CoherentBaseChange.TwoTermComplex.mk.sizeOf_spec CoherentBaseChange.TwoTermComplex.mk.injEq

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

universe u

theorem AlgebraicGeometry.Scheme.Modules.exists_isInvertible_nonempty_pullback_iso_of_isInvertible_of_isDirectLimit
    {ι : Type u} [Preorder ι] [Nonempty ι] [IsDirected ι (· ≤ ·)]
    {G : ι → Type u} [∀ i, CommRing (G i)] (φ : ∀ i j : ι, i ≤ j → G i →+* G j)
    [DirectedSystem G fun i j h => ⇑(φ i j h)]
    {R : Type u} [CommRing R] (g : ∀ i, G i →+* R)
    (hR : IsDirectLimit (fun i j h => ⇑(φ i j h)) fun i => ⇑(g i))
    (i : ι) {X : Scheme.{u}} (fX : X ⟶ Spec (CommRingCat.of (G i))) [QuasiCompact fX] [QuasiSeparated fX]
    (𝓛 : (Limits.pullback fX (Spec.map (CommRingCat.ofHom (g i)))).Modules) (h𝓛 : Scheme.Modules.IsInvertible 𝓛) :
    ∃ (j : ι) (hij : i ≤ j) (𝓛j : (Limits.pullback fX (Spec.map (CommRingCat.ofHom (φ i j hij)))).Modules),
      Scheme.Modules.IsInvertible 𝓛j ∧
      ∀ cX : Limits.pullback fX (Spec.map (CommRingCat.ofHom (g i))) ⟶
          Limits.pullback fX (Spec.map (CommRingCat.ofHom (φ i j hij))),
        cX ≫ Limits.pullback.fst fX (Spec.map (CommRingCat.ofHom (φ i j hij))) =
          Limits.pullback.fst fX (Spec.map (CommRingCat.ofHom (g i))) →
        cX ≫ Limits.pullback.snd fX (Spec.map (CommRingCat.ofHom (φ i j hij))) =
          Limits.pullback.snd fX (Spec.map (CommRingCat.ofHom (g i))) ≫ Spec.map (CommRingCat.ofHom (g j)) →
        Nonempty ((Scheme.Modules.pullback cX).obj 𝓛j ≅ 𝓛) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_exists_isInvertible_nonempty_pullback_iso_of_isInvertible_of_isDirectLimit.solution
end
