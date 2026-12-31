import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.RelativePicard.Functor
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheavesOfModules.SectionZeroScheme
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_eq_one_of_forall_smul_eq

set_option autoImplicit false

universe u

p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry"

theorem solution
    {T : Scheme.{u}} {N : T.Modules} (hN : Scheme.Modules.IsInvertible N) (v : Γ(T, ⊤))
    (h : ∀ (U : T.Opens) (s : Γ(N, U)), T.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op v • s = s) :
    v = 1 := by
  classical

  have loc : ∀ x : T, ∃ U : T.Opens, x ∈ U ∧ T.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op v = 1 := by
    intro x
    obtain ⟨U, hxU, -, ⟨τ⟩⟩ := hN.exists_restrict_iso (V := ⊤) (x := x) trivial
    refine ⟨U.1, hxU, ?_⟩

    let W : T.Opens := U.1.ι ''ᵁ ⊤
    let v' : Γ(T, W) := T.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op v

    let one' : Γ(𝟙_ (U.1 : Scheme.{u}).Modules, ⊤) := Scheme.Modules.toUnitSection ⊤ 1
    let m : Γ(N.restrict U.1.ι, ⊤) := τ.inv.app ⊤ one'
    have hm : τ.hom.app ⊤ m = one' := by
      change (τ.inv.app ⊤ ≫ τ.hom.app ⊤) one' = one'
      rw [← Scheme.Modules.Hom.comp_app, τ.inv_hom_id, Scheme.Modules.Hom.id_app]
      rfl

    let r : Γ(U.1, ⊤) := (U.1.ι.appIso ⊤).hom v'
    have hr : (U.1.ι.appIso ⊤).inv r = v' := by
      change ((U.1.ι.appIso ⊤).hom ≫ (U.1.ι.appIso ⊤).inv) v' = v'
      rw [Iso.hom_inv_id]; rfl
    have h1 : r • m = m := by
      have h0 : v' • (show Γ(N, W) from m) = (show Γ(N, W) from m) := h W m
      rw [← hr] at h0
      exact h0

    have h2 : r • one' = one' := by
      rw [← hm, ← Scheme.Modules.Hom.app_smul, h1]
    have hr1 : r = 1 := by
      have := congrArg (Scheme.Modules.ofUnitSection ⊤) h2
      rw [Scheme.Modules.ofUnitSection_smul] at this
      simpa [one', Scheme.Modules.ofUnitSection_toUnitSection] using this

    have hv' : v' = 1 := by rw [← hr, hr1, map_one]
    have hWU : W = U.1 := U.1.ι_image_top
    have : T.presheaf.map (homOfLE (le_top : U.1 ≤ ⊤)).op v =
        T.presheaf.map (eqToHom hWU.symm).op v' := by
      change _ = (T.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op ≫ T.presheaf.map (eqToHom hWU.symm).op) v
      rw [← Functor.map_comp, ← op_comp,
        show eqToHom hWU.symm ≫ homOfLE (le_top : W ≤ ⊤) = homOfLE (le_top : U.1 ≤ ⊤) from Subsingleton.elim _ _]
    rw [this, hv', map_one]

  choose U hU hU1 using loc
  refine T.sheaf.eq_of_locally_eq' U ⊤ (fun x => homOfLE le_top) (fun x _ => TopologicalSpace.Opens.mem_iSup.mpr ⟨x, hU x⟩) v 1 ?_
  intro x
  rw [map_one]
  exact hU1 x
end S_AlgebraicGeometry_Scheme_Modules_IsInvertible_eq_one_of_forall_smul_eq
end FermatProofs
end
section
attribute [-instance] AlgebraicGeometry.Scheme.PresheafOfModules.symmetricCategory SheafOfModules.instFaithfulRingSheafPModToPMod SheafOfModules.symmetricCategory AlgebraicGeometry.Scheme.PresheafOfModules.monoidalCategory AlgebraicGeometry.Scheme.PresheafOfModules.monoidalClosed SheafOfModules.instFullRingSheafPModToPMod SheafOfModules.monoidalCategory AlgebraicGeometry.Scheme.Modules.symmetricCategory SheafOfModules.monoidalClosed SheafOfModules.instIsLocalizationPModRingSheafSheafifyFunctorPresheafW SheafOfModules.sheafifyFunctor_monoidal AlgebraicGeometry.Scheme.Modules.monoidalClosed AlgebraicGeometry.instMonoidalPresheafOfModulesModulesSheafify AlgebraicGeometry.Scheme.Modules.monoidalCategory PresheafOfModules.instMonoidalClosed PresheafOfModules.InternalHom.instModuleCarrierObjOppositeCommRingCatSubtypePiFamilyMemAddSubgroupNaturalFamilies PresheafOfModules.InternalHom.instModuleCarrierObjOppositeRingCatCompCommRingCatForget₂RingHomCarrierCarrierAbPresheaf PresheafOfModules.InternalHom.instSMulCarrierObjOppositeCommRingCatSubtypePiFamilyMemAddSubgroupNaturalFamilies
attribute [-simp] AlgebraicGeometry.Scheme.Modules.toUnitSection_ofUnitSection AlgebraicGeometry.Scheme.Modules.pullbackSection_def AlgebraicGeometry.Scheme.Modules.ofUnitSection_toUnitSection SheafOfModules.tensorUnit_eq AlgebraicGeometry.Scheme.Modules.tensorUnit_eq PresheafOfModules.InternalHom.presheaf_map_apply PresheafOfModules.InternalHom.curryFamily_app PresheafOfModules.InternalHom.add_app PresheafOfModules.InternalHom.smul_app PresheafOfModules.InternalHom.zero_app PresheafOfModules.ihomObj_map_val PresheafOfModules.ihomFunctor_map PresheafOfModules.InternalHom.restrict_app PresheafOfModules.InternalHom.postcomp_app PresheafOfModules.InternalHom.neg_app PresheafOfModules.curry'_app_val PresheafOfModules.InternalHom.presheaf_obj PresheafOfModules.ihomFunctor_obj PresheafOfModules.ihomObj_obj PresheafOfModules.InternalHom.sub_app PresheafOfModules.ihomMap_app_val AlgebraicGeometry.RelEffCartierDiv.toRelEffDivisor_ofRelEffDivisor AlgebraicGeometry.RelEffCartierDiv.toRelEffDivisor_I AlgebraicGeometry.mapOnProdOver_fst_assoc AlgebraicGeometry.RelEffCartierDiv.mk.sizeOf_spec AlgebraicGeometry.RelEffCartierDiv.mk.injEq AlgebraicGeometry.mapOnProdOver_snd AlgebraicGeometry.mapOnProdOver_fst AlgebraicGeometry.mapOnProdOver_snd_assoc AlgebraicGeometry.mapOnProdOver_id AlgebraicCurve.RelEffDivisor.mk.sizeOf_spec AlgebraicCurve.mapOnProd_fst AlgebraicCurve.mapOnProd_fst_assoc AlgebraicCurve.mapOnProd_snd AlgebraicCurve.UnivDivisorPack.mk.injEq AlgebraicCurve.RelEffDivisor.mk.injEq AlgebraicCurve.UnivDivisorPack.mk.sizeOf_spec AlgebraicCurve.mapOnProd_snd_assoc

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem AlgebraicGeometry.Scheme.Modules.IsInvertible.eq_one_of_forall_smul_eq
    {T : Scheme.{u}} {N : T.Modules} (hN : Scheme.Modules.IsInvertible N) (v : Γ(T, ⊤))
    (h : ∀ (U : T.Opens) (s : Γ(N, U)), T.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op v • s = s) :
    v = 1 := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_eq_one_of_forall_smul_eq.solution
end
