import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.RingTheory.Localization.Away.Basic
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ModulePresheaf.Constructions
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ProjectiveSpace.StandardCover
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ModulePresheaf.LerayBicomplex
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Leray.ZerothDirectImageHom
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Leray.ChowDirectImageCoherent
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Leray.ChowDirectImageQuasicoherent
import Mathlib.RingTheory.Noetherian.Basic
section
namespace FermatProofs.S_AlgebraicGeometry_OModulePresheaf_isCoherent_coker

set_option maxHeartbeats 6400000
set_option synthInstance.maxHeartbeats 1600000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option autoImplicit false

p2m_open "AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_OModulePresheaf_isCoherent_coker.AlgebraicGeometry CategoryTheory TopologicalSpace Opposite"

noncomputable section

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "Spec Scheme OModulePresheaf.coker OModulePresheaf.imCokerSES OModulePresheaf.Hom OModulePresheaf OModulePresheaf.IsCoherent"
namespace OModulePresheaf
p2m_export "AlgebraicGeometry.OModulePresheaf" "coker imCokerSES Hom IsCoherent"
namespace G4T
p2m_open "AlgebraicGeometry.OModulePresheaf AlgebraicGeometry"

universe u

section PModAlg
variable {R : Type u} [CommRing R] {V : Scheme.{u}} {π : V ⟶ Spec (.of R)}
variable {F G : OModulePresheaf π} (φ : OModulePresheaf.Hom F G)

theorem isCoherent_coker (hG : OModulePresheaf.IsCoherent G) :
    OModulePresheaf.IsCoherent (OModulePresheaf.coker φ) := fun U => by
  haveI := hG U
  exact Module.Finite.of_surjective ((OModulePresheaf.imCokerSES φ).proj.appSections U.1)
    ((OModulePresheaf.imCokerSES φ).surjective U.1)

end PModAlg

end AlgebraicGeometry.OModulePresheaf.G4T

end

universe u

open _root_.AlgebraicGeometry _root_.FermatProofs.S_AlgebraicGeometry_OModulePresheaf_isCoherent_coker.AlgebraicGeometry in
theorem solution {R : Type u} [CommRing R] {V : Scheme.{u}} {π : V ⟶ Spec (.of R)} {F G : OModulePresheaf π} (φ : OModulePresheaf.Hom F G) (hG : G.IsCoherent) : (OModulePresheaf.coker φ).IsCoherent :=
  AlgebraicGeometry.OModulePresheaf.G4T.isCoherent_coker φ hG
end S_AlgebraicGeometry_OModulePresheaf_isCoherent_coker
end FermatProofs
end
section

open AlgebraicGeometry

universe u
theorem AlgebraicGeometry.OModulePresheaf.isCoherent_coker {R : Type u} [CommRing R] {V : Scheme.{u}} {π : V ⟶ Spec (.of R)} {F G : OModulePresheaf π} (φ : OModulePresheaf.Hom F G) (hG : G.IsCoherent) : (OModulePresheaf.coker φ).IsCoherent := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_OModulePresheaf_isCoherent_coker.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_OModulePresheaf_isQuasicoherent_coker

set_option maxHeartbeats 6400000
set_option synthInstance.maxHeartbeats 1600000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option autoImplicit false

p2m_open "AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_OModulePresheaf_isQuasicoherent_coker.AlgebraicGeometry CategoryTheory TopologicalSpace Opposite"

noncomputable section

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "Spec Scheme OModulePresheaf.coker OModulePresheaf.Hom OModulePresheaf OModulePresheaf.IsQuasicoherent"
namespace OModulePresheaf
p2m_export "AlgebraicGeometry.OModulePresheaf" "coker Hom IsQuasicoherent res res_smul mk"
namespace G4T
p2m_open "AlgebraicGeometry.OModulePresheaf AlgebraicGeometry"

universe u

section PModQC
variable {R : Type u} [CommRing R] {V : Scheme.{u}} {π : V ⟶ Spec (.of R)}
variable {F G : OModulePresheaf π} (φ : OModulePresheaf.Hom F G)

theorem isQuasicoherent_coker (hG : OModulePresheaf.IsQuasicoherent G)
    (hF : OModulePresheaf.IsQuasicoherent F) :
    OModulePresheaf.IsQuasicoherent (OModulePresheaf.coker φ) := fun U f => by
  refine ⟨fun x => x.inductionOn' fun x₀ => ?_, fun y => y.inductionOn' fun y₀ hy => ?_⟩
  · obtain ⟨n, y, hy⟩ := (hG U f).1 x₀
    exact ⟨n, Submodule.Quotient.mk y, congrArg Submodule.Quotient.mk hy⟩
  ·

    obtain ⟨z, hz⟩ := (Submodule.Quotient.mk_eq_zero _).mp hy
    obtain ⟨n, w, hw⟩ := (hF U f).1 z
    have h1 : G.res (V.basicOpen_le f) ((f ^ n : Γ(V, U.1)) • y₀ - φ.app U.1 w) = 0 := by
      rw [map_sub, G.res_smul, ← hz, ← φ.app_smul, ← hw]
      exact sub_eq_zero.mpr (show φ.app _ (F.res _ w) = G.res _ (φ.app U.1 w) from
        LinearMap.congr_fun (φ.naturality (V.basicOpen_le f)) w)
    obtain ⟨m, hm⟩ := (hG U f).2 _ h1
    rw [smul_sub, sub_eq_zero, smul_smul, ← pow_add] at hm
    exact ⟨m + n, (Submodule.Quotient.mk_eq_zero _).mpr
      ⟨(f ^ m : Γ(V, U.1)) • w, (φ.app_smul U.1 _ _).trans hm.symm⟩⟩

end PModQC

end AlgebraicGeometry.OModulePresheaf.G4T

end

universe u

open _root_.AlgebraicGeometry _root_.FermatProofs.S_AlgebraicGeometry_OModulePresheaf_isQuasicoherent_coker.AlgebraicGeometry in
theorem solution {R : Type u} [CommRing R] {V : Scheme.{u}} {π : V ⟶ Spec (.of R)} {F G : OModulePresheaf π} (φ : OModulePresheaf.Hom F G) (hG : G.IsQuasicoherent) (hF : F.IsQuasicoherent) : (OModulePresheaf.coker φ).IsQuasicoherent :=
  AlgebraicGeometry.OModulePresheaf.G4T.isQuasicoherent_coker φ hG hF
end S_AlgebraicGeometry_OModulePresheaf_isQuasicoherent_coker
end FermatProofs
end
section

open AlgebraicGeometry

universe u
theorem AlgebraicGeometry.OModulePresheaf.isQuasicoherent_coker {R : Type u} [CommRing R] {V : Scheme.{u}} {π : V ⟶ Spec (.of R)} {F G : OModulePresheaf π} (φ : OModulePresheaf.Hom F G) (hG : G.IsQuasicoherent) (hF : F.IsQuasicoherent) : (OModulePresheaf.coker φ).IsQuasicoherent := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_OModulePresheaf_isQuasicoherent_coker.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_OModulePresheaf_Leray_exists_chowSES
attribute [-instance] ProjSpaceCech.GradedModule.H.module ProjSpaceCech.GradedModule.H.addCommGroup ProjSpaceCech.GradedModule.sec.instAdd ProjSpaceCech.GradedModule.sec.instNeg ProjSpaceCech.GradedModule.addCommGroup₂ ProjSpaceCech.GradedModule.Frac.setoid ProjSpaceCech.GradedModule.modR ProjSpaceCech.GradedModule.sec.instModule ProjSpaceCech.GradedModule.sec.instAddCommGroup ProjSpaceCech.GradedModule.sec.instZero ProjSpaceCech.GradedModule.Presentation.fJ ProjSpaceCech.GradedModule.sec.instSMul ProjSpaceCech.Twist.H.module ProjSpaceCech.Idx.instFintype ProjSpaceCech.Twist.H.addCommGroup ProjSpaceCech.Idx.instDecidableEq ProjSpaceCech.Twist.Mon.instDecidableEq ProjSpaceCech.Twist.cochain.instAddCommGroup ProjSpaceCech.Twist.cochain.instModule
attribute [-simp] ProjSpaceCech.GradedModule.mk.injEq ProjSpaceCech.GradedModule.mk.sizeOf_spec ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec ProjSpaceCech.GradedModule.Presentation.mk.injEq ProjSpaceCech.GradedModule.Frac.mk.injEq ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.shift_toLinearMap ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.mk.injEq

set_option autoImplicit false
set_option maxHeartbeats 6400000
set_option synthInstance.maxHeartbeats 1600000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

noncomputable section

universe u

p2m_open "CategoryTheory AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_OModulePresheaf_Leray_exists_chowSES.AlgebraicGeometry TopologicalSpace Opposite CategoryTheory.Limits"

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "Scheme.Hom.map_appLE map_injective_of_isIntegral IsProper Scheme.Hom isPullback_morphismRestrict Spec IsIntegral Scheme image_morphismRestrict_preimage Scheme.Opens Scheme.Hom.appLE_map Scheme.Opens.ι_image_top morphismRestrict_app' Scheme.ΓSpecIso ProjSpace.stdCoverPullback ChowDatumProj OModulePresheaf OModulePresheaf.unit OModulePresheaf.Leray.relHPresheaf OModulePresheaf.SES"
namespace OModulePresheaf
p2m_export "AlgebraicGeometry.OModulePresheaf" "IsCoherent IsQuasicoherent SupportedIn unit res module obj Leray.relHPresheaf Hom SES zero coker imCokerSES isCoherent_coker isQuasicoherent_coker"
p2m_open "AlgebraicGeometry.OModulePresheaf AlgebraicGeometry"

section General

variable {R : Type u} [CommRing R] {V : Scheme.{u}} {π : V ⟶ Spec (.of R)}

namespace Hom p2m_export "AlgebraicGeometry.OModulePresheaf.Hom" "naturality_apply comp app app_smul naturality" end Hom
namespace Hom
p2m_open_scoped "AlgebraicGeometry.OModulePresheaf.Hom" in

private def _root_.AlgebraicGeometry.OModulePresheaf.Hom.symmOfBijective {F G : OModulePresheaf π} (φ : Hom F G)
    (hφ : ∀ U : V.Opens, Function.Bijective (φ.app U)) : Hom G F where
  app U := ((LinearEquiv.ofBijective (φ.app U) (hφ U)).symm : G.obj U →ₗ[R] F.obj U)
  app_smul U a y := by
    apply (hφ U).1
    show φ.app U ((LinearEquiv.ofBijective (φ.app U) (hφ U)).symm (a • y))
      = φ.app U (a • (LinearEquiv.ofBijective (φ.app U) (hφ U)).symm y)
    rw [φ.app_smul]
    erw [(LinearEquiv.ofBijective (φ.app U) (hφ U)).apply_symm_apply,
      (LinearEquiv.ofBijective (φ.app U) (hφ U)).apply_symm_apply]
  naturality {U U'} h := by
    refine LinearMap.ext fun y => (hφ U).1 ?_
    show φ.app U ((LinearEquiv.ofBijective (φ.app U) (hφ U)).symm (G.res h y))
      = φ.app U (F.res h ((LinearEquiv.ofBijective (φ.app U') (hφ U')).symm y))
    rw [φ.naturality_apply]
    erw [(LinearEquiv.ofBijective (φ.app U) (hφ U)).apply_symm_apply,
      (LinearEquiv.ofBijective (φ.app U') (hφ U')).apply_symm_apply]

end Hom
p2m_export "AlgebraicGeometry.OModulePresheaf" "Hom.symmOfBijective"
namespace Hom
p2m_open_scoped "AlgebraicGeometry.OModulePresheaf.Hom" in
private theorem _root_.AlgebraicGeometry.OModulePresheaf.Hom.symmOfBijective_bijective {F G : OModulePresheaf π} (φ : Hom F G)
    (hφ : ∀ U : V.Opens, Function.Bijective (φ.app U)) (U : V.Opens) :
    Function.Bijective ((φ.symmOfBijective hφ).app U) :=
  (LinearEquiv.ofBijective (φ.app U) (hφ U)).symm.bijective

end Hom
p2m_export "AlgebraicGeometry.OModulePresheaf" "Hom.symmOfBijective_bijective"
variable (π) in

theorem isQuasicoherent_unit : (unit π).IsQuasicoherent := by
  intro U f
  haveI := U.2.isLocalization_basicOpen f
  refine ⟨fun x => ?_, fun y hy => ?_⟩
  ·
    have hcore : ∀ x' : Γ(V, V.basicOpen f), ∃ (n : ℕ) (y : Γ(V, U.1)),
        (V.presheaf.map (homOfLE (V.basicOpen_le f)).op).hom y
          = (V.presheaf.map (homOfLE (V.basicOpen_le f)).op).hom (f ^ n) * x' := fun x' => by
      obtain ⟨⟨y, _, n, rfl⟩, hxy⟩ :=
        IsLocalization.surj (S := Γ(V, V.basicOpen f)) (.powers f) x'
      exact ⟨n, y, hxy.symm.trans (mul_comm _ _)⟩
    exact hcore x
  · have hy' : algebraMap Γ(V, U.1) Γ(V, V.basicOpen f) y = 0 := hy
    obtain ⟨⟨_, n, rfl⟩, hn⟩ := (IsLocalization.map_eq_zero_iff (.powers f) _ _).mp hy'
    exact ⟨n, hn⟩

end General

namespace Leray
p2m_export "AlgebraicGeometry.OModulePresheaf.Leray" "pullOpen relHPresheaf exists_hom_relHPresheaf_zero isCoherent_relHPresheaf_chow isQuasicoherent_relHPresheaf_chow"
p2m_open "AlgebraicGeometry.OModulePresheaf.Leray"

section UnitToPullOpen

variable {R : Type u} [CommRing R] {V' Z : Scheme.{u}}
variable (p : V' ⟶ Z) (πZ : Z ⟶ Spec (.of R))

def unitToPullOpen : Hom (unit πZ) (pullOpen p πZ (⊤ : V'.Opens)) where
  app U :=
    { toFun := fun s => (p.appLE U ((⊤ : V'.Opens) ⊓ (Opens.map p.base).obj U) inf_le_right).hom s
      map_add' := fun s₁ s₂ => map_add _ s₁ s₂
      map_smul' := fun r s => by

        have hcore : ∀ s' : Γ(Z, U),
            (p.appLE U ((⊤ : V'.Opens) ⊓ (Opens.map p.base).obj U) inf_le_right).hom
                ((Z.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom
                  ((πZ.app ⊤).hom ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom r)) * s')
              = (V'.presheaf.map (homOfLE le_top).op).hom
                  (((p ≫ πZ).app ⊤).hom ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom r))
                * (p.appLE U _ inf_le_right).hom s' := fun s' => by
          rw [map_mul, ← CommRingCat.comp_apply, Scheme.Hom.map_appLE]; rfl
        exact hcore s }
  app_smul U a s := by
    have hcore : ∀ s' : Γ(Z, U),
        (p.appLE U ((⊤ : V'.Opens) ⊓ (Opens.map p.base).obj U) inf_le_right).hom (a * s')
          = (p.appLE U _ inf_le_right).hom a * (p.appLE U _ inf_le_right).hom s' :=
      fun s' => map_mul _ a s'
    exact hcore s
  naturality {U U'} h := by
    refine LinearMap.ext fun s => ?_
    show (p.appLE U ((⊤ : V'.Opens) ⊓ (Opens.map p.base).obj U) inf_le_right).hom
        ((Z.presheaf.map (homOfLE h).op).hom s)
      = (V'.presheaf.map
          (homOfLE (inf_le_inf_left _ ((Opens.map p.base).monotone h))).op).hom
          ((p.appLE U' ((⊤ : V'.Opens) ⊓ (Opens.map p.base).obj U') inf_le_right).hom s)
    rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply,
      Scheme.Hom.appLE_map, Scheme.Hom.map_appLE]

theorem unitToPullOpen_app (U : Z.Opens) (s : Γ(Z, U)) :
    (unitToPullOpen p πZ).app U s
      = (p.appLE U ((⊤ : V'.Opens) ⊓ (Opens.map p.base).obj U) inf_le_right).hom s := rfl

end UnitToPullOpen

section Chow

attribute [local instance] MvPolynomial.gradedAlgebra

variable {R : Type u} [CommRing R] {Z : Scheme.{u}}
variable (πZ : Z ⟶ Spec (CommRingCat.of R)) [IsIntegral Z]
variable (D : ChowDatumProj πZ)

theorem chow_restrict_isIso {W : Z.Opens} (hWU : W ≤ D.U) :
    IsIso (D.p ∣_ W) := by
  have heq : (isPullback_morphismRestrict D.p W).flip.isoPullback.hom ≫
      (Limits.pullback.congrHom rfl (Z.homOfLE_ι hWU).symm).hom ≫
      (Limits.pullbackLeftPullbackSndIso D.p D.U.ι (Z.homOfLE hWU)).inv ≫
      Limits.pullback.snd _ _ = D.p ∣_ W := by
    simp only [Limits.pullbackLeftPullbackSndIso_inv_snd_snd, Limits.pullback.congrHom_hom,
      Category.assoc]

    erw [Limits.pullback.lift_snd]
    rw [Category.comp_id, (isPullback_morphismRestrict D.p W).flip.isoPullback_hom_snd]
  exact heq ▸ inferInstance

theorem chow_appLE_bijective_of_le_U {W : Z.Opens} (hWU : W ≤ D.U) :
    Function.Bijective
      (D.p.appLE W ((⊤ : D.V'.Opens) ⊓ (Opens.map D.p.base).obj W) inf_le_right).hom := by
  haveI := chow_restrict_isIso πZ D hWU
  haveI happiso : IsIso ((D.p ∣_ W).app ⊤) := inferInstance
  haveI : IsIso (D.p.appLE W ((⊤ : D.V'.Opens) ⊓ (Opens.map D.p.base).obj W) inf_le_right) := by
    refine (D.p.appLE_congr (image_morphismRestrict_preimage D.p W ⊤).le
        (Scheme.Opens.ι_image_top W)
        (show (D.p ⁻¹ᵁ W).ι ''ᵁ ((D.p ∣_ W) ⁻¹ᵁ ⊤)
            = (⊤ : D.V'.Opens) ⊓ (Opens.map D.p.base).obj W from by
          rw [Opens.map_top, Scheme.Opens.ι_image_top]; exact (top_inf_eq _).symm)
        (fun g => IsIso g)).mp ?_
    exact morphismRestrict_app' D.p W ⊤ ▸ happiso
  exact ConcreteCategory.bijective_of_isIso _

theorem unitToPullOpen_injective_chow (U : Z.Opens) :
    Function.Injective ((unitToPullOpen D.p πZ).app U) := by
  rw [injective_iff_map_eq_zero]
  intro s hs
  have h0 : (D.p.appLE U ((⊤ : D.V'.Opens) ⊓ (Opens.map D.p.base).obj U) inf_le_right).hom s
      = 0 := hs

  have h0W : (D.p.appLE (U ⊓ D.U)
      ((⊤ : D.V'.Opens) ⊓ (Opens.map D.p.base).obj (U ⊓ D.U)) inf_le_right).hom
      ((Z.presheaf.map (homOfLE inf_le_left).op).hom s) = 0 := by
    rw [← CommRingCat.comp_apply, Scheme.Hom.map_appLE,
      ← Scheme.Hom.appLE_map _ inf_le_right (homOfLE (inf_le_inf_left _
        ((Opens.map D.p.base).monotone (inf_le_left : U ⊓ D.U ≤ U)))).op,
      CommRingCat.comp_apply, h0, map_zero]
  have hsW : (Z.presheaf.map (homOfLE (inf_le_left : U ⊓ D.U ≤ U)).op).hom s = 0 :=
    (chow_appLE_bijective_of_le_U πZ D (inf_le_right : U ⊓ D.U ≤ D.U)).1
      (h0W.trans (map_zero _).symm)

  rcases (U : Set Z).eq_empty_or_nonempty with hU | hU
  · obtain rfl : U = ⊥ := SetLike.ext' hU
    exact @Subsingleton.elim _ (inferInstance : Subsingleton Γ(Z, (⊥ : Z.Opens))) s 0
  · haveI : Nonempty (U ⊓ D.U : Z.Opens) :=
      (nonempty_preirreducible_inter U.isOpen D.U.isOpen hU D.open_dense.nonempty).to_subtype
    exact map_injective_of_isIntegral Z (homOfLE inf_le_left) (hsW.trans (map_zero _).symm)

theorem exists_chowSES' [IsNoetherianRing R] [IsProper πZ] :
    ∃ (Q : OModulePresheaf πZ) (S : OModulePresheaf.SES (OModulePresheaf.unit πZ)
          (relHPresheaf D.p πZ (ProjSpace.stdCoverPullback D.ιN) 0) Q),
      Q.IsCoherent ∧ Q.IsQuasicoherent ∧ Q.SupportedIn ⟨(D.U : Set Z)ᶜ, D.U.isOpen.isClosed_compl⟩ := by
  set K' := ProjSpace.stdCoverPullback D.ιN

  obtain ⟨φ, hφ, -⟩ := exists_hom_relHPresheaf_zero D.p πZ K'
  let ψ : Hom (pullOpen D.p πZ (⊤ : D.V'.Opens)) (relHPresheaf D.p πZ K' 0) := φ.symmOfBijective hφ
  have hψ : ∀ U, Function.Bijective (ψ.app U) := φ.symmOfBijective_bijective hφ

  let χ : Hom (unit πZ) (relHPresheaf D.p πZ K' 0) := ψ.comp (unitToPullOpen D.p πZ)
  have hχinj : ∀ U, Function.Injective (χ.app U) := fun U =>
    (hψ U).1.comp (unitToPullOpen_injective_chow πZ D U)
  refine ⟨coker χ,
    { inc := χ
      proj := (imCokerSES χ).proj
      injective := hχinj
      surjective := (imCokerSES χ).surjective
      exact := fun U => (Submodule.ker_mkQ (LinearMap.range (χ.app U))).symm },
    isCoherent_coker χ (isCoherent_relHPresheaf_chow πZ D 0),
    isQuasicoherent_coker χ (isQuasicoherent_relHPresheaf_chow πZ D 0) (isQuasicoherent_unit πZ),
    fun W hW => ?_⟩

  have hWU : (W : Z.Opens) ≤ D.U := fun x hx =>
    not_not.mp fun hc => (Set.ext_iff.mp hW x).mp ⟨hx, hc⟩
  refine Submodule.Quotient.subsingleton_iff.mpr (LinearMap.range_eq_top.mpr ?_)
  exact (hψ W.1).2.comp (chow_appLE_bijective_of_le_U πZ D hWU).2

end Chow

end Leray

end AlgebraicGeometry.OModulePresheaf

open CategoryTheory _root_.AlgebraicGeometry _root_.FermatProofs.S_AlgebraicGeometry_OModulePresheaf_Leray_exists_chowSES.AlgebraicGeometry in
theorem solution {R : Type u} [CommRing R] [IsNoetherianRing R]
    {Z : Scheme.{u}} (πZ : Z ⟶ Spec (.of R)) [IsProper πZ] [IsIntegral Z] (D : ChowDatumProj πZ) :
    ∃ (Q : OModulePresheaf πZ) (S : OModulePresheaf.SES (OModulePresheaf.unit πZ)
          (OModulePresheaf.Leray.relHPresheaf D.p πZ (ProjSpace.stdCoverPullback D.ιN) 0) Q),
      Q.IsCoherent ∧ Q.IsQuasicoherent ∧ Q.SupportedIn ⟨(D.U : Set Z)ᶜ, D.U.isOpen.isClosed_compl⟩ :=
  AlgebraicGeometry.OModulePresheaf.Leray.exists_chowSES' πZ D

end
end S_AlgebraicGeometry_OModulePresheaf_Leray_exists_chowSES
end FermatProofs
end
section
attribute [-instance] AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I ProjSpaceCech.GradedModule.H.module ProjSpaceCech.GradedModule.H.addCommGroup ProjSpaceCech.GradedModule.sec.instAdd ProjSpaceCech.GradedModule.sec.instNeg ProjSpaceCech.GradedModule.addCommGroup₂ ProjSpaceCech.GradedModule.Frac.setoid ProjSpaceCech.GradedModule.modR ProjSpaceCech.GradedModule.sec.instModule ProjSpaceCech.GradedModule.sec.instAddCommGroup ProjSpaceCech.GradedModule.sec.instZero ProjSpaceCech.GradedModule.Presentation.fJ ProjSpaceCech.GradedModule.sec.instSMul ProjSpaceCech.Twist.H.module ProjSpaceCech.Idx.instFintype ProjSpaceCech.Twist.H.addCommGroup ProjSpaceCech.Idx.instDecidableEq ProjSpaceCech.Twist.Mon.instDecidableEq ProjSpaceCech.Twist.cochain.instAddCommGroup ProjSpaceCech.Twist.cochain.instModule
attribute [-simp] AlgebraicGeometry.OModulePresheaf.prod_obj AlgebraicGeometry.OModulePresheaf.restrOpen_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq AlgebraicGeometry.OModulePresheaf.pushforward_obj AlgebraicGeometry.OModulePresheaf.im_obj AlgebraicGeometry.OModulePresheaf.pow_obj AlgebraicGeometry.OModulePresheaf.fstHom_app AlgebraicGeometry.OModulePresheaf.ker_obj AlgebraicGeometry.OModulePresheaf.coker_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U AlgebraicGeometry.OModulePresheaf.sndHom_app DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq ProjSpaceCech.GradedModule.mk.injEq ProjSpaceCech.GradedModule.mk.sizeOf_spec ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec ProjSpaceCech.GradedModule.Presentation.mk.injEq ProjSpaceCech.GradedModule.Frac.mk.injEq ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.shift_toLinearMap ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.mk.injEq

open CategoryTheory AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

universe u
theorem AlgebraicGeometry.OModulePresheaf.Leray.exists_chowSES {R : Type u} [CommRing R] [IsNoetherianRing R]
    {Z : Scheme.{u}} (πZ : Z ⟶ Spec (.of R)) [IsProper πZ] [IsIntegral Z] (D : ChowDatumProj πZ) :
    ∃ (Q : OModulePresheaf πZ) (S : OModulePresheaf.SES (OModulePresheaf.unit πZ)
          (OModulePresheaf.Leray.relHPresheaf D.p πZ (ProjSpace.stdCoverPullback D.ιN) 0) Q),
      Q.IsCoherent ∧ Q.IsQuasicoherent ∧ Q.SupportedIn ⟨(D.U : Set Z)ᶜ, D.U.isOpen.isClosed_compl⟩ := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_OModulePresheaf_Leray_exists_chowSES.solution
end
