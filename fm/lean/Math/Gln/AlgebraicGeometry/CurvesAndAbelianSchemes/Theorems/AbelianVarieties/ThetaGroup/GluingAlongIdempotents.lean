import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.SheavesOfModules.IsomorphismGluing
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ThetaGroups.Action
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ThetaGroups.GroupLaw
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Gluing.OrthogonalIdempotents
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ModulePullback.CompLocalSection
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.SheavesOfModules.OpenImmersionUnit
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.SheavesOfModules.SheafCondition
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_Modules_existsUnique_iso_forall_pullback_mapIso_eq_of_forall_inf_eq_bot
attribute [-simp] AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_neg AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_zero AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_sub AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_add

set_option autoImplicit false

open CategoryTheory Opposite AlgebraicGeometry

universe u v

namespace ClopenIsoGluing

theorem sections_subsingleton_of_isEmpty {Z : Scheme.{u}} (hZ : IsEmpty ↥Z) (P : Z.Modules) (W : Z.Opens)
    (s t : Γ(P, W)) : s = t :=
  TopCat.Sheaf.eq_of_locally_eq' (C := Ab) ⟨P.presheaf, Scheme.Modules.isSheaf P⟩ (fun i : Empty => i.elim) W
    (fun i => i.elim) (fun x _ => (hZ.false x).elim) s t (fun i => i.elim)

theorem modules_hom_eq_of_isEmpty {Z : Scheme.{u}} (hZ : IsEmpty ↥Z) {P Q : Z.Modules} (a b : P ⟶ Q) : a = b :=
  Scheme.Modules.hom_ext a b fun W => by
    ext s
    exact sections_subsingleton_of_isEmpty hZ Q W _ _

theorem pullbackComp_id_trans_pullbackCongr_app {Z Y : Scheme.{u}} (ι' : Z ⟶ Y) (hf : 𝟙 Z ≫ ι' = ι') (K : Y.Modules) :
    (Scheme.Modules.pullbackComp (𝟙 Z) ι').app K ≪≫ (Scheme.Modules.pullbackCongr hf).app K =
      (Scheme.Modules.pullbackId Z).app ((Scheme.Modules.pullback ι').obj K) := by
  apply Iso.ext
  have U := Scheme.Modules.pseudofunctor_right_unitality ι'
  have U' := congrArg (fun α => NatTrans.app α K) U
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.rightUnitor_hom_app, eqToHom_app] at U'

  erw [Category.comp_id] at U'
  rw [← Iso.app_inv, Iso.inv_comp_eq] at U'

  rw [Iso.trans_hom, Iso.app_hom (Scheme.Modules.pullbackId Z), U']
  congr 1

theorem mapIso_eq_conj_of_eq_id {Z Y : Scheme.{u}} (ι' : Z ⟶ Y) (p : Z ⟶ Z) (hp : p = 𝟙 Z) (hf : p ≫ ι' = ι')
    (M N : Y.Modules)
    (e : (Scheme.Modules.pullback ι').obj M ≅ (Scheme.Modules.pullback ι').obj N) :
    (Scheme.Modules.pullback p).mapIso e =
      ((Scheme.Modules.pullbackComp p ι').app M ≪≫ (Scheme.Modules.pullbackCongr hf).app M) ≪≫ e ≪≫
        ((Scheme.Modules.pullbackComp p ι').app N ≪≫ (Scheme.Modules.pullbackCongr hf).app N).symm := by
  subst hp
  rw [pullbackComp_id_trans_pullbackCongr_app ι' hf M, pullbackComp_id_trans_pullbackCongr_app ι' hf N]
  apply Iso.ext
  simp only [Functor.mapIso_hom, Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Iso.app_inv]
  exact (NatIso.naturality_2 (Scheme.Modules.pullbackId Z) e.hom).symm

end ClopenIsoGluing

open ClopenIsoGluing

theorem solution
    {X : Scheme.{u}} (M N : X.Modules) {ι : Type v} (U : ι → X.Opens) (hU : ⨆ i, U i = ⊤)
    (hdisj : ∀ i j, i ≠ j → U i ⊓ U j = ⊥)
    (e : ∀ i, (Scheme.Modules.pullback (U i).ι).obj M ≅ (Scheme.Modules.pullback (U i).ι).obj N) :
    ∃! φ : M ≅ N, ∀ i, (Scheme.Modules.pullback (U i).ι).mapIso φ = e i := by
  classical
  refine Scheme.Modules.existsUnique_iso_forall_pullback_mapIso_eq_of_iSup_eq_top M N U hU ?_ e ?_
  · intro i j
    by_cases hij : i = j
    · subst hij
      exact le_iSup_of_le (⟨i, le_inf le_rfl le_rfl⟩ : {k : ι // U k ≤ U i ⊓ U i}) inf_le_left
    · rw [hdisj i j hij]
      exact bot_le
  · intro i j h
    by_cases hij : i = j
    · subst hij
      exact mapIso_eq_conj_of_eq_id (U i).ι (X.homOfLE h) (Scheme.homOfLE_rfl X (U i)) (X.homOfLE_ι h) M N (e i)
    · have hbot : U j = ⊥ := by
        have hij' := hdisj i j hij
        exact le_bot_iff.mp (hij' ▸ (le_inf h le_rfl : U j ≤ U i ⊓ U j))
      have hZ : IsEmpty ↥((U j).toScheme) := ⟨fun x => by
        have hx : (U j).ι.base x ∈ Set.range (U j).ι.base := Set.mem_range_self x
        rw [Scheme.Opens.range_ι] at hx
        have h2 : ((U j : X.Opens) : Set ↥X) = ((⊥ : X.Opens) : Set ↥X) := by rw [hbot]
        rw [h2] at hx
        exact hx⟩
      exact Iso.ext (modules_hom_eq_of_isEmpty hZ _ _)
end S_AlgebraicGeometry_Scheme_Modules_existsUnique_iso_forall_pullback_mapIso_eq_of_forall_inf_eq_bot
end FermatProofs
end
section
attribute [-simp] AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_neg AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_zero AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_sub AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_add

set_option autoImplicit false

open CategoryTheory Opposite AlgebraicGeometry

universe u v

theorem AlgebraicGeometry.Scheme.Modules.existsUnique_iso_forall_pullback_mapIso_eq_of_forall_inf_eq_bot
    {X : Scheme.{u}} (M N : X.Modules) {ι : Type v} (U : ι → X.Opens) (hU : ⨆ i, U i = ⊤)
    (hdisj : ∀ i j, i ≠ j → U i ⊓ U j = ⊥)
    (e : ∀ i, (Scheme.Modules.pullback (U i).ι).obj M ≅ (Scheme.Modules.pullback (U i).ι).obj N) :
    ∃! φ : M ≅ N, ∀ i, (Scheme.Modules.pullback (U i).ι).mapIso φ = e i := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_existsUnique_iso_forall_pullback_mapIso_eq_of_forall_inf_eq_bot.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_Modules_existsUnique_iso_forall_pullback_mapIso_eq_of_isOpenImmersion_of_forall_inf_eq_bot
attribute [-simp] AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_neg AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_zero AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_sub AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_add

set_option autoImplicit false

open CategoryTheory Opposite AlgebraicGeometry

universe u v

namespace OpenImmersionIsoGluing
p2m_open "AlgebraicGeometry.Scheme.Modules"

theorem pullback_faithful_of_iso {V W : Scheme.{u}} (i : V ≅ W) :
    (Scheme.Modules.pullback i.inv).Faithful := by
  have η : Scheme.Modules.pullback i.inv ⋙ Scheme.Modules.pullback i.hom ≅ 𝟭 _ :=
    Scheme.Modules.pullbackComp i.hom i.inv ≪≫ Scheme.Modules.pullbackCongr i.hom_inv_id ≪≫ Scheme.Modules.pullbackId _
  exact Functor.Faithful.of_comp_iso η

noncomputable def cmp {X Y : Scheme.{u}} (b : Y ⟶ X) [IsOpenImmersion b] :
    Scheme.Modules.pullback b ⋙ Scheme.Modules.pullback (Scheme.Hom.isoOpensRange b).inv ≅
      Scheme.Modules.pullback (Scheme.Hom.opensRange b).ι :=
  Scheme.Modules.pullbackComp (Scheme.Hom.isoOpensRange b).inv b ≪≫
    Scheme.Modules.pullbackCongr (Scheme.Hom.isoOpensRange_inv_comp b)

noncomputable def eT {X Y : Scheme.{u}} (b : Y ⟶ X) [IsOpenImmersion b] {P Q : X.Modules}
    (e : (Scheme.Modules.pullback b).obj P ≅ (Scheme.Modules.pullback b).obj Q) :
    (Scheme.Modules.pullback (Scheme.Hom.opensRange b).ι).obj P ≅
      (Scheme.Modules.pullback (Scheme.Hom.opensRange b).ι).obj Q :=
  ((cmp b).app P).symm ≪≫ (Scheme.Modules.pullback (Scheme.Hom.isoOpensRange b).inv).mapIso e ≪≫ (cmp b).app Q

theorem mapIso_eq_eT_iff {X Y : Scheme.{u}} (b : Y ⟶ X) [IsOpenImmersion b] {P Q : X.Modules}
    (e : (Scheme.Modules.pullback b).obj P ≅ (Scheme.Modules.pullback b).obj Q) (φ : P ≅ Q) :
    (Scheme.Modules.pullback (Scheme.Hom.opensRange b).ι).mapIso φ = eT b e ↔
      (Scheme.Modules.pullback b).mapIso φ = e := by
  have nat := (cmp b).hom.naturality φ.hom
  simp only [Functor.comp_map] at nat
  have h1 : (Scheme.Modules.pullback (Scheme.Hom.opensRange b).ι).mapIso φ =
      ((cmp b).app P).symm ≪≫
        (Scheme.Modules.pullback (Scheme.Hom.isoOpensRange b).inv).mapIso ((Scheme.Modules.pullback b).mapIso φ) ≪≫
        (cmp b).app Q := by
    apply Iso.ext
    simp only [Functor.mapIso_hom, Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Iso.app_inv]
    erw [nat]
    first
    | rw [Iso.inv_hom_id_app_assoc]
    | (erw [Iso.inv_hom_id_app_assoc])
    | simp
    | (rw [← Category.assoc]; erw [Iso.inv_hom_id_app]; erw [Category.id_comp])
  rw [h1]
  constructor
  · intro h
    have h2 : (Scheme.Modules.pullback (Scheme.Hom.isoOpensRange b).inv).mapIso ((Scheme.Modules.pullback b).mapIso φ) =
        (Scheme.Modules.pullback (Scheme.Hom.isoOpensRange b).inv).mapIso e := by
      have := congrArg (fun ψ => (cmp b).app P ≪≫ ψ ≪≫ ((cmp b).app Q).symm) h
      simpa [eT] using this
    haveI := pullback_faithful_of_iso (Scheme.Hom.isoOpensRange b)
    exact Iso.ext ((Scheme.Modules.pullback (Scheme.Hom.isoOpensRange b).inv).map_injective (congrArg Iso.hom h2))
  · intro h
    rw [eT, h]

end OpenImmersionIsoGluing

open OpenImmersionIsoGluing in
theorem solution
    {X : Scheme.{u}} (M N : X.Modules) {ι : Type v} {Y : ι → Scheme.{u}} (b : ∀ j, Y j ⟶ X)
    [∀ j, IsOpenImmersion (b j)]
    (hcov : ⨆ j, Scheme.Hom.opensRange (b j) = ⊤)
    (hdisj : ∀ j l, j ≠ l → Scheme.Hom.opensRange (b j) ⊓ Scheme.Hom.opensRange (b l) = ⊥)
    (e : ∀ j, (Scheme.Modules.pullback (b j)).obj M ≅ (Scheme.Modules.pullback (b j)).obj N) :
    ∃! φ : M ≅ N, ∀ j, (Scheme.Modules.pullback (b j)).mapIso φ = e j := by
  obtain ⟨φ, hφ, huniq⟩ :=
    AlgebraicGeometry.Scheme.Modules.existsUnique_iso_forall_pullback_mapIso_eq_of_forall_inf_eq_bot M N
      (fun j => Scheme.Hom.opensRange (b j)) hcov hdisj (fun j => eT (b j) (e j))
  exact ⟨φ, fun j => (mapIso_eq_eT_iff (b j) (e j) φ).mp (hφ j),
    fun ψ hψ => huniq ψ fun j => (mapIso_eq_eT_iff (b j) (e j) ψ).mpr (hψ j)⟩
end S_AlgebraicGeometry_Scheme_Modules_existsUnique_iso_forall_pullback_mapIso_eq_of_isOpenImmersion_of_forall_inf_eq_bot
end FermatProofs
end
section
attribute [-simp] AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_neg AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_zero AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_sub AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_add

set_option autoImplicit false

open CategoryTheory Opposite AlgebraicGeometry

universe u v

theorem AlgebraicGeometry.Scheme.Modules.existsUnique_iso_forall_pullback_mapIso_eq_of_isOpenImmersion_of_forall_inf_eq_bot
    {X : Scheme.{u}} (M N : X.Modules) {ι : Type v} {Y : ι → Scheme.{u}} (b : ∀ j, Y j ⟶ X)
    [∀ j, IsOpenImmersion (b j)]
    (hcov : ⨆ j, Scheme.Hom.opensRange (b j) = ⊤)
    (hdisj : ∀ j l, j ≠ l → Scheme.Hom.opensRange (b j) ⊓ Scheme.Hom.opensRange (b l) = ⊥)
    (e : ∀ j, (Scheme.Modules.pullback (b j)).obj M ≅ (Scheme.Modules.pullback (b j)).obj N) :
    ∃! φ : M ≅ N, ∀ j, (Scheme.Modules.pullback (b j)).mapIso φ = e j := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_existsUnique_iso_forall_pullback_mapIso_eq_of_isOpenImmersion_of_forall_inf_eq_bot.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_Polarisation_ThetaPt_exists_pt_eq_comp_act_eq_of_isIdempotentElem_of_sum_eq_one

set_option autoImplicit false

p2m_open "CategoryTheory CategoryTheory.Limits AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_Polarisation_ThetaPt_exists_pt_eq_comp_act_eq_of_isIdempotentElem_of_sum_eq_one.AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation FermatProofs.S_AlgebraicGeometry_Polarisation_ThetaPt_exists_pt_eq_comp_act_eq_of_isIdempotentElem_of_sum_eq_one.AlgebraicGeometry.Polarisation TopologicalSpace Opposite"

open scoped BigOperators

noncomputable section

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "Scheme.Modules.pullback Scheme.Hom Scheme.Modules.presheaf Scheme.Modules.Hom.comp_app Scheme.Modules.Hom Spec Spec.map Scheme.Modules.mapPresheaf_app Scheme Scheme.Modules.Hom.id_app IsOpenImmersion Scheme.Hom.comp_base Scheme.Modules.pullbackCongr Scheme.Modules.pullbackPushforwardAdjunction Scheme.Modules Scheme.Hom.preimage_iSup Scheme.Hom.opensRange_pullbackFst range_eq_univ Scheme.Modules.pullbackComp Polarisation.ThetaPt Scheme.Modules.pullbackLocalSection existsUnique_specMap_algebraMap_away_comp_eq_of_sum_eq_one_of_orthogonal Scheme.Modules.existsUnique_iso_forall_pullback_mapIso_eq_of_isOpenImmersion_of_forall_inf_eq_bot Scheme.Modules.pullbackComp_hom_app_pullbackLocalSection Scheme.Modules.bijective_unit_app_of_le_opensRange Scheme.Modules.eq_of_forall_map_homOfLE_eq_and_exists_of_compatible"
namespace Scheme
p2m_export "AlgebraicGeometry.Scheme" "Modules.pullback Hom.id_app Hom Modules.presheaf Γ Modules.Hom.comp_app Modules.Hom Modules.mapPresheaf_app Modules.Hom.id_app isOpenImmersion_SpecMap_localizationAway basicOpen_zero Hom.comp_base Hom.comp_app basicOpen Modules.pullbackCongr Modules.pullbackPushforwardAdjunction basicOpen_mul Modules Hom.preimage_iSup Hom.opensRange_pullbackFst Opens Modules.pullbackComp Cover Modules.pullbackLocalSection Modules.existsUnique_iso_forall_pullback_mapIso_eq_of_isOpenImmersion_of_forall_inf_eq_bot Modules.pullbackComp_hom_app_pullbackLocalSection Modules.bijective_unit_app_of_le_opensRange Modules.eq_of_forall_map_homOfLE_eq_and_exists_of_compatible"
namespace Modules
p2m_export "AlgebraicGeometry.Scheme.Modules" "hom_ext pullback presheaf Hom.comp_app Hom mapPresheaf_app Hom.id_app pullbackCongr pullbackPushforwardAdjunction pullbackId pullbackComp pullbackLocalSection pullbackLocalSection_app existsUnique_iso_forall_pullback_mapIso_eq_of_isOpenImmersion_of_forall_inf_eq_bot pullbackComp_hom_app_pullbackLocalSection bijective_unit_app_of_le_opensRange eq_of_forall_map_homOfLE_eq_and_exists_of_compatible"
p2m_open "AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme AlgebraicGeometry"

theorem pullbackComp_inv_app_app_pullbackLocalSection' {X Y Z : Scheme.{0}} (a₁ : X ⟶ Y) (a₂ : Y ⟶ Z)
    (M : Z.Modules) (U : Z.Opens) (s : Γ(M, U)) :
    ((pullbackComp a₁ a₂).inv.app M).app (a₁ ⁻¹ᵁ (a₂ ⁻¹ᵁ U))
        (pullbackLocalSection (a₁ ≫ a₂) s : Γ((Scheme.Modules.pullback (a₁ ≫ a₂)).obj M, a₁ ⁻¹ᵁ (a₂ ⁻¹ᵁ U))) =
      pullbackLocalSection a₁ (pullbackLocalSection a₂ s) := by
  have hiso : ((pullbackComp a₁ a₂).hom.app M).app (a₁ ⁻¹ᵁ (a₂ ⁻¹ᵁ U)) ≫
      ((pullbackComp a₁ a₂).inv.app M).app (a₁ ⁻¹ᵁ (a₂ ⁻¹ᵁ U)) = 𝟙 _ := by
    rw [← Scheme.Modules.Hom.comp_app, Iso.hom_inv_id_app, Scheme.Modules.Hom.id_app]
  have h2 : ((pullbackComp a₁ a₂).inv.app M).app (a₁ ⁻¹ᵁ (a₂ ⁻¹ᵁ U))
      (((pullbackComp a₁ a₂).hom.app M).app (a₁ ⁻¹ᵁ (a₂ ⁻¹ᵁ U))
        (pullbackLocalSection a₁ (pullbackLocalSection a₂ s))) =
      pullbackLocalSection a₁ (pullbackLocalSection a₂ s) :=
    ConcreteCategory.congr_hom hiso (pullbackLocalSection a₁ (pullbackLocalSection a₂ s))
  rw [pullbackComp_hom_app_pullbackLocalSection] at h2
  exact h2

theorem pullbackCongr_hom_app_top_pullbackLocalSection' {X Y : Scheme.{0}} {a b : X ⟶ Y} (h : a = b)
    (M : Y.Modules) (s : Γ(M, ⊤)) :
    ((pullbackCongr h).hom.app M).app ⊤ (pullbackLocalSection a s : Γ((Scheme.Modules.pullback a).obj M, ⊤)) =
      (pullbackLocalSection b s : Γ((Scheme.Modules.pullback b).obj M, ⊤)) := by
  subst h
  simp [pullbackCongr]

theorem pullbackComp_inv_app_top_pullbackLocalSection' {X Y Z : Scheme.{0}} (a₁ : X ⟶ Y) (a₂ : Y ⟶ Z)
    (M : Z.Modules) (s : Γ(M, ⊤)) :
    ((pullbackComp a₁ a₂).inv.app M).app ⊤
        (pullbackLocalSection (a₁ ≫ a₂) s : Γ((Scheme.Modules.pullback (a₁ ≫ a₂)).obj M, ⊤)) =
      (pullbackLocalSection a₁ (pullbackLocalSection a₂ s : Γ((Scheme.Modules.pullback a₂).obj M, ⊤)) :
        Γ((Scheme.Modules.pullback a₁).obj ((Scheme.Modules.pullback a₂).obj M), ⊤)) :=
  pullbackComp_inv_app_app_pullbackLocalSection' a₁ a₂ M ⊤ s

theorem pullbackComp_hom_app_top_pullbackLocalSection' {X Y Z : Scheme.{0}} (a₁ : X ⟶ Y) (a₂ : Y ⟶ Z)
    (M : Z.Modules) (s : Γ(M, ⊤)) :
    ((pullbackComp a₁ a₂).hom.app M).app ⊤
        (pullbackLocalSection a₁ (pullbackLocalSection a₂ s : Γ((Scheme.Modules.pullback a₂).obj M, ⊤)) :
          Γ((Scheme.Modules.pullback a₁).obj ((Scheme.Modules.pullback a₂).obj M), ⊤)) =
      (pullbackLocalSection (a₁ ≫ a₂) s : Γ((Scheme.Modules.pullback (a₁ ≫ a₂)).obj M, ⊤)) :=
  pullbackComp_hom_app_pullbackLocalSection a₁ a₂ M ⊤ s

theorem pullback_map_app_top_pullbackLocalSection₂' {X Y Z : Scheme.{0}} (a₁ : X ⟶ Y) (a₂ : Y ⟶ Z)
    {M : Z.Modules} {M' : Y.Modules} (φ : (Scheme.Modules.pullback a₂).obj M ⟶ M') (s : Γ(M, ⊤)) :
    ((Scheme.Modules.pullback a₁).map φ).app ⊤
        (pullbackLocalSection a₁ (pullbackLocalSection a₂ s : Γ((Scheme.Modules.pullback a₂).obj M, ⊤)) :
          Γ((Scheme.Modules.pullback a₁).obj ((Scheme.Modules.pullback a₂).obj M), ⊤)) =
      (pullbackLocalSection a₁ (φ.app ⊤ (pullbackLocalSection a₂ s : Γ((Scheme.Modules.pullback a₂).obj M, ⊤))) :
        Γ((Scheme.Modules.pullback a₁).obj M', ⊤)) :=
  (pullbackLocalSection_app a₁ φ (pullbackLocalSection a₂ s : Γ((Scheme.Modules.pullback a₂).obj M, ⊤))).symm

theorem Iso.hom_app_inv_app_apply' {X : Scheme.{0}} {M N : X.Modules} (c : M ≅ N) (U : X.Opens) (x : Γ(N, U)) :
    c.hom.app U (c.inv.app U x) = x := by
  have h : c.inv.app U ≫ c.hom.app U = 𝟙 _ := by
    rw [← Scheme.Modules.Hom.comp_app, Iso.inv_hom_id, Scheme.Modules.Hom.id_app]
  exact ConcreteCategory.congr_hom h x

end AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "Scheme.Modules.pullback Scheme.Hom Scheme.Modules.presheaf Scheme.Modules.Hom.comp_app Scheme.Modules.Hom Spec Spec.map Scheme.Modules.mapPresheaf_app Scheme Scheme.Modules.Hom.id_app IsOpenImmersion Scheme.Hom.comp_base Scheme.Modules.pullbackCongr Scheme.Modules.pullbackPushforwardAdjunction Scheme.Modules Scheme.Hom.preimage_iSup Scheme.Hom.opensRange_pullbackFst range_eq_univ Scheme.Modules.pullbackComp Polarisation.ThetaPt Scheme.Modules.pullbackLocalSection existsUnique_specMap_algebraMap_away_comp_eq_of_sum_eq_one_of_orthogonal Scheme.Modules.existsUnique_iso_forall_pullback_mapIso_eq_of_isOpenImmersion_of_forall_inf_eq_bot Scheme.Modules.pullbackComp_hom_app_pullbackLocalSection Scheme.Modules.bijective_unit_app_of_le_opensRange Scheme.Modules.eq_of_forall_map_homOfLE_eq_and_exists_of_compatible"
namespace Polarisation
p2m_export "AlgebraicGeometry.Polarisation" "translate translate_snd ThetaPt prPt constPtR translate_fst"
namespace ThetaPt
p2m_export "AlgebraicGeometry.Polarisation.ThetaPt" "act pt iso mul inv"
p2m_open "AlgebraicGeometry.Polarisation.ThetaPt AlgebraicGeometry.Polarisation AlgebraicGeometry"

theorem act_eq_top' {S : Type} [CommRing S] {A : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of S)} {L : RelativeGroupLaw S f}
    {𝓛 : A.Modules} {R : Type} [CommRing R] {t : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of S)}
    (θ : ThetaPt f L 𝓛 t) (s : Γ((Scheme.Modules.pullback (pullback.fst f t)).obj 𝓛, ⊤)) :
    θ.act s = θ.iso.hom.app ⊤ (Scheme.Modules.pullbackLocalSection (translate f L t θ.pt) s :
      Γ((Scheme.Modules.pullback (translate f L t θ.pt)).obj ((Scheme.Modules.pullback (pullback.fst f t)).obj 𝓛), ⊤)) :=
  rfl

end AlgebraicGeometry.Polarisation.ThetaPt

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "Scheme.Modules.pullback Scheme.Hom Scheme.Modules.presheaf Scheme.Modules.Hom.comp_app Scheme.Modules.Hom Spec Spec.map Scheme.Modules.mapPresheaf_app Scheme Scheme.Modules.Hom.id_app IsOpenImmersion Scheme.Hom.comp_base Scheme.Modules.pullbackCongr Scheme.Modules.pullbackPushforwardAdjunction Scheme.Modules Scheme.Hom.preimage_iSup Scheme.Hom.opensRange_pullbackFst range_eq_univ Scheme.Modules.pullbackComp Polarisation.ThetaPt Scheme.Modules.pullbackLocalSection existsUnique_specMap_algebraMap_away_comp_eq_of_sum_eq_one_of_orthogonal Scheme.Modules.existsUnique_iso_forall_pullback_mapIso_eq_of_isOpenImmersion_of_forall_inf_eq_bot Scheme.Modules.pullbackComp_hom_app_pullbackLocalSection Scheme.Modules.bijective_unit_app_of_le_opensRange Scheme.Modules.eq_of_forall_map_homOfLE_eq_and_exists_of_compatible"
namespace Polarisation
p2m_export "AlgebraicGeometry.Polarisation" "translate translate_snd ThetaPt prPt constPtR translate_fst"
namespace ThetaPtGlue
p2m_open "AlgebraicGeometry.Polarisation AlgebraicGeometry"

theorem comp_translate_eq_translate_comp
    {S : Type} [CommRing S] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of S)) (L : RelativeGroupLaw S f)
    {R R' : Type} [CommRing R] [CommRing R']
    (t : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of S)) (u : Spec (CommRingCat.of R') ⟶ Spec (CommRingCat.of R))
    (b : pullback f (u ≫ t) ⟶ pullback f t)
    (hb₁ : b ≫ pullback.fst f t = pullback.fst f (u ≫ t))
    (hb₂ : b ≫ pullback.snd f t = pullback.snd f (u ≫ t) ≫ u)
    (x : SchemeHomOver t f) (x' : SchemeHomOver (u ≫ t) f) (hx : x'.1 = u ≫ x.1) :
    b ≫ translate f L t x = translate f L (u ≫ t) x' ≫ b := by
  symm
  apply pullback.hom_ext
  · rw [Category.assoc, hb₁, translate_fst, Category.assoc, translate_fst]
    have hb : b ≫ (pullback.snd f t ≫ t) = pullback.snd f (u ≫ t) ≫ (u ≫ t) := by
      rw [← Category.assoc, hb₂, Category.assoc]
    have e1 : b ≫ (L.mul _ (prPt f t) (constPtR f t x)).1 =
        (schemeHomOverComp b hb (L.mul _ (prPt f t) (constPtR f t x))).1 := rfl
    rw [e1, L.mul_natural]
    have q1 : schemeHomOverComp b hb (prPt f t) = prPt f (u ≫ t) := Subtype.ext (hb₁)
    have q2 : schemeHomOverComp b hb (constPtR f t x) = constPtR f (u ≫ t) x' := by
      apply Subtype.ext
      change b ≫ (pullback.snd f t ≫ x.1) = pullback.snd f (u ≫ t) ≫ x'.1
      rw [hx, ← Category.assoc, hb₂, Category.assoc]
    rw [q1, q2]
  · rw [Category.assoc, Category.assoc, translate_snd, hb₂, ← Category.assoc, translate_snd]

section Cover

variable {S : Type} [CommRing S] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of S))
  {R : Type} [CommRing R] (t : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of S))
  {m : ℕ} (ε : Fin m → R)
  (b : ∀ j, pullback f (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away (ε j)))) ≫ t) ⟶ pullback f t)
  (hb₁ : ∀ j, b j ≫ pullback.fst f t =
    pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away (ε j)))) ≫ t))
  (hb₂ : ∀ j, b j ≫ pullback.snd f t =
    pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away (ε j)))) ≫ t) ≫
      Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away (ε j)))))

include hb₁ hb₂ in
theorem piece_eq (j : Fin m) :
    b j = (pullbackLeftPullbackSndIso f t (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away (ε j)))))).inv ≫
      pullback.fst (pullback.snd f t) (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away (ε j))))) := by
  apply pullback.hom_ext
  · rw [hb₁, Category.assoc, pullbackLeftPullbackSndIso_inv_fst]
  · rw [hb₂, Category.assoc, pullbackLeftPullbackSndIso_inv_fst_snd]

include hb₁ hb₂ in
theorem isOpenImmersion_piece (j : Fin m) : IsOpenImmersion (b j) := by
  rw [piece_eq f t ε b hb₁ hb₂ j]
  infer_instance

include hb₁ hb₂ in
theorem opensRange_piece [∀ j, IsOpenImmersion (b j)] (j : Fin m) :
    (b j).opensRange = (pullback.snd f t) ⁻¹ᵁ (PrimeSpectrum.basicOpen (ε j) : (Spec (CommRingCat.of R)).Opens) := by
  have e := piece_eq f t ε b hb₁ hb₂ j
  have hrange : (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away (ε j))))).opensRange =
      (PrimeSpectrum.basicOpen (ε j) : (Spec (CommRingCat.of R)).Opens) := by
    ext1
    exact PrimeSpectrum.localization_away_comap_range (Localization.Away (ε j)) (ε j)
  rw [← hrange, ← Scheme.Hom.opensRange_pullbackFst]
  ext1
  change Set.range (b j).base = Set.range (pullback.fst (pullback.snd f t)
    (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away (ε j)))))).base
  rw [e, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, Set.range_eq_univ.mpr, Set.image_univ]
  exact (pullbackLeftPullbackSndIso f t (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away (ε j)))))).inv.surjective

include hb₁ hb₂ in
theorem iSup_opensRange_piece_eq_top [∀ j, IsOpenImmersion (b j)] (hsum : ∑ j, ε j = 1) :
    ⨆ j, (b j).opensRange = ⊤ := by
  have hD : ⨆ j, (PrimeSpectrum.basicOpen (ε j) : (Spec (CommRingCat.of R)).Opens) = ⊤ := by
    rw [PrimeSpectrum.iSup_basicOpen_eq_top_iff, Ideal.eq_top_iff_one, ← hsum]
    exact Ideal.sum_mem _ (fun j _ => Ideal.subset_span ⟨j, rfl⟩)
  simp_rw [opensRange_piece f t ε b hb₁ hb₂]
  rw [← Scheme.Hom.preimage_iSup]
  erw [hD]
  exact TopologicalSpace.Opens.map_top _

include hb₁ hb₂ in
theorem opensRange_piece_inf_eq_bot [∀ j, IsOpenImmersion (b j)] (horth : ∀ j l, j ≠ l → ε j * ε l = 0)
    (j l : Fin m) (hjl : j ≠ l) : (b j).opensRange ⊓ (b l).opensRange = ⊥ := by
  rw [opensRange_piece f t ε b hb₁ hb₂ j, opensRange_piece f t ε b hb₁ hb₂ l]
  have hD : (PrimeSpectrum.basicOpen (ε j) : (Spec (CommRingCat.of R)).Opens) ⊓ PrimeSpectrum.basicOpen (ε l) = ⊥ := by
    rw [← PrimeSpectrum.basicOpen_mul, horth j l hjl, PrimeSpectrum.basicOpen_zero]
  refine eq_bot_iff.mpr ?_
  intro x hx
  have h1 : (pullback.snd f t).base x ∈
      (PrimeSpectrum.basicOpen (ε j) : (Spec (CommRingCat.of R)).Opens) ⊓ PrimeSpectrum.basicOpen (ε l) := ⟨hx.1, hx.2⟩
  rw [hD] at h1
  exact False.elim (by simp at h1; exact h1)

end Cover

theorem exists_iso_forall_pullback_mapIso_eq_of_isOpenImmersion
    {X : Scheme.{0}} (M N : X.Modules) {ι : Type} {Y : ι → Scheme.{0}} (b : ∀ j, Y j ⟶ X)
    [∀ j, IsOpenImmersion (b j)]
    (hcov : ⨆ j, (b j).opensRange = ⊤) (hdisj : ∀ j l, j ≠ l → (b j).opensRange ⊓ (b l).opensRange = ⊥)
    (e : ∀ j, (Scheme.Modules.pullback (b j)).obj M ≅ (Scheme.Modules.pullback (b j)).obj N) :
    ∃ φ : M ≅ N, ∀ j, (Scheme.Modules.pullback (b j)).mapIso φ = e j :=
  (Scheme.Modules.existsUnique_iso_forall_pullback_mapIso_eq_of_isOpenImmersion_of_forall_inf_eq_bot
    M N b hcov hdisj e).exists

theorem eq_of_forall_pullbackLocalSection_eq
    {X : Scheme.{0}} (M : X.Modules) {ι : Type} {Y : ι → Scheme.{0}} (b : ∀ j, Y j ⟶ X)
    [∀ j, IsOpenImmersion (b j)] (hcov : ⨆ j, (b j).opensRange = ⊤)
    (u v : Γ(M, ⊤))
    (h : ∀ j, Scheme.Modules.pullbackLocalSection (b j) u = Scheme.Modules.pullbackLocalSection (b j) v) :
    u = v := by
  refine (Scheme.Modules.eq_of_forall_map_homOfLE_eq_and_exists_of_compatible M (fun j => (b j).opensRange) ⊤
    (fun _ => le_top) (by rw [hcov])).1 u v ?_
  intro j
  apply (Scheme.Modules.bijective_unit_app_of_le_opensRange (b j) M (b j).opensRange le_rfl).1
  have nat := ((Scheme.Modules.pullbackPushforwardAdjunction (b j)).unit.app M).mapPresheaf.naturality
    (homOfLE (le_top (a := (b j).opensRange))).op
  simp only [Scheme.Modules.mapPresheaf_app] at nat
  have hu := ConcreteCategory.congr_hom nat u
  have hv := ConcreteCategory.congr_hom nat v
  change ((Scheme.Modules.pullbackPushforwardAdjunction (b j)).unit.app M).app _ (M.presheaf.map _ u) = _ at hu
  change ((Scheme.Modules.pullbackPushforwardAdjunction (b j)).unit.app M).app _ (M.presheaf.map _ v) = _ at hv
  rw [hu, hv]
  change (Scheme.Modules.presheaf _).map _ (Scheme.Modules.pullbackLocalSection (b j) u) =
    (Scheme.Modules.presheaf _).map _ (Scheme.Modules.pullbackLocalSection (b j) v)
  rw [h j]

section ActChase

variable {S : Type} [CommRing S] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of S)) (L : RelativeGroupLaw S f)
  (𝓛 : A.Modules) {R R' : Type} [CommRing R] [CommRing R']
  (t : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of S)) (u : Spec (CommRingCat.of R') ⟶ Spec (CommRingCat.of R))
  (b : pullback f (u ≫ t) ⟶ pullback f t)
  (c : (Scheme.Modules.pullback b).obj ((Scheme.Modules.pullback (pullback.fst f t)).obj 𝓛) ≅
    (Scheme.Modules.pullback (pullback.fst f (u ≫ t))).obj 𝓛)
  (x : SchemeHomOver t f) (θ' : ThetaPt f L 𝓛 (u ≫ t))
  (H : b ≫ translate f L t x = translate f L (u ≫ t) θ'.pt ≫ b)

def chartIso :
    (Scheme.Modules.pullback b).obj
        ((Scheme.Modules.pullback (translate f L t x)).obj ((Scheme.Modules.pullback (pullback.fst f t)).obj 𝓛)) ≅
      (Scheme.Modules.pullback b).obj ((Scheme.Modules.pullback (pullback.fst f t)).obj 𝓛) :=
  (Scheme.Modules.pullbackComp b (translate f L t x)).app _ ≪≫
    (Scheme.Modules.pullbackCongr H).app _ ≪≫
    ((Scheme.Modules.pullbackComp (translate f L (u ≫ t) θ'.pt) b).app _).symm ≪≫
    (Scheme.Modules.pullback (translate f L (u ≫ t) θ'.pt)).mapIso c ≪≫
    θ'.iso ≪≫ c.symm

include H in
theorem act_app_pullbackLocalSection_eq_of_mapIso_eq
    (ψ : (Scheme.Modules.pullback (translate f L t x)).obj ((Scheme.Modules.pullback (pullback.fst f t)).obj 𝓛) ≅
      (Scheme.Modules.pullback (pullback.fst f t)).obj 𝓛)
    (hψ : (Scheme.Modules.pullback b).mapIso ψ = chartIso f L 𝓛 t u b c x θ' H)
    (s : Γ((Scheme.Modules.pullback (pullback.fst f t)).obj 𝓛, ⊤)) :
    θ'.act (c.hom.app ⊤ (Scheme.Modules.pullbackLocalSection b s :
        Γ((Scheme.Modules.pullback b).obj ((Scheme.Modules.pullback (pullback.fst f t)).obj 𝓛), ⊤))) =
      c.hom.app ⊤ (Scheme.Modules.pullbackLocalSection b ((⟨x, ψ⟩ : ThetaPt f L 𝓛 t).act s) :
        Γ((Scheme.Modules.pullback b).obj ((Scheme.Modules.pullback (pullback.fst f t)).obj 𝓛), ⊤)) := by
  have hmap : (Scheme.Modules.pullback b).map ψ.hom = (chartIso f L 𝓛 t u b c x θ' H).hom := congrArg Iso.hom hψ
  symm
  rw [ThetaPt.act_eq_top', ThetaPt.act_eq_top']
  change c.hom.app ⊤ (Scheme.Modules.pullbackLocalSection b (ψ.hom.app ⊤
    (Scheme.Modules.pullbackLocalSection (translate f L t x) s :
      Γ((Scheme.Modules.pullback (translate f L t x)).obj ((Scheme.Modules.pullback (pullback.fst f t)).obj 𝓛), ⊤))) :
      Γ((Scheme.Modules.pullback b).obj ((Scheme.Modules.pullback (pullback.fst f t)).obj 𝓛), ⊤)) = _
  rw [← Scheme.Modules.pullback_map_app_top_pullbackLocalSection₂' b (translate f L t x) ψ.hom s, hmap]
  simp only [chartIso, Iso.trans_hom, Iso.app_hom, Iso.symm_hom, Iso.app_inv, Functor.mapIso_hom]
  change c.hom.app ⊤ (c.inv.app ⊤ (θ'.iso.hom.app ⊤ ((((Scheme.Modules.pullback (translate f L (u ≫ t) θ'.pt)).map c.hom).app ⊤
    ((((Scheme.Modules.pullbackComp (translate f L (u ≫ t) θ'.pt) b).inv.app _).app ⊤
      ((((Scheme.Modules.pullbackCongr H).hom.app _).app ⊤
        ((((Scheme.Modules.pullbackComp b (translate f L t x)).hom.app _).app ⊤
          (Scheme.Modules.pullbackLocalSection b (Scheme.Modules.pullbackLocalSection (translate f L t x) s :
            Γ((Scheme.Modules.pullback (translate f L t x)).obj ((Scheme.Modules.pullback (pullback.fst f t)).obj 𝓛), ⊤)) :
            Γ((Scheme.Modules.pullback b).obj ((Scheme.Modules.pullback (translate f L t x)).obj
              ((Scheme.Modules.pullback (pullback.fst f t)).obj 𝓛)), ⊤)))))))))))) = _
  erw [Scheme.Modules.pullbackComp_hom_app_top_pullbackLocalSection' b (translate f L t x) _ s]
  rw [Scheme.Modules.pullbackCongr_hom_app_top_pullbackLocalSection' H,
    Scheme.Modules.pullbackComp_inv_app_top_pullbackLocalSection',
    Scheme.Modules.pullback_map_app_top_pullbackLocalSection₂', Scheme.Modules.Iso.hom_app_inv_app_apply']

end ActChase

end AlgebraicGeometry.Polarisation.ThetaPtGlue

open AlgebraicGeometry.Polarisation.ThetaPtGlue

theorem solution
    {S : Type} [CommRing S] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of S)) (L : RelativeGroupLaw S f)
    (𝓛 : A.Modules) {R : Type} [CommRing R] (t : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of S))
    {m : ℕ} (ε : Fin m → R) (hε : ∀ j, IsIdempotentElem (ε j)) (hsum : ∑ j, ε j = 1)
    (horth : ∀ j l, j ≠ l → ε j * ε l = 0)
    (b : ∀ j, pullback f (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away (ε j)))) ≫ t) ⟶ pullback f t)
    (hb₁ : ∀ j, b j ≫ pullback.fst f t =
      pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away (ε j)))) ≫ t))
    (hb₂ : ∀ j, b j ≫ pullback.snd f t =
      pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away (ε j)))) ≫ t) ≫
        Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away (ε j)))))
    (c : ∀ j, (Scheme.Modules.pullback (b j)).obj ((Scheme.Modules.pullback (pullback.fst f t)).obj 𝓛) ≅
      (Scheme.Modules.pullback
        (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away (ε j)))) ≫ t))).obj 𝓛)
    (θ' : ∀ j, ThetaPt f L 𝓛 (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away (ε j)))) ≫ t)) :
    ∃ θ : ThetaPt f L 𝓛 t,
      (∀ j, (θ' j).pt.1 = Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away (ε j)))) ≫ θ.pt.1) ∧
      (∀ j (s : Γ((Scheme.Modules.pullback (pullback.fst f t)).obj 𝓛, ⊤)),
        (θ' j).act ((c j).hom.app ⊤ (Scheme.Modules.pullbackLocalSection (b j) s :
            Γ((Scheme.Modules.pullback (b j)).obj ((Scheme.Modules.pullback (pullback.fst f t)).obj 𝓛), ⊤))) =
          (c j).hom.app ⊤ (Scheme.Modules.pullbackLocalSection (b j) (θ.act s) :
            Γ((Scheme.Modules.pullback (b j)).obj ((Scheme.Modules.pullback (pullback.fst f t)).obj 𝓛), ⊤))) ∧
      (∀ s s' : Γ((Scheme.Modules.pullback (pullback.fst f t)).obj 𝓛, ⊤),
        (∀ j, (θ' j).act ((c j).hom.app ⊤ (Scheme.Modules.pullbackLocalSection (b j) s :
            Γ((Scheme.Modules.pullback (b j)).obj ((Scheme.Modules.pullback (pullback.fst f t)).obj 𝓛), ⊤))) =
          (c j).hom.app ⊤ (Scheme.Modules.pullbackLocalSection (b j) s' :
            Γ((Scheme.Modules.pullback (b j)).obj ((Scheme.Modules.pullback (pullback.fst f t)).obj 𝓛), ⊤))) →
        θ.act s = s') := by
  classical

  obtain ⟨y, hy, -⟩ := AlgebraicGeometry.existsUnique_specMap_algebraMap_away_comp_eq_of_sum_eq_one_of_orthogonal
    ε hε hsum horth (A := A) (fun j => (θ' j).pt.1)
  have hyf : y ≫ f = t := by
    obtain ⟨z, -, hz⟩ := AlgebraicGeometry.existsUnique_specMap_algebraMap_away_comp_eq_of_sum_eq_one_of_orthogonal
      ε hε hsum horth (A := Spec (CommRingCat.of S))
      (fun j => Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away (ε j)))) ≫ t)
    have h1 : y ≫ f = z := hz _ (fun j => by rw [← Category.assoc, hy j]; exact (θ' j).pt.2)
    have h2 : t = z := hz _ (fun j => rfl)
    rw [h1, ← h2]
  let x : SchemeHomOver t f := ⟨y, hyf⟩

  have H : ∀ j, b j ≫ translate f L t x =
      translate f L (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away (ε j)))) ≫ t) (θ' j).pt ≫ b j :=
    fun j => comp_translate_eq_translate_comp f L t _ (b j) (hb₁ j) (hb₂ j) x (θ' j).pt (hy j).symm

  haveI : ∀ j, IsOpenImmersion (b j) := fun j => isOpenImmersion_piece f t ε b hb₁ hb₂ j
  have hcov := iSup_opensRange_piece_eq_top f t ε b hb₁ hb₂ hsum
  have hdisj := opensRange_piece_inf_eq_bot f t ε b hb₁ hb₂ horth

  obtain ⟨ψ, hψ⟩ := exists_iso_forall_pullback_mapIso_eq_of_isOpenImmersion
    ((Scheme.Modules.pullback (translate f L t x)).obj ((Scheme.Modules.pullback (pullback.fst f t)).obj 𝓛))
    ((Scheme.Modules.pullback (pullback.fst f t)).obj 𝓛) b hcov hdisj
    (fun j => chartIso f L 𝓛 t _ (b j) (c j) x (θ' j) (H j))
  let θ : ThetaPt f L 𝓛 t := ⟨x, ψ⟩

  have hii : ∀ j (s : Γ((Scheme.Modules.pullback (pullback.fst f t)).obj 𝓛, ⊤)),
      (θ' j).act ((c j).hom.app ⊤ (Scheme.Modules.pullbackLocalSection (b j) s :
          Γ((Scheme.Modules.pullback (b j)).obj ((Scheme.Modules.pullback (pullback.fst f t)).obj 𝓛), ⊤))) =
        (c j).hom.app ⊤ (Scheme.Modules.pullbackLocalSection (b j) (θ.act s) :
          Γ((Scheme.Modules.pullback (b j)).obj ((Scheme.Modules.pullback (pullback.fst f t)).obj 𝓛), ⊤)) :=
    fun j s => act_app_pullbackLocalSection_eq_of_mapIso_eq f L 𝓛 t _ (b j) (c j) x (θ' j) (H j) ψ (hψ j) s
  refine ⟨θ, fun j => (hy j).symm, hii, fun s s' hs => ?_⟩

  apply eq_of_forall_pullbackLocalSection_eq _ b hcov
  intro j
  have hinj : Function.Injective ((c j).hom.app ⊤) := by
    intro a a' haa
    have := congrArg ((c j).inv.app ⊤) haa
    simpa [← CategoryTheory.comp_apply, ← Scheme.Modules.Hom.comp_app] using this
  exact hinj ((hii j s).symm.trans (hs j))
end
end S_AlgebraicGeometry_Polarisation_ThetaPt_exists_pt_eq_comp_act_eq_of_isIdempotentElem_of_sum_eq_one
end FermatProofs
end
section
attribute [-instance] AlgebraicGeometry.Polarisation.ThetaPt.instMul AlgebraicGeometry.Polarisation.ThetaPt.instPowInt AlgebraicGeometry.Polarisation.ThetaPt.instDiv AlgebraicGeometry.Polarisation.ThetaPt.instGroup AlgebraicGeometry.Polarisation.ThetaPt.instInv AlgebraicGeometry.Polarisation.ThetaPt.instOne AlgebraicGeometry.Polarisation.PtGrp.instGroup AlgebraicGeometry.Polarisation.ThetaPt.instPowNat CategoryTheory.Pseudofunctor.CoGrothendieck.isIso_homMk GoodReductionJacobian.RelativeGroupLaw.AlgPoints.instAddCommGroup GoodReductionJacobian.RelativeGroupLaw.AlgPoints.instDistribMulAction GoodReductionJacobian.RelativeGroupLaw.AlgPoints.instInhabited GoodReductionJacobian.RelativeGroupLaw.isIso_endKerStr_schemeHomOverId TateModule.instModule TateModule.instSMul GaloisRepAdic.instAddCommGroup GaloisRepAdic.instFree GaloisRepAdic.instFinite GaloisRepAdic.instModule ResidualGaloisRep.instModule ResidualGaloisRep.instModuleFinite ResidualGaloisRep.instAddCommGroup WeierstrassCurve.Affine.Point.instSMulCommClassAlgEquivZModTorsionBy instDecEqAlgebraicClosureRat WeierstrassCurve.Affine.Point.instDistribMulActionAlgEquiv WeierstrassCurve.Affine.Point.instModuleZModTorsionBy WeierstrassCurve.Affine.Point.instSMulTorsionBy WeierstrassCurve.Affine.Point.instDistribMulActionTorsionBy WeierstrassCurve.Affine.Point.instSMulAlgEquiv WeierstrassCurve.Affine.Point.instFinite
attribute [-simp] AlgebraicGeometry.Polarisation.ThetaPt.mul_pt AlgebraicGeometry.Polarisation.ThetaPt.ofScalar_pt AlgebraicGeometry.Polarisation.baseScalarHom_apply AlgebraicGeometry.Polarisation.ThetaPt.ofUnit_pt AlgebraicGeometry.Polarisation.translateIso_hom AlgebraicGeometry.Polarisation.ThetaPt.inv_pt AlgebraicGeometry.Polarisation.translateIso_inv AlgebraicGeometry.Polarisation.ThetaPt.one_pt AlgebraicGeometry.Scheme.Modules.fibration.autOfIso_hom_fiber AlgebraicGeometry.Scheme.Modules.fibration.autOfIso_hom_base AlgebraicGeometry.Scheme.Modules.homothety_app AlgebraicGeometry.Polarisation.ThetaPt.ptHom_apply AlgebraicGeometry.Scheme.Modules.fibration_map_toFunctor CategoryTheory.Pseudofunctor.CoGrothendieck.homMk_base CategoryTheory.Pseudofunctor.CoGrothendieck.isoMk_hom AlgebraicGeometry.RiemannForm.thetaGroup.pt_liftOfIso AlgebraicGeometry.RiemannForm.modulePair_fiber AlgebraicGeometry.RiemannForm.pt_levelLift AlgebraicGeometry.RiemannForm.modulePair_base AlgebraicGeometry.RiemannForm.thetaGroup.pt_apply AlgebraicGeometry.RiemannForm.translationIso_hom AlgebraicGeometry.Scheme.Modules.fibration_obj CategoryTheory.Pseudofunctor.CoGrothendieck.homMk_fiber AlgebraicGeometry.RiemannForm.ofUnitPt_toUnitPt AlgebraicGeometry.RiemannForm.toUnitPt_coe AlgebraicGeometry.RiemannForm.toUnitPt_ofUnitPt AlgebraicGeometry.RiemannForm.ofUnitPt_coe GoodReductionJacobian.RelativeGroupLaw.AlgPoints.ofPoint_toPoint GoodReductionJacobian.RelativeGroupLaw.AlgPoints.toPoint_map_coe GoodReductionJacobian.RelativeGroupLaw.AlgPoints.torsionByEquiv_symm_apply_coe GoodReductionJacobian.RelativeGroupLaw.AlgPoints.toPoint_ofPoint GoodReductionJacobian.RelativeGroupLaw.AlgPoints.torsionByEquiv_apply_coe GoodReductionJacobian.RelativeGroupLaw.AlgPoints.equivPoint_symm_apply GoodReductionJacobian.RelativeGroupLaw.AlgPoints.mapPoint_coe GoodReductionJacobian.RelativeGroupLaw.AlgPoints.toPoint_smul_coe GoodReductionJacobian.RelativeGroupLaw.AlgPoints.equivPoint_apply NeronModelInfra.schemeHomOverNpow_succ NeronModelInfra.schemeHomOverNpow_zero NeronModelInfra.NeronModelPropertyBundle.endExtensionEquiv_symm_restrict NeronModelInfra.schemeHomOverComp_id_left
attribute [-simp] NeronModelInfra.schemeHomOverComp_id_right NeronModelInfra.schemeHomOverId_coe NeronModelInfra.NeronModelPropertyBundle.endExtensionEquiv_apply NeronModelInfra.NeronModelPropertyBundle.restrict_endExtensionEquiv_symm NeronModelInfra.schemeHomOverComp_coe TateModule.smul_apply TateModule.coe_mulP TateModule.proj_apply TateModule.coe_add TateModule.coe_sub WeierstrassCurve.tateModuleRepOfBasis_V TateModule.coe_zero TateModule.rep_apply WeierstrassCurve.tateModuleRep_V WeierstrassCurve.tateModuleRepOfBasis_ρ_apply GaloisRep.padicIntToRingLevel_apply TateModule.coe_neg WeierstrassCurve.tateModuleRep_ρ_apply GaloisRepAdic.mk.injEq GaloisRepAdic.mk.sizeOf_spec GaloisRepAdic.Equiv.mk.sizeOf_spec GaloisRepAdic.Equiv.mk.injEq ResidualGaloisRep.mk.sizeOf_spec ResidualGaloisRep.mk.injEq WeierstrassCurve.Affine.Point.galoisRepModuleEnd_apply FreyPackage.mk.sizeOf_spec FreyPackage.mk.injEq ResidualGaloisRep.Equiv.mk.sizeOf_spec ResidualGaloisRep.Equiv.mk.injEq

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation
open scoped BigOperators

theorem AlgebraicGeometry.Polarisation.ThetaPt.exists_pt_eq_comp_act_eq_of_isIdempotentElem_of_sum_eq_one
    {S : Type} [CommRing S] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of S)) (L : RelativeGroupLaw S f)
    (𝓛 : A.Modules) {R : Type} [CommRing R] (t : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of S))
    {m : ℕ} (ε : Fin m → R) (hε : ∀ j, IsIdempotentElem (ε j)) (hsum : ∑ j, ε j = 1)
    (horth : ∀ j l, j ≠ l → ε j * ε l = 0)
    (b : ∀ j, pullback f (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away (ε j)))) ≫ t) ⟶ pullback f t)
    (hb₁ : ∀ j, b j ≫ pullback.fst f t =
      pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away (ε j)))) ≫ t))
    (hb₂ : ∀ j, b j ≫ pullback.snd f t =
      pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away (ε j)))) ≫ t) ≫
        Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away (ε j)))))
    (c : ∀ j, (Scheme.Modules.pullback (b j)).obj ((Scheme.Modules.pullback (pullback.fst f t)).obj 𝓛) ≅
      (Scheme.Modules.pullback
        (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away (ε j)))) ≫ t))).obj 𝓛)
    (θ' : ∀ j, ThetaPt f L 𝓛 (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away (ε j)))) ≫ t)) :
    ∃ θ : ThetaPt f L 𝓛 t,
      (∀ j, (θ' j).pt.1 = Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away (ε j)))) ≫ θ.pt.1) ∧
      (∀ j (s : Γ((Scheme.Modules.pullback (pullback.fst f t)).obj 𝓛, ⊤)),
        (θ' j).act ((c j).hom.app ⊤ (Scheme.Modules.pullbackLocalSection (b j) s :
            Γ((Scheme.Modules.pullback (b j)).obj ((Scheme.Modules.pullback (pullback.fst f t)).obj 𝓛), ⊤))) =
          (c j).hom.app ⊤ (Scheme.Modules.pullbackLocalSection (b j) (θ.act s) :
            Γ((Scheme.Modules.pullback (b j)).obj ((Scheme.Modules.pullback (pullback.fst f t)).obj 𝓛), ⊤))) ∧
      (∀ s s' : Γ((Scheme.Modules.pullback (pullback.fst f t)).obj 𝓛, ⊤),
        (∀ j, (θ' j).act ((c j).hom.app ⊤ (Scheme.Modules.pullbackLocalSection (b j) s :
            Γ((Scheme.Modules.pullback (b j)).obj ((Scheme.Modules.pullback (pullback.fst f t)).obj 𝓛), ⊤))) =
          (c j).hom.app ⊤ (Scheme.Modules.pullbackLocalSection (b j) s' :
            Γ((Scheme.Modules.pullback (b j)).obj ((Scheme.Modules.pullback (pullback.fst f t)).obj 𝓛), ⊤))) →
        θ.act s = s') := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Polarisation_ThetaPt_exists_pt_eq_comp_act_eq_of_isIdempotentElem_of_sum_eq_one.solution
end
