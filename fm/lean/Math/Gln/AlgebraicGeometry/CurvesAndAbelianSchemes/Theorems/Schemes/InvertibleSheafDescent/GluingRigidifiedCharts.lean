import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ModuleDescent.OpenCoverEssentiallySurjective
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AbelianSchemes.PolarisedAbelianScheme
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Gluing.ChartOverlapPullback
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.RelativePicard.Functor
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.InvertibleSheaf.IsoOfLocallyIsoRigidified
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.InvertibleSheaf.EndomorphismIsScalar
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ModulePullback.ScalarEndomorphism
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.InvertibleSheaf.FaithfulScalarAction
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.InvertibleSheaf.RigidifiedIsoUnique
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ModulePullback.TrivializationCompatibility
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_Modules_exists_forall_pullback_iso_of_cocycle

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

universe u

namespace ModuleCocycleGluing

noncomputable abbrev Mdl : Pseudofunctor (LocallyDiscrete Scheme.{u}ᵒᵖ) Cat :=
  (AlgebraicGeometry.Scheme.Modules.pseudofunctor.{u}).comp Bicategory.Adj.forget₁

theorem Mdl_keyMC {a b d : LocallyDiscrete Scheme.{u}ᵒᵖ} (u' : a ⟶ b) (v' : b ⟶ d) (M : Mdl.obj a) :
    (Mdl.mapComp' u' v' (u' ≫ v') rfl).hom.toNatTrans.app M = (Mdl.mapComp u' v').hom.toNatTrans.app M := by
  rw [Pseudofunctor.mapComp'_eq_mapComp]

theorem Mdl_keyMC_inv {a b d : LocallyDiscrete Scheme.{u}ᵒᵖ} (u' : a ⟶ b) (v' : b ⟶ d) (M : Mdl.obj a) :
    (Mdl.mapComp' u' v' (u' ≫ v') rfl).inv.toNatTrans.app M = (Mdl.mapComp u' v').inv.toNatTrans.app M := by
  rw [Pseudofunctor.mapComp'_eq_mapComp]

theorem Mdl_mapComp'_hom_app {X₀ X₁ Y : Scheme.{u}} (f : X₀ ⟶ X₁) (g : X₁ ⟶ Y) (L : Y.Modules)
    (fg : X₀ ⟶ Y) (hfg : f ≫ g = fg) :
    (Mdl.mapComp' g.op.toLoc f.op.toLoc fg.op.toLoc (by rw [← hfg]; rfl)).hom.toNatTrans.app L =
    (Scheme.Modules.pullbackCongr hfg.symm).hom.app L ≫ (Scheme.Modules.pullbackComp f g).inv.app L := by
  subst hfg
  simp only [Scheme.Modules.pullbackCongr, eqToIso_refl, Iso.refl_hom, NatTrans.id_app, Category.id_comp]
  exact Mdl_keyMC g.op.toLoc f.op.toLoc L

theorem Mdl_mapComp'_inv_app {X₀ X₁ Y : Scheme.{u}} (f : X₀ ⟶ X₁) (g : X₁ ⟶ Y) (L : Y.Modules)
    (fg : X₀ ⟶ Y) (hfg : f ≫ g = fg) :
    (Mdl.mapComp' g.op.toLoc f.op.toLoc fg.op.toLoc (by rw [← hfg]; rfl)).inv.toNatTrans.app L =
    (Scheme.Modules.pullbackComp f g).hom.app L ≫ (Scheme.Modules.pullbackCongr hfg).hom.app L := by
  subst hfg
  simp only [Scheme.Modules.pullbackCongr, eqToIso_refl, Iso.refl_hom, NatTrans.id_app, Category.comp_id]
  exact Mdl_keyMC_inv g.op.toLoc f.op.toLoc L

theorem pullHom_eq {Z' Z X₁ X₂ : Scheme.{u}} (e : Z' ⟶ Z) (f₁ : Z ⟶ X₁) (f₂ : Z ⟶ X₂)
    (M₁ : X₁.Modules) (M₂ : X₂.Modules)
    (φ : (Scheme.Modules.pullback f₁).obj M₁ ⟶ (Scheme.Modules.pullback f₂).obj M₂) :
    Pseudofunctor.LocallyDiscreteOpToCat.pullHom (F := Mdl)
        (X₁ := X₁) (X₂ := X₂) (M₁ := M₁) (M₂ := M₂) (f₁ := f₁) (f₂ := f₂) φ e (e ≫ f₁) (e ≫ f₂) rfl rfl =
      (Scheme.Modules.pullbackComp e f₁).inv.app M₁ ≫ (Scheme.Modules.pullback e).map φ ≫
        (Scheme.Modules.pullbackComp e f₂).hom.app M₂ := by
  dsimp only [Pseudofunctor.LocallyDiscreteOpToCat.pullHom]
  rw [Mdl_mapComp'_hom_app e f₁ M₁ (e ≫ f₁) rfl, Mdl_mapComp'_inv_app e f₂ M₂ (e ≫ f₂) rfl]
  simp only [Scheme.Modules.pullbackCongr, eqToIso_refl, Iso.refl_hom, NatTrans.id_app, Category.id_comp,
    Category.comp_id]
  rfl

theorem pullHom_transport {Z' Z X₁ X₂ : Scheme.{u}} (e : Z' ⟶ Z) (f₁ : Z ⟶ X₁) (f₂ : Z ⟶ X₂)
    (M₁ : X₁.Modules) (M₂ : X₂.Modules)
    (φ : (Scheme.Modules.pullback f₁).obj M₁ ⟶ (Scheme.Modules.pullback f₂).obj M₂)
    (a : Z' ⟶ X₁) (b : Z' ⟶ X₂) (ha : e ≫ f₁ = a) (hb : e ≫ f₂ = b) :
    Pseudofunctor.LocallyDiscreteOpToCat.pullHom (F := Mdl)
        (X₁ := X₁) (X₂ := X₂) (M₁ := M₁) (M₂ := M₂) (f₁ := f₁) (f₂ := f₂) φ e a b ha hb =
      eqToHom (congrArg (fun k => (Scheme.Modules.pullback k).obj M₁) ha.symm) ≫
      ((Scheme.Modules.pullbackComp e f₁).inv.app M₁ ≫ (Scheme.Modules.pullback e).map φ ≫
        (Scheme.Modules.pullbackComp e f₂).hom.app M₂) ≫
      eqToHom (congrArg (fun k => (Scheme.Modules.pullback k).obj M₂) hb) := by
  subst ha hb
  rw [pullHom_eq]
  simp

theorem pullHom_congr {Z' Z X₁ X₂ : Scheme.{u}} {e e' : Z' ⟶ Z} (he : e = e') (f₁ : Z ⟶ X₁) (f₂ : Z ⟶ X₂)
    (M₁ : X₁.Modules) (M₂ : X₂.Modules)
    (φ : (Scheme.Modules.pullback f₁).obj M₁ ⟶ (Scheme.Modules.pullback f₂).obj M₂)
    (a : Z' ⟶ X₁) (b : Z' ⟶ X₂) (ha : e ≫ f₁ = a) (hb : e ≫ f₂ = b) (ha' : e' ≫ f₁ = a) (hb' : e' ≫ f₂ = b) :
    Pseudofunctor.LocallyDiscreteOpToCat.pullHom (F := Mdl)
        (X₁ := X₁) (X₂ := X₂) (M₁ := M₁) (M₂ := M₂) (f₁ := f₁) (f₂ := f₂) φ e a b ha hb =
    Pseudofunctor.LocallyDiscreteOpToCat.pullHom (F := Mdl)
        (X₁ := X₁) (X₂ := X₂) (M₁ := M₁) (M₂ := M₂) (f₁ := f₁) (f₂ := f₂) φ e' a b ha' hb' := by
  subst he; rfl

theorem pullbackCongr_hom_app {X Y : Scheme.{u}} {f g : X ⟶ Y} (h : f = g) (M : Y.Modules) :
    (Scheme.Modules.pullbackCongr h).hom.app M = eqToHom (congrArg (fun k => (Scheme.Modules.pullback k).obj M) h) := by
  subst h; simp [Scheme.Modules.pullbackCongr]

theorem pullbackCongr_inv_app {X Y : Scheme.{u}} {f g : X ⟶ Y} (h : f = g) (M : Y.Modules) :
    (Scheme.Modules.pullbackCongr h).inv.app M = eqToHom (congrArg (fun k => (Scheme.Modules.pullback k).obj M) h.symm) := by
  subst h; simp [Scheme.Modules.pullbackCongr]

section Datum

variable {Y : Scheme.{u}} {I : Type u} {X : I → Scheme.{u}} (ι : ∀ i, X i ⟶ Y)
  (M : ∀ i, (X i).Modules)
  (φ : ∀ i j : I,
      (Scheme.Modules.pullback (Limits.pullback.fst (ι i) (ι j))).obj (M i) ≅
        (Scheme.Modules.pullback (Limits.pullback.snd (ι i) (ι j))).obj (M j))

noncomputable def homD (i₁ i₂ : I) {T : Scheme.{u}} (f₁ : T ⟶ X i₁) (f₂ : T ⟶ X i₂) (w : f₁ ≫ ι i₁ = f₂ ≫ ι i₂) :
    (Scheme.Modules.pullback f₁).obj (M i₁) ⟶ (Scheme.Modules.pullback f₂).obj (M i₂) :=
  Pseudofunctor.LocallyDiscreteOpToCat.pullHom (F := Mdl) (X₁ := X i₁) (X₂ := X i₂) (M₁ := M i₁) (M₂ := M i₂)
    (f₁ := Limits.pullback.fst (ι i₁) (ι i₂)) (f₂ := Limits.pullback.snd (ι i₁) (ι i₂)) (φ i₁ i₂).hom
    (Limits.pullback.lift f₁ f₂ w) f₁ f₂ (Limits.pullback.lift_fst _ _ _) (Limits.pullback.lift_snd _ _ _)

theorem descentHom_pullHom (i₁ i₂ : I) {T T' : Scheme.{u}} (f₁ : T ⟶ X i₁) (f₂ : T ⟶ X i₂) (w : f₁ ≫ ι i₁ = f₂ ≫ ι i₂)
    (g : T' ⟶ T) (gf₁ : T' ⟶ X i₁) (gf₂ : T' ⟶ X i₂) (hgf₁ : g ≫ f₁ = gf₁) (hgf₂ : g ≫ f₂ = gf₂)
    (w' : gf₁ ≫ ι i₁ = gf₂ ≫ ι i₂) :
    Pseudofunctor.LocallyDiscreteOpToCat.pullHom (F := Mdl) (X₁ := X i₁) (X₂ := X i₂) (M₁ := M i₁) (M₂ := M i₂)
      (f₁ := f₁) (f₂ := f₂) (homD ι M φ i₁ i₂ f₁ f₂ w) g gf₁ gf₂ hgf₁ hgf₂ = homD ι M φ i₁ i₂ gf₁ gf₂ w' := by
  unfold homD
  rw [Pseudofunctor.LocallyDiscreteOpToCat.pullHom_pullHom]
  apply pullHom_congr
  apply Limits.pullback.hom_ext
  · rw [Category.assoc, Limits.pullback.lift_fst, Limits.pullback.lift_fst, hgf₁]
  · rw [Category.assoc, Limits.pullback.lift_snd, Limits.pullback.lift_snd, hgf₂]

noncomputable def ΘIso (i j : I) {T : Scheme.{u}} (π : T ⟶ Limits.pullback (ι i) (ι j)) :
    (Scheme.Modules.pullback (π ≫ Limits.pullback.fst (ι i) (ι j))).obj (M i) ≅
      (Scheme.Modules.pullback (π ≫ Limits.pullback.snd (ι i) (ι j))).obj (M j) :=
  ((Scheme.Modules.pullbackComp π (Limits.pullback.fst (ι i) (ι j))).app (M i)).symm ≪≫
    (Scheme.Modules.pullback π).mapIso (φ i j) ≪≫
    (Scheme.Modules.pullbackComp π (Limits.pullback.snd (ι i) (ι j))).app (M j)

noncomputable def Θ (i j : I) {T : Scheme.{u}} (π : T ⟶ Limits.pullback (ι i) (ι j)) :
    (Scheme.Modules.pullback (π ≫ Limits.pullback.fst (ι i) (ι j))).obj (M i) ⟶
      (Scheme.Modules.pullback (π ≫ Limits.pullback.snd (ι i) (ι j))).obj (M j) :=
  (ΘIso ι M φ i j π).hom

theorem Θ_def (i j : I) {T : Scheme.{u}} (π : T ⟶ Limits.pullback (ι i) (ι j)) :
    Θ ι M φ i j π =
      (Scheme.Modules.pullbackComp π (Limits.pullback.fst (ι i) (ι j))).inv.app (M i) ≫
        (Scheme.Modules.pullback π).map (φ i j).hom ≫
        (Scheme.Modules.pullbackComp π (Limits.pullback.snd (ι i) (ι j))).hom.app (M j) := rfl

theorem Θ_eq_pullHom (i j : I) {T : Scheme.{u}} (π : T ⟶ Limits.pullback (ι i) (ι j)) :
    Θ ι M φ i j π =
      Pseudofunctor.LocallyDiscreteOpToCat.pullHom (F := Mdl) (X₁ := X i) (X₂ := X j) (M₁ := M i) (M₂ := M j)
        (f₁ := Limits.pullback.fst (ι i) (ι j)) (f₂ := Limits.pullback.snd (ι i) (ι j)) (φ i j).hom
        π (π ≫ Limits.pullback.fst (ι i) (ι j)) (π ≫ Limits.pullback.snd (ι i) (ι j)) rfl rfl := by
  rw [pullHom_eq, Θ_def]

scoped instance (i j : I) {T : Scheme.{u}} (π : T ⟶ Limits.pullback (ι i) (ι j)) : IsIso (Θ ι M φ i j π) :=
  (ΘIso ι M φ i j π).isIso_hom

theorem descentHom_eq (i₁ i₂ : I) {T : Scheme.{u}} (f₁ : T ⟶ X i₁) (f₂ : T ⟶ X i₂) (w : f₁ ≫ ι i₁ = f₂ ≫ ι i₂) :
    homD ι M φ i₁ i₂ f₁ f₂ w =
      eqToHom (congrArg (fun k => (Scheme.Modules.pullback k).obj (M i₁)) (Limits.pullback.lift_fst f₁ f₂ w).symm) ≫
        Θ ι M φ i₁ i₂ (Limits.pullback.lift f₁ f₂ w) ≫
        eqToHom (congrArg (fun k => (Scheme.Modules.pullback k).obj (M i₂)) (Limits.pullback.lift_snd f₁ f₂ w)) := by
  unfold homD
  rw [pullHom_transport, Θ_def]

def Cocycle : Prop :=
  ∀ (i j l : I) (T : Scheme.{u})
      (π₁₂ : T ⟶ Limits.pullback (ι i) (ι j)) (π₂₃ : T ⟶ Limits.pullback (ι j) (ι l)) (π₁₃ : T ⟶ Limits.pullback (ι i) (ι l))
      (h₂ : π₁₂ ≫ Limits.pullback.snd (ι i) (ι j) = π₂₃ ≫ Limits.pullback.fst (ι j) (ι l))
      (h₁ : π₁₃ ≫ Limits.pullback.fst (ι i) (ι l) = π₁₂ ≫ Limits.pullback.fst (ι i) (ι j))
      (h₃ : π₁₃ ≫ Limits.pullback.snd (ι i) (ι l) = π₂₃ ≫ Limits.pullback.snd (ι j) (ι l)),
      ((Scheme.Modules.pullbackComp π₁₂ (Limits.pullback.fst (ι i) (ι j))).app (M i)).symm ≪≫
          (Scheme.Modules.pullback π₁₂).mapIso (φ i j) ≪≫
          (Scheme.Modules.pullbackComp π₁₂ (Limits.pullback.snd (ι i) (ι j))).app (M j) ≪≫
          (Scheme.Modules.pullbackCongr h₂).app (M j) ≪≫
          ((Scheme.Modules.pullbackComp π₂₃ (Limits.pullback.fst (ι j) (ι l))).app (M j)).symm ≪≫
          (Scheme.Modules.pullback π₂₃).mapIso (φ j l) ≪≫
          (Scheme.Modules.pullbackComp π₂₃ (Limits.pullback.snd (ι j) (ι l))).app (M l) ≪≫
          (Scheme.Modules.pullbackCongr h₃.symm).app (M l)
        = (Scheme.Modules.pullbackCongr h₁.symm).app (M i) ≪≫
          ((Scheme.Modules.pullbackComp π₁₃ (Limits.pullback.fst (ι i) (ι l))).app (M i)).symm ≪≫
          (Scheme.Modules.pullback π₁₃).mapIso (φ i l) ≪≫
          (Scheme.Modules.pullbackComp π₁₃ (Limits.pullback.snd (ι i) (ι l))).app (M l)

theorem cocycle_hom (hc : Cocycle ι M φ) (i j l : I) (T : Scheme.{u})
    (π₁₂ : T ⟶ Limits.pullback (ι i) (ι j)) (π₂₃ : T ⟶ Limits.pullback (ι j) (ι l)) (π₁₃ : T ⟶ Limits.pullback (ι i) (ι l))
    (h₂ : π₁₂ ≫ Limits.pullback.snd (ι i) (ι j) = π₂₃ ≫ Limits.pullback.fst (ι j) (ι l))
    (h₁ : π₁₃ ≫ Limits.pullback.fst (ι i) (ι l) = π₁₂ ≫ Limits.pullback.fst (ι i) (ι j))
    (h₃ : π₁₃ ≫ Limits.pullback.snd (ι i) (ι l) = π₂₃ ≫ Limits.pullback.snd (ι j) (ι l)) :
    Θ ι M φ i j π₁₂ ≫ eqToHom (congrArg (fun k => (Scheme.Modules.pullback k).obj (M j)) h₂) ≫
      Θ ι M φ j l π₂₃ ≫ eqToHom (congrArg (fun k => (Scheme.Modules.pullback k).obj (M l)) h₃.symm) =
    eqToHom (congrArg (fun k => (Scheme.Modules.pullback k).obj (M i)) h₁.symm) ≫ Θ ι M φ i l π₁₃ := by
  have h := congrArg Iso.hom (hc i j l T π₁₂ π₂₃ π₁₃ h₂ h₁ h₃)
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Iso.app_hom, Iso.app_inv,
    pullbackCongr_hom_app] at h
  simp only [Θ_def, Category.assoc]
  exact h

end Datum

end ModuleCocycleGluing
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_Scheme_Modules_exists_forall_pullback_iso_of_cocycle.ModuleCocycleGluing"

namespace ModuleCocycleGluing

section Datum2

variable {Y : Scheme.{u}} {I : Type u} {X : I → Scheme.{u}} (ι : ∀ i, X i ⟶ Y)
  (M : ∀ i, (X i).Modules)
  (φ : ∀ i j : I,
      (Scheme.Modules.pullback (Limits.pullback.fst (ι i) (ι j))).obj (M i) ≅
        (Scheme.Modules.pullback (Limits.pullback.snd (ι i) (ι j))).obj (M j))

theorem descentHom_self (hc : Cocycle ι M φ) (i : I) {T : Scheme.{u}} (g : T ⟶ X i) (w : g ≫ ι i = g ≫ ι i) :
    homD ι M φ i i g g w = 𝟙 _ := by
  rw [descentHom_eq]
  have e₁ : Limits.pullback.lift g g w ≫ Limits.pullback.fst (ι i) (ι i) = g := Limits.pullback.lift_fst _ _ _
  have e₂ : Limits.pullback.lift g g w ≫ Limits.pullback.snd (ι i) (ι i) = g := Limits.pullback.lift_snd _ _ _
  have h₂ : Limits.pullback.lift g g w ≫ Limits.pullback.snd (ι i) (ι i) =
      Limits.pullback.lift g g w ≫ Limits.pullback.fst (ι i) (ι i) := e₂.trans e₁.symm
  have hc' := cocycle_hom ι M φ hc i i i T (Limits.pullback.lift g g w) (Limits.pullback.lift g g w)
    (Limits.pullback.lift g g w) h₂ rfl rfl
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at hc'
  have hA : Θ ι M φ i i (Limits.pullback.lift g g w) ≫
      eqToHom (congrArg (fun k => (Scheme.Modules.pullback k).obj (M i)) h₂) = 𝟙 _ := by
    rw [← cancel_mono (Θ ι M φ i i (Limits.pullback.lift g g w)), Category.assoc, Category.id_comp]
    exact hc'
  have split : eqToHom (congrArg (fun k => (Scheme.Modules.pullback k).obj (M i)) e₂) =
      eqToHom (congrArg (fun k => (Scheme.Modules.pullback k).obj (M i)) h₂) ≫
      eqToHom (congrArg (fun k => (Scheme.Modules.pullback k).obj (M i)) e₁) := by
    rw [eqToHom_trans]
  rw [split, ← Category.assoc (Θ ι M φ i i _), hA, Category.id_comp, eqToHom_trans, eqToHom_refl]

theorem descentHom_comp (hc : Cocycle ι M φ) {i₁ i₂ i₃ : I} {T : Scheme.{u}} (f₁ : T ⟶ X i₁) (f₂ : T ⟶ X i₂) (f₃ : T ⟶ X i₃)
    (w₁₂ : f₁ ≫ ι i₁ = f₂ ≫ ι i₂) (w₂₃ : f₂ ≫ ι i₂ = f₃ ≫ ι i₃) (w₁₃ : f₁ ≫ ι i₁ = f₃ ≫ ι i₃) :
    homD ι M φ i₁ i₂ f₁ f₂ w₁₂ ≫ homD ι M φ i₂ i₃ f₂ f₃ w₂₃ = homD ι M φ i₁ i₃ f₁ f₃ w₁₃ := by
  rw [descentHom_eq, descentHom_eq, descentHom_eq]
  have a₁ : Limits.pullback.lift f₁ f₂ w₁₂ ≫ Limits.pullback.fst (ι i₁) (ι i₂) = f₁ := Limits.pullback.lift_fst _ _ _
  have a₂ : Limits.pullback.lift f₁ f₂ w₁₂ ≫ Limits.pullback.snd (ι i₁) (ι i₂) = f₂ := Limits.pullback.lift_snd _ _ _
  have b₁ : Limits.pullback.lift f₂ f₃ w₂₃ ≫ Limits.pullback.fst (ι i₂) (ι i₃) = f₂ := Limits.pullback.lift_fst _ _ _
  have b₂ : Limits.pullback.lift f₂ f₃ w₂₃ ≫ Limits.pullback.snd (ι i₂) (ι i₃) = f₃ := Limits.pullback.lift_snd _ _ _
  have c₁ : Limits.pullback.lift f₁ f₃ w₁₃ ≫ Limits.pullback.fst (ι i₁) (ι i₃) = f₁ := Limits.pullback.lift_fst _ _ _
  have c₂ : Limits.pullback.lift f₁ f₃ w₁₃ ≫ Limits.pullback.snd (ι i₁) (ι i₃) = f₃ := Limits.pullback.lift_snd _ _ _
  have hc' := cocycle_hom ι M φ hc i₁ i₂ i₃ T (Limits.pullback.lift f₁ f₂ w₁₂) (Limits.pullback.lift f₂ f₃ w₂₃)
    (Limits.pullback.lift f₁ f₃ w₁₃) (a₂.trans b₁.symm) (c₁.trans a₁.symm) (c₂.trans b₂.symm)
  have key : Θ ι M φ i₁ i₂ (Limits.pullback.lift f₁ f₂ w₁₂) ≫
      eqToHom (congrArg (fun k => (Scheme.Modules.pullback k).obj (M i₂)) (a₂.trans b₁.symm)) ≫
      Θ ι M φ i₂ i₃ (Limits.pullback.lift f₂ f₃ w₂₃) =
      eqToHom (congrArg (fun k => (Scheme.Modules.pullback k).obj (M i₁)) (c₁.trans a₁.symm).symm) ≫
      Θ ι M φ i₁ i₃ (Limits.pullback.lift f₁ f₃ w₁₃) ≫
      eqToHom (congrArg (fun k => (Scheme.Modules.pullback k).obj (M i₃)) (c₂.trans b₂.symm)) := by
    have := hc' =≫ eqToHom (congrArg (fun k => (Scheme.Modules.pullback k).obj (M i₃)) (c₂.trans b₂.symm))
    simpa only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] using this
  simp only [Category.assoc]
  rw [eqToHom_trans_assoc, reassoc_of% key]
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]

theorem descentHom_fst_snd (i j : I) (w : Limits.pullback.fst (ι i) (ι j) ≫ ι i = Limits.pullback.snd (ι i) (ι j) ≫ ι j) :
    homD ι M φ i j (Limits.pullback.fst (ι i) (ι j)) (Limits.pullback.snd (ι i) (ι j)) w = (φ i j).hom := by
  unfold homD
  have h1 : Limits.pullback.lift (Limits.pullback.fst (ι i) (ι j)) (Limits.pullback.snd (ι i) (ι j)) w = 𝟙 _ := by
    apply Limits.pullback.hom_ext <;> simp
  rw [pullHom_congr h1 _ _ _ _ _ _ _ _ _ (Category.id_comp _) (Category.id_comp _)]
  exact Pseudofunctor.LocallyDiscreteOpToCat.pullHom_id _

noncomputable def datum (hc : Cocycle ι M φ) : (Mdl.{u}).DescentData ι where
  obj := M
  hom T q i₁ i₂ f₁ f₂ hf₁ hf₂ := homD ι M φ i₁ i₂ f₁ f₂ (hf₁.trans hf₂.symm)
  pullHom_hom T' T g q q' hq i₁ i₂ f₁ f₂ hf₁ hf₂ gf₁ gf₂ hgf₁ hgf₂ :=
    descentHom_pullHom ι M φ i₁ i₂ f₁ f₂ _ g gf₁ gf₂ hgf₁ hgf₂ _
  hom_self T q i g hg := descentHom_self ι M φ hc i g _
  hom_comp T q i₁ i₂ i₃ f₁ f₂ f₃ hf₁ hf₂ hf₃ := descentHom_comp ι M φ hc f₁ f₂ f₃ _ _ _

theorem ofObj_hom_eq (Mg : Y.Modules) ⦃Z : Scheme.{u}⦄ (q : Z ⟶ Y) ⦃i j : I⦄ (f₁ : Z ⟶ X i) (f₂ : Z ⟶ X j)
    (hf₁ : f₁ ≫ ι i = q) (hf₂ : f₂ ≫ ι j = q) :
    ((Mdl.toDescentData ι).obj Mg).hom q f₁ f₂ hf₁ hf₂ =
      ((Scheme.Modules.pullbackComp f₁ (ι i)).hom.app Mg ≫ (Scheme.Modules.pullbackCongr hf₁).hom.app Mg) ≫
        (Scheme.Modules.pullbackCongr hf₂.symm).hom.app Mg ≫ (Scheme.Modules.pullbackComp f₂ (ι j)).inv.app Mg := by
  rw [← Mdl_mapComp'_inv_app f₁ (ι i) Mg q hf₁, ← Mdl_mapComp'_hom_app f₂ (ι j) Mg q hf₂]
  rfl

end Datum2
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_Scheme_Modules_exists_forall_pullback_iso_of_cocycle.ModuleCocycleGluing"

end ModuleCocycleGluing
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_Scheme_Modules_exists_forall_pullback_iso_of_cocycle.ModuleCocycleGluing"

open ModuleCocycleGluing in
theorem solution
    {Y : Scheme.{u}} {I : Type u} {X : I → Scheme.{u}} (ι : ∀ i, X i ⟶ Y) [∀ i, IsOpenImmersion (ι i)]
    (hι : ∀ y : ↥Y, ∃ (i : I) (x : ↥(X i)), (ι i).base x = y)
    (M : ∀ i, (X i).Modules)
    (φ : ∀ i j : I,
      (Scheme.Modules.pullback (Limits.pullback.fst (ι i) (ι j))).obj (M i) ≅
        (Scheme.Modules.pullback (Limits.pullback.snd (ι i) (ι j))).obj (M j))
    (hcocycle : ∀ (i j l : I) (T : Scheme.{u})
      (π₁₂ : T ⟶ Limits.pullback (ι i) (ι j)) (π₂₃ : T ⟶ Limits.pullback (ι j) (ι l)) (π₁₃ : T ⟶ Limits.pullback (ι i) (ι l))
      (h₂ : π₁₂ ≫ Limits.pullback.snd (ι i) (ι j) = π₂₃ ≫ Limits.pullback.fst (ι j) (ι l))
      (h₁ : π₁₃ ≫ Limits.pullback.fst (ι i) (ι l) = π₁₂ ≫ Limits.pullback.fst (ι i) (ι j))
      (h₃ : π₁₃ ≫ Limits.pullback.snd (ι i) (ι l) = π₂₃ ≫ Limits.pullback.snd (ι j) (ι l)),

      ((Scheme.Modules.pullbackComp π₁₂ (Limits.pullback.fst (ι i) (ι j))).app (M i)).symm ≪≫
          (Scheme.Modules.pullback π₁₂).mapIso (φ i j) ≪≫
          (Scheme.Modules.pullbackComp π₁₂ (Limits.pullback.snd (ι i) (ι j))).app (M j) ≪≫
          (Scheme.Modules.pullbackCongr h₂).app (M j) ≪≫
          ((Scheme.Modules.pullbackComp π₂₃ (Limits.pullback.fst (ι j) (ι l))).app (M j)).symm ≪≫
          (Scheme.Modules.pullback π₂₃).mapIso (φ j l) ≪≫
          (Scheme.Modules.pullbackComp π₂₃ (Limits.pullback.snd (ι j) (ι l))).app (M l) ≪≫
          (Scheme.Modules.pullbackCongr h₃.symm).app (M l)
        = (Scheme.Modules.pullbackCongr h₁.symm).app (M i) ≪≫
          ((Scheme.Modules.pullbackComp π₁₃ (Limits.pullback.fst (ι i) (ι l))).app (M i)).symm ≪≫
          (Scheme.Modules.pullback π₁₃).mapIso (φ i l) ≪≫
          (Scheme.Modules.pullbackComp π₁₃ (Limits.pullback.snd (ι i) (ι l))).app (M l)) :
    ∃ (Mg : Y.Modules) (ψ : ∀ i, (Scheme.Modules.pullback (ι i)).obj Mg ≅ M i),
      ∀ i j : I,
        ((Scheme.Modules.pullbackComp (Limits.pullback.fst (ι i) (ι j)) (ι i)).app Mg).symm ≪≫
            (Scheme.Modules.pullback (Limits.pullback.fst (ι i) (ι j))).mapIso (ψ i) ≪≫ φ i j =
          (Scheme.Modules.pullbackCongr
              (Limits.pullback.condition : Limits.pullback.fst (ι i) (ι j) ≫ ι i = Limits.pullback.snd (ι i) (ι j) ≫ ι j)).app Mg ≪≫
            ((Scheme.Modules.pullbackComp (Limits.pullback.snd (ι i) (ι j)) (ι j)).app Mg).symm ≪≫
            (Scheme.Modules.pullback (Limits.pullback.snd (ι i) (ι j))).mapIso (ψ j) := by
  have hc : Cocycle ι M φ := hcocycle
  let D : (Mdl.{u}).DescentData ι := datum ι M φ hc
  haveI hsurj : ((Mdl.{u}).toDescentData ι).EssSurj :=
    AlgebraicGeometry.Scheme.Modules.toDescentData_essSurj_of_openCover ι
      (fun y => by obtain ⟨i, x, hx⟩ := hι y; exact ⟨i, x, hx⟩)
  let Mg : Y.Modules := ((Mdl.{u}).toDescentData ι).objPreimage D
  let e : ((Mdl.{u}).toDescentData ι).obj Mg ≅ D := ((Mdl.{u}).toDescentData ι).objObjPreimageIso D
  have hhi : ∀ i, e.hom.hom i ≫ e.inv.hom i = 𝟙 _ := fun i => by
    have := Pseudofunctor.DescentData.comp_hom e.hom e.inv i
    rw [e.hom_inv_id, Pseudofunctor.DescentData.id_hom] at this
    exact this.symm
  have hih : ∀ i, e.inv.hom i ≫ e.hom.hom i = 𝟙 _ := fun i => by
    have := Pseudofunctor.DescentData.comp_hom e.inv e.hom i
    rw [e.inv_hom_id, Pseudofunctor.DescentData.id_hom] at this
    exact this.symm
  let ψ : ∀ i, (Scheme.Modules.pullback (ι i)).obj Mg ≅ M i := fun i => ⟨e.hom.hom i, e.inv.hom i, hhi i, hih i⟩
  refine ⟨Mg, ψ, fun i j => Iso.ext ?_⟩
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Iso.app_inv, Functor.mapIso_hom]
  have hcomm := e.hom.comm (Limits.pullback.fst (ι i) (ι j) ≫ ι i) (Limits.pullback.fst (ι i) (ι j))
    (Limits.pullback.snd (ι i) (ι j)) rfl Limits.pullback.condition.symm

  have hD : D.hom (Limits.pullback.fst (ι i) (ι j) ≫ ι i) (Limits.pullback.fst (ι i) (ι j)) (Limits.pullback.snd (ι i) (ι j))
      rfl Limits.pullback.condition.symm = (φ i j).hom := descentHom_fst_snd ι M φ i j _
  rw [hD, ofObj_hom_eq] at hcomm

  change (Scheme.Modules.pullback (Limits.pullback.fst (ι i) (ι j))).map (e.hom.hom i) ≫ (φ i j).hom =
      ((Scheme.Modules.pullbackComp (Limits.pullback.fst (ι i) (ι j)) (ι i)).hom.app Mg ≫
        (Scheme.Modules.pullbackCongr (rfl : Limits.pullback.fst (ι i) (ι j) ≫ ι i = _)).hom.app Mg) ≫
      (Scheme.Modules.pullbackCongr Limits.pullback.condition.symm.symm).hom.app Mg ≫
      (Scheme.Modules.pullbackComp (Limits.pullback.snd (ι i) (ι j)) (ι j)).inv.app Mg ≫
      (Scheme.Modules.pullback (Limits.pullback.snd (ι i) (ι j))).map (e.hom.hom j) at hcomm
  simp only [Scheme.Modules.pullbackCongr, eqToIso_refl, Iso.refl_hom, NatTrans.id_app, Category.comp_id] at hcomm
  rw [← cancel_epi ((Scheme.Modules.pullbackComp (Limits.pullback.fst (ι i) (ι j)) (ι i)).hom.app Mg),
    Iso.hom_inv_id_app_assoc]
  first | exact hcomm | simpa [Scheme.Modules.pullbackCongr] using hcomm | (simp [Scheme.Modules.pullbackCongr] at hcomm; exact hcomm)
end S_AlgebraicGeometry_Scheme_Modules_exists_forall_pullback_iso_of_cocycle
end FermatProofs
end
section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

theorem AlgebraicGeometry.Scheme.Modules.exists_forall_pullback_iso_of_cocycle
    {Y : Scheme.{u}} {I : Type u} {X : I → Scheme.{u}} (ι : ∀ i, X i ⟶ Y) [∀ i, IsOpenImmersion (ι i)]
    (hι : ∀ y : ↥Y, ∃ (i : I) (x : ↥(X i)), (ι i).base x = y)
    (M : ∀ i, (X i).Modules)
    (φ : ∀ i j : I,
      (Scheme.Modules.pullback (Limits.pullback.fst (ι i) (ι j))).obj (M i) ≅
        (Scheme.Modules.pullback (Limits.pullback.snd (ι i) (ι j))).obj (M j))
    (hcocycle : ∀ (i j l : I) (T : Scheme.{u})
      (π₁₂ : T ⟶ Limits.pullback (ι i) (ι j)) (π₂₃ : T ⟶ Limits.pullback (ι j) (ι l)) (π₁₃ : T ⟶ Limits.pullback (ι i) (ι l))
      (h₂ : π₁₂ ≫ Limits.pullback.snd (ι i) (ι j) = π₂₃ ≫ Limits.pullback.fst (ι j) (ι l))
      (h₁ : π₁₃ ≫ Limits.pullback.fst (ι i) (ι l) = π₁₂ ≫ Limits.pullback.fst (ι i) (ι j))
      (h₃ : π₁₃ ≫ Limits.pullback.snd (ι i) (ι l) = π₂₃ ≫ Limits.pullback.snd (ι j) (ι l)),

      ((Scheme.Modules.pullbackComp π₁₂ (Limits.pullback.fst (ι i) (ι j))).app (M i)).symm ≪≫
          (Scheme.Modules.pullback π₁₂).mapIso (φ i j) ≪≫
          (Scheme.Modules.pullbackComp π₁₂ (Limits.pullback.snd (ι i) (ι j))).app (M j) ≪≫
          (Scheme.Modules.pullbackCongr h₂).app (M j) ≪≫
          ((Scheme.Modules.pullbackComp π₂₃ (Limits.pullback.fst (ι j) (ι l))).app (M j)).symm ≪≫
          (Scheme.Modules.pullback π₂₃).mapIso (φ j l) ≪≫
          (Scheme.Modules.pullbackComp π₂₃ (Limits.pullback.snd (ι j) (ι l))).app (M l) ≪≫
          (Scheme.Modules.pullbackCongr h₃.symm).app (M l)
        = (Scheme.Modules.pullbackCongr h₁.symm).app (M i) ≪≫
          ((Scheme.Modules.pullbackComp π₁₃ (Limits.pullback.fst (ι i) (ι l))).app (M i)).symm ≪≫
          (Scheme.Modules.pullback π₁₃).mapIso (φ i l) ≪≫
          (Scheme.Modules.pullbackComp π₁₃ (Limits.pullback.snd (ι i) (ι l))).app (M l)) :
    ∃ (Mg : Y.Modules) (ψ : ∀ i, (Scheme.Modules.pullback (ι i)).obj Mg ≅ M i),
      ∀ i j : I,
        ((Scheme.Modules.pullbackComp (Limits.pullback.fst (ι i) (ι j)) (ι i)).app Mg).symm ≪≫
            (Scheme.Modules.pullback (Limits.pullback.fst (ι i) (ι j))).mapIso (ψ i) ≪≫ φ i j =
          (Scheme.Modules.pullbackCongr
              (Limits.pullback.condition : Limits.pullback.fst (ι i) (ι j) ≫ ι i = Limits.pullback.snd (ι i) (ι j) ≫ ι j)).app Mg ≪≫
            ((Scheme.Modules.pullbackComp (Limits.pullback.snd (ι i) (ι j)) (ι j)).app Mg).symm ≪≫
            (Scheme.Modules.pullback (Limits.pullback.snd (ι i) (ι j))).mapIso (ψ j) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_exists_forall_pullback_iso_of_cocycle.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_exists_section_and_surjective_appTop_of_isPullback_of_isLocalization_away

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace AwayBC

theorem surjective_appTop_hom_of_iso {X Y : Scheme.{u}} (i : X ≅ Y) : Function.Surjective (i.hom.appTop).hom := by
  intro y
  refine ⟨i.inv.appTop.hom y, ?_⟩
  rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, Iso.hom_inv_id, Scheme.Hom.id_appTop]
  rfl

theorem surjective_appTop_inv_of_iso {X Y : Scheme.{u}} (i : X ≅ Y) : Function.Surjective (i.inv.appTop).hom :=
  surjective_appTop_hom_of_iso i.symm

theorem surjective_appTop_snd {B C₁ : Type u} [CommRing B] [CommRing C₁] [Algebra B C₁] (t : B) [IsLocalization.Away t C₁]
    {A P : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of B))
    (hΓt : Function.Surjective
      ((pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap B (Localization.Away t))))).appTop).hom)
    (fst : P ⟶ A) (snd : P ⟶ Spec (CommRingCat.of C₁))
    (hP : IsPullback fst snd f (Spec.map (CommRingCat.ofHom (algebraMap B C₁)))) :
    Function.Surjective (snd.appTop).hom := by
  classical
  set L := Localization.Away t with hL
  let φ : C₁ ≃ₐ[B] Localization.Away t := IsLocalization.algEquiv (Submonoid.powers t) C₁ (Localization.Away t)
  let iC : CommRingCat.of C₁ ≅ CommRingCat.of (Localization.Away t) := φ.toRingEquiv.toCommRingCatIso

  let e₃ : Spec (CommRingCat.of C₁) ≅ Spec (CommRingCat.of (Localization.Away t)) := (Scheme.Spec.mapIso iC.op).symm
  have he₃ : e₃.hom = Spec.map iC.inv := rfl
  have hkey : Spec.map (CommRingCat.ofHom (algebraMap B C₁)) ≫ (Iso.refl _).hom =
      e₃.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap B (Localization.Away t))) := by
    rw [Iso.refl_hom, Category.comp_id, he₃, ← Spec.map_comp]
    congr 1

    refine CommRingCat.hom_ext (RingHom.ext fun b => ?_)
    show algebraMap B C₁ b = φ.symm (algebraMap B (Localization.Away t) b)
    exact (φ.symm.commutes b).symm
  have hP' : IsPullback fst (snd ≫ e₃.hom) f (Spec.map (CommRingCat.ofHom (algebraMap B (Localization.Away t)))) :=
    IsPullback.of_iso hP (Iso.refl _) (Iso.refl _) e₃ (Iso.refl _)
      (by simp) (by simp) (by simp) hkey
  have hsnd : snd = hP'.isoPullback.hom ≫ pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap B (Localization.Away t)))) ≫
      e₃.inv := by
    rw [← Category.assoc, IsPullback.isoPullback_hom_snd, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [hsnd, Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop]
  intro x
  obtain ⟨y, hy⟩ := surjective_appTop_hom_of_iso hP'.isoPullback x
  obtain ⟨z, hz⟩ := hΓt y
  obtain ⟨w, hw⟩ := surjective_appTop_inv_of_iso e₃ z
  refine ⟨w, ?_⟩
  rw [CommRingCat.comp_apply, CommRingCat.comp_apply, hw, hz, hy]

end AwayBC

open AwayBC in
theorem solution
    {B C : Type u} [CommRing B] [CommRing C] [Algebra B C] (t₀ : B) [IsLocalization.Away t₀ C]
    {A A' : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of B)) (e : Spec (CommRingCat.of B) ⟶ A) (he : e ≫ f = 𝟙 _)
    (hΓ : Function.Surjective (f.appTop).hom ∧
      ∀ t : B, Function.Surjective
        ((pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap B (Localization.Away t))))).appTop).hom)
    (f' : A' ⟶ Spec (CommRingCat.of C)) (g : A' ⟶ A)
    (hsq : IsPullback g f' f (Spec.map (CommRingCat.ofHom (algebraMap B C)))) :
    ∃ e' : Spec (CommRingCat.of C) ⟶ A',
      e' ≫ f' = 𝟙 _ ∧ e' ≫ g = Spec.map (CommRingCat.ofHom (algebraMap B C)) ≫ e ∧
      Function.Surjective (f'.appTop).hom ∧
      ∀ r' : C, Function.Surjective
        ((pullback.snd f' (Spec.map (CommRingCat.ofHom (algebraMap C (Localization.Away r'))))).appTop).hom := by
  classical

  have hw : (Spec.map (CommRingCat.ofHom (algebraMap B C)) ≫ e) ≫ f =
      𝟙 _ ≫ Spec.map (CommRingCat.ofHom (algebraMap B C)) := by
    rw [Category.assoc, he, Category.comp_id, Category.id_comp]
  refine ⟨hsq.lift _ _ hw, hsq.lift_snd _ _ hw, hsq.lift_fst _ _ hw, ?_, ?_⟩
  · exact surjective_appTop_snd t₀ f (hΓ.2 t₀) g f' hsq
  · intro r'

    set L' := Localization.Away r' with hL'
    obtain ⟨b, hb⟩ : ∃ b : B, Associated (algebraMap B C b) r' :=
      ⟨(IsLocalization.Away.sec t₀ r').1, IsLocalization.Away.associated_sec_fst t₀ r'⟩
    haveI : IsLocalization.Away (t₀ * b) (Localization.Away r') := IsLocalization.Away.mul_of_associated t₀ b r' hb

    have hsq1 := IsPullback.of_hasPullback f' (Spec.map (CommRingCat.ofHom (algebraMap C (Localization.Away r'))))
    have norms_le_uniformBound := IsPullback.paste_horiz hsq1 hsq
    have hbot : Spec.map (CommRingCat.ofHom (algebraMap C (Localization.Away r'))) ≫ Spec.map (CommRingCat.ofHom (algebraMap B C)) =
        Spec.map (CommRingCat.ofHom (algebraMap B (Localization.Away r'))) := by
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]
    rw [hbot] at norms_le_uniformBound
    exact surjective_appTop_snd (t₀ * b) f (hΓ.2 (t₀ * b)) _ _ norms_le_uniformBound
end S_AlgebraicGeometry_Scheme_exists_section_and_surjective_appTop_of_isPullback_of_isLocalization_away
end FermatProofs
end
section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

theorem AlgebraicGeometry.Scheme.exists_section_and_surjective_appTop_of_isPullback_of_isLocalization_away
    {B C : Type u} [CommRing B] [CommRing C] [Algebra B C] (t₀ : B) [IsLocalization.Away t₀ C]
    {A A' : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of B)) (e : Spec (CommRingCat.of B) ⟶ A) (he : e ≫ f = 𝟙 _)
    (hΓ : Function.Surjective (f.appTop).hom ∧
      ∀ t : B, Function.Surjective
        ((pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap B (Localization.Away t))))).appTop).hom)
    (f' : A' ⟶ Spec (CommRingCat.of C)) (g : A' ⟶ A)
    (hsq : IsPullback g f' f (Spec.map (CommRingCat.ofHom (algebraMap B C)))) :
    ∃ e' : Spec (CommRingCat.of C) ⟶ A',
      e' ≫ f' = 𝟙 _ ∧ e' ≫ g = Spec.map (CommRingCat.ofHom (algebraMap B C)) ≫ e ∧
      Function.Surjective (f'.appTop).hom ∧
      ∀ r' : C, Function.Surjective
        ((pullback.snd f' (Spec.map (CommRingCat.ofHom (algebraMap C (Localization.Away r'))))).appTop).hom := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_exists_section_and_surjective_appTop_of_isPullback_of_isLocalization_away.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_exists_isPullback_fst_fst_toSpecAway_of_charts_of_isPullback

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open scoped TensorProduct

universe u

theorem solution
    {S : Type u} [CommRing S] {k : ℕ} (r : Fin k → S)
    (B : Fin k → Type u) [∀ i, CommRing (B i)] [∀ i, Algebra S (B i)] [∀ i, IsLocalization.Away (r i) (B i)]
    {Y : Scheme.{u}} (f : Y ⟶ Spec (CommRingCat.of S))
    {A' : Fin k → Scheme.{u}} (f' : ∀ i, A' i ⟶ Spec (CommRingCat.of (B i))) (ι : ∀ i, A' i ⟶ Y)
    [∀ i, IsOpenImmersion (ι i)]
    (hsq : ∀ i, CategoryTheory.IsPullback (ι i) (f' i) f (Spec.map (CommRingCat.ofHom (algebraMap S (B i)))))
    (i j l : Fin k) :
    ∃ (τ : B i →ₐ[S] Localization.Away (r i * r j * r l))
      (fT : Limits.pullback (Limits.pullback.snd (ι i) (ι j)) (Limits.pullback.fst (ι j) (ι l)) ⟶
        Spec (CommRingCat.of (Localization.Away (r i * r j * r l)))),
      (letI := τ.toRingHom.toAlgebra
       IsLocalization.Away (algebraMap S (B i) (r j * r l)) (Localization.Away (r i * r j * r l))) ∧
      CategoryTheory.IsPullback
        (Limits.pullback.fst (Limits.pullback.snd (ι i) (ι j)) (Limits.pullback.fst (ι j) (ι l)) ≫ Limits.pullback.fst (ι i) (ι j))
        fT (f' i) (Spec.map (CommRingCat.ofHom τ.toRingHom)) ∧
      fT ≫ Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away (r i * r j * r l)))) =
        (Limits.pullback.fst (Limits.pullback.snd (ι i) (ι j)) (Limits.pullback.fst (ι j) (ι l)) ≫
          Limits.pullback.fst (ι i) (ι j)) ≫ ι i ≫ f := by
  classical

  obtain ⟨ρ₁, fP, hloc, hsqP, hover⟩ :=
    AlgebraicGeometry.Scheme.exists_isPullback_fst_toSpecAway_of_charts_of_isPullback r B f f' ι hsq i j
  set C := Localization.Away (r i * r j) with hC

  let D' := Localization.Away (algebraMap S C (r l))
  let D'' := Localization.Away (algebraMap S (B l) (r i * r j))
  haveI : IsLocalization.Away (r i * r j * r l) D' := inferInstance
  haveI : IsLocalization.Away (r i * r j * r l) D'' := inferInstance
  let eD : D' ≃ₐ[S] Localization.Away (r i * r j * r l) := IsLocalization.algEquiv (Submonoid.powers (r i * r j * r l)) D' _
  let eD2 : D'' ≃ₐ[S] Localization.Away (r i * r j * r l) := IsLocalization.algEquiv (Submonoid.powers (r i * r j * r l)) D'' _
  let c : C →ₐ[S] Localization.Away (r i * r j * r l) := eD.toAlgHom.comp (IsScalarTower.toAlgHom S C D')
  let σ : B l →ₐ[S] Localization.Away (r i * r j * r l) := eD2.toAlgHom.comp (IsScalarTower.toAlgHom S (B l) D'')
  let τ : B i →ₐ[S] Localization.Away (r i * r j * r l) := c.comp ρ₁
  letI algC : Algebra C (Localization.Away (r i * r j * r l)) := c.toRingHom.toAlgebra
  letI algL : Algebra (B l) (Localization.Away (r i * r j * r l)) := σ.toRingHom.toAlgebra
  letI algI : Algebra (B i) (Localization.Away (r i * r j * r l)) := τ.toRingHom.toAlgebra
  letI algIC : Algebra (B i) C := ρ₁.toRingHom.toAlgebra
  haveI : IsScalarTower (B i) C (Localization.Away (r i * r j * r l)) := IsScalarTower.of_algebraMap_eq (fun x => rfl)
  have hawayC : IsLocalization.Away (algebraMap S C (r l)) (Localization.Away (r i * r j * r l)) := by
    let h : D' ≃ₐ[C] Localization.Away (r i * r j * r l) := AlgEquiv.ofRingEquiv (f := eD.toRingEquiv) (fun x => rfl)
    exact IsLocalization.isLocalization_of_algEquiv (Submonoid.powers (algebraMap S C (r l))) h
  have hawayL : IsLocalization.Away (algebraMap S (B l) (r i * r j)) (Localization.Away (r i * r j * r l)) := by
    let h : D'' ≃ₐ[B l] Localization.Away (r i * r j * r l) := AlgEquiv.ofRingEquiv (f := eD2.toRingEquiv) (fun x => rfl)
    exact IsLocalization.isLocalization_of_algEquiv (Submonoid.powers (algebraMap S (B l) (r i * r j))) h

  have hτ : IsLocalization.Away (algebraMap S (B i) (r j * r l)) (Localization.Away (r i * r j * r l)) := by
    haveI := hloc
    have h2 : IsLocalization.Away (algebraMap (B i) C (algebraMap S (B i) (r l))) (Localization.Away (r i * r j * r l)) := by
      have : algebraMap (B i) C (algebraMap S (B i) (r l)) = algebraMap S C (r l) := ρ₁.commutes (r l)
      rw [this]; exact hawayC
    rw [map_mul]
    exact IsLocalization.Away.mul' C (Localization.Away (r i * r j * r l)) _ _

  have hpo : IsPushout (CommRingCat.ofHom (algebraMap S (B l))) (CommRingCat.ofHom (algebraMap S C))
      (CommRingCat.ofHom (algebraMap (B l) (Localization.Away (r i * r j * r l)))) (CommRingCat.ofHom c.toRingHom) := by
    haveI := hawayL
    refine CommRingCat.isPushout_of_isLocalization (algebraMap S (B l)) c.toRingHom ?_ (Submonoid.powers (r i * r j))
    exact RingHom.ext fun s => (c.commutes s).trans (σ.commutes s).symm
  have hbot : IsPullback (Spec.map (CommRingCat.ofHom c.toRingHom)) (Spec.map (CommRingCat.ofHom σ.toRingHom))
      (Spec.map (CommRingCat.ofHom (algebraMap S C))) (Spec.map (CommRingCat.ofHom (algebraMap S (B l)))) :=
    (isPullback_SpecMap_of_isPushout _ _ _ _ hpo).flip

  set fst₀ := pullback.fst (pullback.snd (ι i) (ι j)) (pullback.fst (ι j) (ι l)) with hfst₀
  set snd₀ := pullback.snd (pullback.snd (ι i) (ι j)) (pullback.fst (ι j) (ι l)) with hsnd₀
  have hR1 : IsPullback fst₀ (snd₀ ≫ pullback.snd (ι j) (ι l)) (pullback.snd (ι i) (ι j) ≫ ι j) (ι l) :=
    (IsPullback.of_hasPullback _ _).paste_vert (IsPullback.of_hasPullback (ι j) (ι l))
  have hR2 : IsPullback fst₀ ((snd₀ ≫ pullback.snd (ι j) (ι l)) ≫ f' l) ((pullback.snd (ι i) (ι j) ≫ ι j) ≫ f)
      (Spec.map (CommRingCat.ofHom (algebraMap S (B l)))) := hR1.paste_vert (hsq l)
  have hPS : (pullback.snd (ι i) (ι j) ≫ ι j) ≫ f = fP ≫ Spec.map (CommRingCat.ofHom (algebraMap S C)) := by
    rw [hover, ← Category.assoc, ← pullback.condition, Category.assoc]
  have hcond₀ : fst₀ ≫ pullback.snd (ι i) (ι j) = snd₀ ≫ pullback.fst (ι j) (ι l) := by
    rw [hfst₀, hsnd₀]; exact pullback.condition
  have hw : (fst₀ ≫ fP) ≫ Spec.map (CommRingCat.ofHom (algebraMap S C)) =
      ((snd₀ ≫ pullback.snd (ι j) (ι l)) ≫ f' l) ≫ Spec.map (CommRingCat.ofHom (algebraMap S (B l))) := by
    calc (fst₀ ≫ fP) ≫ Spec.map (CommRingCat.ofHom (algebraMap S C))
        = fst₀ ≫ (pullback.snd (ι i) (ι j) ≫ ι j) ≫ f := by rw [Category.assoc, ← hPS]
      _ = (fst₀ ≫ pullback.snd (ι i) (ι j)) ≫ ι j ≫ f := by simp only [Category.assoc]
      _ = (snd₀ ≫ pullback.fst (ι j) (ι l)) ≫ ι j ≫ f := by rw [hcond₀]
      _ = snd₀ ≫ (pullback.fst (ι j) (ι l) ≫ ι j) ≫ f := by simp only [Category.assoc]
      _ = snd₀ ≫ (pullback.snd (ι j) (ι l) ≫ ι l) ≫ f := by rw [pullback.condition]
      _ = snd₀ ≫ pullback.snd (ι j) (ι l) ≫ (ι l ≫ f) := by simp only [Category.assoc]
      _ = snd₀ ≫ pullback.snd (ι j) (ι l) ≫ (f' l ≫ Spec.map (CommRingCat.ofHom (algebraMap S (B l)))) := by rw [(hsq l).w]
      _ = ((snd₀ ≫ pullback.snd (ι j) (ι l)) ≫ f' l) ≫ Spec.map (CommRingCat.ofHom (algebraMap S (B l))) := by
          simp only [Category.assoc]
  let fT := hbot.lift _ _ hw
  have hfT₁ : fT ≫ Spec.map (CommRingCat.ofHom c.toRingHom) = fst₀ ≫ fP := hbot.lift_fst _ _ hw
  have hfT₂ : fT ≫ Spec.map (CommRingCat.ofHom σ.toRingHom) = (snd₀ ≫ pullback.snd (ι j) (ι l)) ≫ f' l := hbot.lift_snd _ _ hw
  have hs : IsPullback fst₀ (fT ≫ Spec.map (CommRingCat.ofHom σ.toRingHom)) (fP ≫ Spec.map (CommRingCat.ofHom (algebraMap S C)))
      (Spec.map (CommRingCat.ofHom (algebraMap S (B l)))) := by
    rw [hfT₂, ← hPS]; exact hR2
  have hmid : IsPullback fst₀ fT fP (Spec.map (CommRingCat.ofHom c.toRingHom)) := IsPullback.of_bot hs hfT₁.symm hbot
  have htop : IsPullback (fst₀ ≫ pullback.fst (ι i) (ι j)) fT (f' i)
      (Spec.map (CommRingCat.ofHom c.toRingHom) ≫ Spec.map (CommRingCat.ofHom ρ₁.toRingHom)) := hmid.paste_horiz hsqP
  have hτeq : Spec.map (CommRingCat.ofHom c.toRingHom) ≫ Spec.map (CommRingCat.ofHom ρ₁.toRingHom) =
      Spec.map (CommRingCat.ofHom τ.toRingHom) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]; rfl
  rw [hτeq] at htop
  refine ⟨τ, fT, hτ, htop, ?_⟩
  have halg : algebraMap S (Localization.Away (r i * r j * r l)) = c.toRingHom.comp (algebraMap S C) :=
    RingHom.ext fun s => (c.commutes s).symm
  rw [halg, CommRingCat.ofHom_comp, Spec.map_comp, ← Category.assoc, hfT₁, Category.assoc, ← hPS]
  calc fst₀ ≫ (pullback.snd (ι i) (ι j) ≫ ι j) ≫ f = (fst₀ ≫ pullback.snd (ι i) (ι j)) ≫ ι j ≫ f := by
        simp only [Category.assoc]
    _ = (fst₀ ≫ pullback.fst (ι i) (ι j)) ≫ ι i ≫ f := by
        rw [Category.assoc, Category.assoc, ← Category.assoc (pullback.snd (ι i) (ι j)), ← pullback.condition, Category.assoc]
end S_AlgebraicGeometry_Scheme_exists_isPullback_fst_fst_toSpecAway_of_charts_of_isPullback
end FermatProofs
end
section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open scoped TensorProduct

universe u

theorem AlgebraicGeometry.Scheme.exists_isPullback_fst_fst_toSpecAway_of_charts_of_isPullback
    {S : Type u} [CommRing S] {k : ℕ} (r : Fin k → S)
    (B : Fin k → Type u) [∀ i, CommRing (B i)] [∀ i, Algebra S (B i)] [∀ i, IsLocalization.Away (r i) (B i)]
    {Y : Scheme.{u}} (f : Y ⟶ Spec (CommRingCat.of S))
    {A' : Fin k → Scheme.{u}} (f' : ∀ i, A' i ⟶ Spec (CommRingCat.of (B i))) (ι : ∀ i, A' i ⟶ Y)
    [∀ i, IsOpenImmersion (ι i)]
    (hsq : ∀ i, CategoryTheory.IsPullback (ι i) (f' i) f (Spec.map (CommRingCat.ofHom (algebraMap S (B i)))))
    (i j l : Fin k) :
    ∃ (τ : B i →ₐ[S] Localization.Away (r i * r j * r l))
      (fT : Limits.pullback (Limits.pullback.snd (ι i) (ι j)) (Limits.pullback.fst (ι j) (ι l)) ⟶
        Spec (CommRingCat.of (Localization.Away (r i * r j * r l)))),
      (letI := τ.toRingHom.toAlgebra
       IsLocalization.Away (algebraMap S (B i) (r j * r l)) (Localization.Away (r i * r j * r l))) ∧
      CategoryTheory.IsPullback
        (Limits.pullback.fst (Limits.pullback.snd (ι i) (ι j)) (Limits.pullback.fst (ι j) (ι l)) ≫ Limits.pullback.fst (ι i) (ι j))
        fT (f' i) (Spec.map (CommRingCat.ofHom τ.toRingHom)) ∧
      fT ≫ Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away (r i * r j * r l)))) =
        (Limits.pullback.fst (Limits.pullback.snd (ι i) (ι j)) (Limits.pullback.fst (ι j) (ι l)) ≫
          Limits.pullback.fst (ι i) (ι j)) ≫ ι i ≫ f := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_exists_isPullback_fst_fst_toSpecAway_of_charts_of_isPullback.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_exists_overlaps_toSpecAway_section_of_charts_of_isPullback_of_surjective_appTop

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open scoped TensorProduct

universe u

namespace R0Aux

theorem eq_of_comp_toSpec_eq {S : Type u} [CommRing S] (M : Submonoid S) (L : Type u) [CommRing L] [Algebra S L]
    [IsLocalization M L] {C : Type u} [CommRing C]
    (u v : Spec (CommRingCat.of C) ⟶ Spec (CommRingCat.of L))
    (h : u ≫ Spec.map (CommRingCat.ofHom (algebraMap S L)) = v ≫ Spec.map (CommRingCat.ofHom (algebraMap S L))) :
    u = v := by
  obtain ⟨φ, rfl⟩ := Spec.map_surjective u
  obtain ⟨ψ, rfl⟩ := Spec.map_surjective v
  rw [← Spec.map_comp, ← Spec.map_comp, Spec.map_inj] at h
  congr 1
  ext1
  apply IsLocalization.ringHom_ext M
  ext x
  exact congrArg (fun t : CommRingCat.of S ⟶ CommRingCat.of C => t.hom x) h

noncomputable def liftAway {S : Type u} [CommRing S] (y : S) (By : Type u) [CommRing By] [Algebra S By]
    [IsLocalization.Away y By] (P : Type u) [CommRing P] [Algebra S P] (hy : IsUnit (algebraMap S P y)) :
    By →ₐ[S] P :=
  { toRingHom := IsLocalization.Away.lift y hy
    commutes' := fun s => IsLocalization.Away.lift_eq y hy s }

end R0Aux

theorem solution
    {S : Type u} [CommRing S] {k : ℕ} (r : Fin k → S)
    (B : Fin k → Type u) [∀ i, CommRing (B i)] [∀ i, Algebra S (B i)] [∀ i, IsLocalization.Away (r i) (B i)]
    {Y : Scheme.{u}} (f : Y ⟶ Spec (CommRingCat.of S))
    {A' : Fin k → Scheme.{u}} (f' : ∀ i, A' i ⟶ Spec (CommRingCat.of (B i))) (ι : ∀ i, A' i ⟶ Y)
    [∀ i, IsOpenImmersion (ι i)]
    (hsq : ∀ i, CategoryTheory.IsPullback (ι i) (f' i) f (Spec.map (CommRingCat.ofHom (algebraMap S (B i)))))
    (hΓ : ∀ i, Function.Surjective ((f' i).appTop).hom ∧
      ∀ r : B i, Function.Surjective
        ((pullback.snd (f' i) (Spec.map (CommRingCat.ofHom (algebraMap (B i) (Localization.Away r))))).appTop).hom)
    (e : ∀ i, Spec (CommRingCat.of (B i)) ⟶ A' i) (he : ∀ i, e i ≫ f' i = 𝟙 _)
    (heagree : ∀ (i j : Fin k) (C : Type u) [CommRing C] [Algebra S C] [IsLocalization.Away (r i * r j) C]
        (ρ₁ : B i →ₐ[S] C) (ρ₂ : B j →ₐ[S] C),
        Spec.map (CommRingCat.ofHom ρ₁.toRingHom) ≫ e i ≫ ι i = Spec.map (CommRingCat.ofHom ρ₂.toRingHom) ≫ e j ≫ ι j) :
    ∃ (ρ₁ : ∀ i j : Fin k, B i →ₐ[S] Localization.Away (r i * r j))
      (ρ₂ : ∀ i j : Fin k, B j →ₐ[S] Localization.Away (r i * r j))
      (fP : ∀ i j : Fin k,
        Limits.pullback (ι i) (ι j) ⟶ Spec (CommRingCat.of (Localization.Away (r i * r j))))
      (eP : ∀ i j : Fin k,
        Spec (CommRingCat.of (Localization.Away (r i * r j))) ⟶ Limits.pullback (ι i) (ι j)),

      (∀ i j, eP i j ≫ fP i j = 𝟙 _) ∧
      (∀ i j, fP i j ≫ Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away (r i * r j)))) =
        Limits.pullback.fst (ι i) (ι j) ≫ ι i ≫ f) ∧
      (∀ i j, eP i j ≫ Limits.pullback.fst (ι i) (ι j) = Spec.map (CommRingCat.ofHom (ρ₁ i j).toRingHom) ≫ e i) ∧
      (∀ i j, eP i j ≫ Limits.pullback.snd (ι i) (ι j) = Spec.map (CommRingCat.ofHom (ρ₂ i j).toRingHom) ≫ e j) ∧
      (∀ i j, Function.Surjective ((fP i j).appTop).hom) ∧
      (∀ (i j : Fin k) (r' : Localization.Away (r i * r j)), Function.Surjective
        ((pullback.snd (fP i j) (Spec.map (CommRingCat.ofHom
          (algebraMap (Localization.Away (r i * r j)) (Localization.Away r'))))).appTop).hom) ∧

      (∀ (i j l : Fin k)
        (π₁₃ : Limits.pullback (Limits.pullback.snd (ι i) (ι j)) (Limits.pullback.fst (ι j) (ι l)) ⟶
          Limits.pullback (ι i) (ι l))
        (h₁ : π₁₃ ≫ Limits.pullback.fst (ι i) (ι l) =
          (Limits.pullback.fst (Limits.pullback.snd (ι i) (ι j)) (Limits.pullback.fst (ι j) (ι l))) ≫
            Limits.pullback.fst (ι i) (ι j))
        (h₃ : π₁₃ ≫ Limits.pullback.snd (ι i) (ι l) =
          (Limits.pullback.snd (Limits.pullback.snd (ι i) (ι j)) (Limits.pullback.fst (ι j) (ι l))) ≫
            Limits.pullback.snd (ι j) (ι l)),
        ∃ (fT : Limits.pullback (Limits.pullback.snd (ι i) (ι j)) (Limits.pullback.fst (ι j) (ι l)) ⟶
              Spec (CommRingCat.of (Localization.Away (r i * r j * r l))))
          (eT : Spec (CommRingCat.of (Localization.Away (r i * r j * r l))) ⟶
              Limits.pullback (Limits.pullback.snd (ι i) (ι j)) (Limits.pullback.fst (ι j) (ι l)))
          (σ₁₂ : Localization.Away (r i * r j) →ₐ[S] Localization.Away (r i * r j * r l))
          (σ₂₃ : Localization.Away (r j * r l) →ₐ[S] Localization.Away (r i * r j * r l))
          (σ₁₃ : Localization.Away (r i * r l) →ₐ[S] Localization.Away (r i * r j * r l)),
          eT ≫ fT = 𝟙 _ ∧ Function.Surjective (fT.appTop).hom ∧
          eT ≫ Limits.pullback.fst (Limits.pullback.snd (ι i) (ι j)) (Limits.pullback.fst (ι j) (ι l)) =
            Spec.map (CommRingCat.ofHom σ₁₂.toRingHom) ≫ eP i j ∧
          eT ≫ Limits.pullback.snd (Limits.pullback.snd (ι i) (ι j)) (Limits.pullback.fst (ι j) (ι l)) =
            Spec.map (CommRingCat.ofHom σ₂₃.toRingHom) ≫ eP j l ∧
          eT ≫ π₁₃ = Spec.map (CommRingCat.ofHom σ₁₃.toRingHom) ≫ eP i l) := by
  classical

  have hP := fun i j =>
    AlgebraicGeometry.Scheme.exists_isPullback_fst_toSpecAway_of_charts_of_isPullback r B f f' ι hsq i j
  choose ρ₁ fP hloc hsqP hoverP using hP

  have hE : ∀ i j : Fin k, ∃ eP : Spec (CommRingCat.of (Localization.Away (r i * r j))) ⟶ Limits.pullback (ι i) (ι j),
      eP ≫ fP i j = 𝟙 _ ∧
      eP ≫ Limits.pullback.fst (ι i) (ι j) = Spec.map (CommRingCat.ofHom (ρ₁ i j).toRingHom) ≫ e i ∧
      Function.Surjective ((fP i j).appTop).hom ∧
      ∀ r' : Localization.Away (r i * r j), Function.Surjective
        ((pullback.snd (fP i j) (Spec.map (CommRingCat.ofHom
          (algebraMap (Localization.Away (r i * r j)) (Localization.Away r'))))).appTop).hom := by
    intro i j
    letI : Algebra (B i) (Localization.Away (r i * r j)) := (ρ₁ i j).toRingHom.toAlgebra
    haveI : IsLocalization.Away (algebraMap S (B i) (r j)) (Localization.Away (r i * r j)) := hloc i j
    exact AlgebraicGeometry.Scheme.exists_section_and_surjective_appTop_of_isPullback_of_isLocalization_away
      (algebraMap S (B i) (r j)) (f' i) (e i) (he i) (hΓ i) (fP i j) (Limits.pullback.fst (ι i) (ι j)) (hsqP i j)
  choose eP heP1 heP3 heP5 heP6 using hE

  have hunit₂ : ∀ i j : Fin k, IsUnit (algebraMap S (Localization.Away (r i * r j)) (r j)) := by
    intro i j
    have h := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (r i * r j)) (r i * r j)
    rw [map_mul] at h
    exact isUnit_of_mul_isUnit_right h
  let ρ₂ : ∀ i j : Fin k, B j →ₐ[S] Localization.Away (r i * r j) :=
    fun i j => R0Aux.liftAway (r j) (B j) (Localization.Away (r i * r j)) (hunit₂ i j)

  have hfover : ∀ i, ι i ≫ f = f' i ≫ Spec.map (CommRingCat.ofHom (algebraMap S (B i))) := fun i => (hsq i).w
  have hρ₁S : ∀ i j, Spec.map (CommRingCat.ofHom (ρ₁ i j).toRingHom) ≫ Spec.map (CommRingCat.ofHom (algebraMap S (B i))) =
      Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away (r i * r j)))) := by
    intro i j
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
    exact RingHom.ext fun s => (ρ₁ i j).commutes s
  have hρ₂S : ∀ i j, Spec.map (CommRingCat.ofHom (ρ₂ i j).toRingHom) ≫ Spec.map (CommRingCat.ofHom (algebraMap S (B j))) =
      Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away (r i * r j)))) := by
    intro i j
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
    exact RingHom.ext fun s => (ρ₂ i j).commutes s

  have heP4 : ∀ i j, eP i j ≫ Limits.pullback.snd (ι i) (ι j) = Spec.map (CommRingCat.ofHom (ρ₂ i j).toRingHom) ≫ e j := by
    intro i j
    have w : (Spec.map (CommRingCat.ofHom (ρ₁ i j).toRingHom) ≫ e i) ≫ ι i =
        (Spec.map (CommRingCat.ofHom (ρ₂ i j).toRingHom) ≫ e j) ≫ ι j := by
      simpa only [Category.assoc] using heagree i j (Localization.Away (r i * r j)) (ρ₁ i j) (ρ₂ i j)
    have heq : eP i j = Limits.pullback.lift _ _ w := by
      apply (hsqP i j).hom_ext
      · rw [heP3, Limits.pullback.lift_fst]
      · rw [heP1]
        symm
        apply R0Aux.eq_of_comp_toSpec_eq (Submonoid.powers (r i * r j)) (Localization.Away (r i * r j))
        rw [Category.id_comp, Category.assoc, hoverP, Limits.pullback.lift_fst_assoc, Category.assoc, hfover,
          reassoc_of% (he i), hρ₁S]
    rw [heq, Limits.pullback.lift_snd]
  refine ⟨ρ₁, ρ₂, fP, eP, heP1, hoverP, heP3, heP4, heP5, heP6, ?_⟩

  intro i j l π₁₃ h₁ h₃
  obtain ⟨τ, fT, hlocT, hsqT, hoverT⟩ :=
    AlgebraicGeometry.Scheme.exists_isPullback_fst_fst_toSpecAway_of_charts_of_isPullback r B f f' ι hsq i j l

  obtain ⟨eT, heT1, heT3, heT5, -⟩ := by
    letI : Algebra (B i) (Localization.Away (r i * r j * r l)) := τ.toRingHom.toAlgebra
    haveI : IsLocalization.Away (algebraMap S (B i) (r j * r l)) (Localization.Away (r i * r j * r l)) := hlocT
    exact AlgebraicGeometry.Scheme.exists_section_and_surjective_appTop_of_isPullback_of_isLocalization_away
      (algebraMap S (B i) (r j * r l)) (f' i) (e i) (he i) (hΓ i) fT
      (Limits.pullback.fst (Limits.pullback.snd (ι i) (ι j)) (Limits.pullback.fst (ι j) (ι l)) ≫ Limits.pullback.fst (ι i) (ι j)) hsqT

  set C3 := Localization.Away (r i * r j * r l) with hC3
  have hu : IsUnit (algebraMap S C3 (r i)) ∧ IsUnit (algebraMap S C3 (r j)) ∧ IsUnit (algebraMap S C3 (r l)) := by
    have h := IsLocalization.Away.algebraMap_isUnit (S := C3) (r i * r j * r l)
    rw [map_mul, map_mul] at h
    exact ⟨isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left h), isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left h),
      isUnit_of_mul_isUnit_right h⟩
  have hu12 : IsUnit (algebraMap S C3 (r i * r j)) := by rw [map_mul]; exact hu.1.mul hu.2.1
  have hu23 : IsUnit (algebraMap S C3 (r j * r l)) := by rw [map_mul]; exact hu.2.1.mul hu.2.2
  have hu13 : IsUnit (algebraMap S C3 (r i * r l)) := by rw [map_mul]; exact hu.1.mul hu.2.2
  let σ₁₂ : Localization.Away (r i * r j) →ₐ[S] C3 := R0Aux.liftAway (r i * r j) _ C3 hu12
  let σ₂₃ : Localization.Away (r j * r l) →ₐ[S] C3 := R0Aux.liftAway (r j * r l) _ C3 hu23
  let σ₁₃ : Localization.Away (r i * r l) →ₐ[S] C3 := R0Aux.liftAway (r i * r l) _ C3 hu13

  have hsub : ∀ (m : Fin k) (a b : B m →ₐ[S] C3), a = b := fun m a b =>
    (IsLocalization.algHom_subsingleton (Submonoid.powers (r m))).elim a b
  have hSpec_comp : ∀ (m : Fin k) {D : Type u} [CommRing D] [Algebra S D] (a : B m →ₐ[S] D) (b : D →ₐ[S] C3) (c : B m →ₐ[S] C3),
      Spec.map (CommRingCat.ofHom b.toRingHom) ≫ Spec.map (CommRingCat.ofHom a.toRingHom) = Spec.map (CommRingCat.ofHom c.toRingHom) := by
    intro m D _ _ a b c
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
    exact congrArg AlgHom.toRingHom (hsub m (b.comp a) c)
  have hσS : ∀ {D : Type u} [CommRing D] [Algebra S D] (b : D →ₐ[S] C3),
      Spec.map (CommRingCat.ofHom b.toRingHom) ≫ Spec.map (CommRingCat.ofHom (algebraMap S D)) =
        Spec.map (CommRingCat.ofHom (algebraMap S C3)) := by
    intro D _ _ b
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
    exact RingHom.ext fun s => b.commutes s

  have hτS : Spec.map (CommRingCat.ofHom τ.toRingHom) ≫ Spec.map (CommRingCat.ofHom (algebraMap S (B i))) =
      Spec.map (CommRingCat.ofHom (algebraMap S C3)) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
    exact RingHom.ext fun s => τ.commutes s
  have hbase : eT ≫ Limits.pullback.fst _ _ ≫ Limits.pullback.fst (ι i) (ι j) ≫ ι i ≫ f =
      Spec.map (CommRingCat.ofHom (algebraMap S C3)) := by
    rw [reassoc_of% heT3, hfover, reassoc_of% (he i), hτS]

  have hc : eT ≫ Limits.pullback.fst _ _ = Spec.map (CommRingCat.ofHom σ₁₂.toRingHom) ≫ eP i j := by
    apply (hsqP i j).hom_ext
    · rw [Category.assoc, heT3, Category.assoc, heP3, ← Category.assoc, hSpec_comp i (ρ₁ i j) σ₁₂ τ]
    · apply R0Aux.eq_of_comp_toSpec_eq (Submonoid.powers (r i * r j)) (Localization.Away (r i * r j))
      simp only [Category.assoc]
      rw [reassoc_of% (heP1 i j), hσS, hoverP, hbase]

  have hd : eT ≫ Limits.pullback.snd _ _ = Spec.map (CommRingCat.ofHom σ₂₃.toRingHom) ≫ eP j l := by
    apply (hsqP j l).hom_ext
    · rw [Category.assoc, ← Limits.pullback.condition, reassoc_of% hc, heP4, Category.assoc, heP3,
        ← Category.assoc, ← Category.assoc, hSpec_comp j (ρ₂ i j) σ₁₂ (σ₂₃.comp (ρ₁ j l)), hSpec_comp j (ρ₁ j l) σ₂₃ (σ₂₃.comp (ρ₁ j l))]
    · apply R0Aux.eq_of_comp_toSpec_eq (Submonoid.powers (r j * r l)) (Localization.Away (r j * r l))
      simp only [Category.assoc]
      rw [reassoc_of% (heP1 j l), hσS, hoverP, ← Limits.pullback.condition_assoc, ← Limits.pullback.condition_assoc]
      exact hbase

  have he' : eT ≫ π₁₃ = Spec.map (CommRingCat.ofHom σ₁₃.toRingHom) ≫ eP i l := by
    apply (hsqP i l).hom_ext
    · rw [Category.assoc, h₁, heT3, Category.assoc, heP3, ← Category.assoc, hSpec_comp i (ρ₁ i l) σ₁₃ τ]
    · apply R0Aux.eq_of_comp_toSpec_eq (Submonoid.powers (r i * r l)) (Localization.Away (r i * r l))
      simp only [Category.assoc]
      rw [reassoc_of% (heP1 i l), hσS, hoverP, reassoc_of% h₁]
      exact hbase
  exact ⟨fT, eT, σ₁₂, σ₂₃, σ₁₃, heT1, heT5, hc, hd, he'⟩
end S_AlgebraicGeometry_Scheme_exists_overlaps_toSpecAway_section_of_charts_of_isPullback_of_surjective_appTop
end FermatProofs
end
section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open scoped TensorProduct

universe u

theorem AlgebraicGeometry.Scheme.exists_overlaps_toSpecAway_section_of_charts_of_isPullback_of_surjective_appTop
    {S : Type u} [CommRing S] {k : ℕ} (r : Fin k → S)
    (B : Fin k → Type u) [∀ i, CommRing (B i)] [∀ i, Algebra S (B i)] [∀ i, IsLocalization.Away (r i) (B i)]
    {Y : Scheme.{u}} (f : Y ⟶ Spec (CommRingCat.of S))
    {A' : Fin k → Scheme.{u}} (f' : ∀ i, A' i ⟶ Spec (CommRingCat.of (B i))) (ι : ∀ i, A' i ⟶ Y)
    [∀ i, IsOpenImmersion (ι i)]
    (hsq : ∀ i, CategoryTheory.IsPullback (ι i) (f' i) f (Spec.map (CommRingCat.ofHom (algebraMap S (B i)))))
    (hΓ : ∀ i, Function.Surjective ((f' i).appTop).hom ∧
      ∀ r : B i, Function.Surjective
        ((pullback.snd (f' i) (Spec.map (CommRingCat.ofHom (algebraMap (B i) (Localization.Away r))))).appTop).hom)
    (e : ∀ i, Spec (CommRingCat.of (B i)) ⟶ A' i) (he : ∀ i, e i ≫ f' i = 𝟙 _)
    (heagree : ∀ (i j : Fin k) (C : Type u) [CommRing C] [Algebra S C] [IsLocalization.Away (r i * r j) C]
        (ρ₁ : B i →ₐ[S] C) (ρ₂ : B j →ₐ[S] C),
        Spec.map (CommRingCat.ofHom ρ₁.toRingHom) ≫ e i ≫ ι i = Spec.map (CommRingCat.ofHom ρ₂.toRingHom) ≫ e j ≫ ι j) :
    ∃ (ρ₁ : ∀ i j : Fin k, B i →ₐ[S] Localization.Away (r i * r j))
      (ρ₂ : ∀ i j : Fin k, B j →ₐ[S] Localization.Away (r i * r j))
      (fP : ∀ i j : Fin k,
        Limits.pullback (ι i) (ι j) ⟶ Spec (CommRingCat.of (Localization.Away (r i * r j))))
      (eP : ∀ i j : Fin k,
        Spec (CommRingCat.of (Localization.Away (r i * r j))) ⟶ Limits.pullback (ι i) (ι j)),

      (∀ i j, eP i j ≫ fP i j = 𝟙 _) ∧
      (∀ i j, fP i j ≫ Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away (r i * r j)))) =
        Limits.pullback.fst (ι i) (ι j) ≫ ι i ≫ f) ∧
      (∀ i j, eP i j ≫ Limits.pullback.fst (ι i) (ι j) = Spec.map (CommRingCat.ofHom (ρ₁ i j).toRingHom) ≫ e i) ∧
      (∀ i j, eP i j ≫ Limits.pullback.snd (ι i) (ι j) = Spec.map (CommRingCat.ofHom (ρ₂ i j).toRingHom) ≫ e j) ∧
      (∀ i j, Function.Surjective ((fP i j).appTop).hom) ∧
      (∀ (i j : Fin k) (r' : Localization.Away (r i * r j)), Function.Surjective
        ((pullback.snd (fP i j) (Spec.map (CommRingCat.ofHom
          (algebraMap (Localization.Away (r i * r j)) (Localization.Away r'))))).appTop).hom) ∧

      (∀ (i j l : Fin k)
        (π₁₃ : Limits.pullback (Limits.pullback.snd (ι i) (ι j)) (Limits.pullback.fst (ι j) (ι l)) ⟶
          Limits.pullback (ι i) (ι l))
        (h₁ : π₁₃ ≫ Limits.pullback.fst (ι i) (ι l) =
          (Limits.pullback.fst (Limits.pullback.snd (ι i) (ι j)) (Limits.pullback.fst (ι j) (ι l))) ≫
            Limits.pullback.fst (ι i) (ι j))
        (h₃ : π₁₃ ≫ Limits.pullback.snd (ι i) (ι l) =
          (Limits.pullback.snd (Limits.pullback.snd (ι i) (ι j)) (Limits.pullback.fst (ι j) (ι l))) ≫
            Limits.pullback.snd (ι j) (ι l)),
        ∃ (fT : Limits.pullback (Limits.pullback.snd (ι i) (ι j)) (Limits.pullback.fst (ι j) (ι l)) ⟶
              Spec (CommRingCat.of (Localization.Away (r i * r j * r l))))
          (eT : Spec (CommRingCat.of (Localization.Away (r i * r j * r l))) ⟶
              Limits.pullback (Limits.pullback.snd (ι i) (ι j)) (Limits.pullback.fst (ι j) (ι l)))
          (σ₁₂ : Localization.Away (r i * r j) →ₐ[S] Localization.Away (r i * r j * r l))
          (σ₂₃ : Localization.Away (r j * r l) →ₐ[S] Localization.Away (r i * r j * r l))
          (σ₁₃ : Localization.Away (r i * r l) →ₐ[S] Localization.Away (r i * r j * r l)),
          eT ≫ fT = 𝟙 _ ∧ Function.Surjective (fT.appTop).hom ∧
          eT ≫ Limits.pullback.fst (Limits.pullback.snd (ι i) (ι j)) (Limits.pullback.fst (ι j) (ι l)) =
            Spec.map (CommRingCat.ofHom σ₁₂.toRingHom) ≫ eP i j ∧
          eT ≫ Limits.pullback.snd (Limits.pullback.snd (ι i) (ι j)) (Limits.pullback.fst (ι j) (ι l)) =
            Spec.map (CommRingCat.ofHom σ₂₃.toRingHom) ≫ eP j l ∧
          eT ≫ π₁₃ = Spec.map (CommRingCat.ofHom σ₁₃.toRingHom) ≫ eP i l) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_exists_overlaps_toSpecAway_section_of_charts_of_isPullback_of_surjective_appTop.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_exists_iso_pullback_mapIso_eq_of_locally_of_rigidified
attribute [-instance] AlgebraicGeometry.Scheme.PresheafOfModules.symmetricCategory SheafOfModules.instFaithfulRingSheafPModToPMod SheafOfModules.symmetricCategory AlgebraicGeometry.Scheme.PresheafOfModules.monoidalCategory AlgebraicGeometry.Scheme.PresheafOfModules.monoidalClosed SheafOfModules.instFullRingSheafPModToPMod SheafOfModules.monoidalCategory AlgebraicGeometry.Scheme.Modules.symmetricCategory SheafOfModules.monoidalClosed SheafOfModules.instIsLocalizationPModRingSheafSheafifyFunctorPresheafW SheafOfModules.sheafifyFunctor_monoidal AlgebraicGeometry.Scheme.Modules.monoidalClosed AlgebraicGeometry.instMonoidalPresheafOfModulesModulesSheafify AlgebraicGeometry.Scheme.Modules.monoidalCategory PresheafOfModules.instMonoidalClosed PresheafOfModules.InternalHom.instModuleCarrierObjOppositeCommRingCatSubtypePiFamilyMemAddSubgroupNaturalFamilies PresheafOfModules.InternalHom.instModuleCarrierObjOppositeRingCatCompCommRingCatForget₂RingHomCarrierCarrierAbPresheaf PresheafOfModules.InternalHom.instSMulCarrierObjOppositeCommRingCatSubtypePiFamilyMemAddSubgroupNaturalFamilies
attribute [-simp] AlgebraicGeometry.Scheme.Modules.toUnitSection_ofUnitSection AlgebraicGeometry.Scheme.Modules.pullbackSection_def AlgebraicGeometry.Scheme.Modules.ofUnitSection_toUnitSection SheafOfModules.tensorUnit_eq AlgebraicGeometry.Scheme.Modules.tensorUnit_eq PresheafOfModules.InternalHom.presheaf_map_apply PresheafOfModules.InternalHom.curryFamily_app PresheafOfModules.InternalHom.add_app PresheafOfModules.InternalHom.smul_app PresheafOfModules.InternalHom.zero_app PresheafOfModules.ihomObj_map_val PresheafOfModules.ihomFunctor_map PresheafOfModules.InternalHom.restrict_app PresheafOfModules.InternalHom.postcomp_app PresheafOfModules.InternalHom.neg_app PresheafOfModules.curry'_app_val PresheafOfModules.InternalHom.presheaf_obj PresheafOfModules.ihomFunctor_obj PresheafOfModules.ihomObj_obj PresheafOfModules.InternalHom.sub_app PresheafOfModules.ihomMap_app_val AlgebraicGeometry.RelEffCartierDiv.toRelEffDivisor_ofRelEffDivisor AlgebraicGeometry.RelEffCartierDiv.toRelEffDivisor_I AlgebraicGeometry.mapOnProdOver_fst_assoc AlgebraicGeometry.RelEffCartierDiv.mk.sizeOf_spec AlgebraicGeometry.RelEffCartierDiv.mk.injEq AlgebraicGeometry.mapOnProdOver_snd AlgebraicGeometry.mapOnProdOver_fst AlgebraicGeometry.mapOnProdOver_snd_assoc AlgebraicGeometry.mapOnProdOver_id AlgebraicCurve.RelEffDivisor.mk.sizeOf_spec AlgebraicCurve.mapOnProd_fst AlgebraicCurve.mapOnProd_fst_assoc AlgebraicCurve.mapOnProd_snd AlgebraicCurve.UnivDivisorPack.mk.injEq AlgebraicCurve.RelEffDivisor.mk.injEq AlgebraicCurve.UnivDivisorPack.mk.sizeOf_spec AlgebraicCurve.mapOnProd_snd_assoc AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_neg AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_zero
attribute [-simp] AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_sub AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_add

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace R1Aux

variable {A : Scheme.{u}} (L : A.Modules) (w : Γ(A, ⊤))

noncomputable abbrev res (U : A.Opens) : Γ(A, U) := A.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op w

omit L in
theorem map_res {U V : A.Opens} (i : V ⟶ U) : A.presheaf.map i.op (res w U) = res w V := by
  change (A.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op ≫ A.presheaf.map i.op) w = _
  rw [← Functor.map_comp]
  rfl

noncomputable def smulPresheafHom : L.presheaf ⟶ L.presheaf where
  app U := AddCommGrpCat.ofHom (DistribMulAction.toAddMonoidHom Γ(L, U.unop) (res w U.unop))
  naturality {U V} i := by
    obtain ⟨U⟩ := U; obtain ⟨V⟩ := V
    ext x
    change res w V • L.presheaf.map i x = L.presheaf.map i (res w U • x)
    rw [show i = i.unop.op from rfl, Scheme.Modules.map_smul L i.unop (res w U) x, map_res]

noncomputable def smulHom : L ⟶ L :=
  ⟨PresheafOfModules.homMk (smulPresheafHom L w) (fun U r m => by
    obtain ⟨U⟩ := U
    exact @smul_comm Γ(A, U) Γ(A, U) Γ(L, U) _ _ (smulCommClass_self _ _) (res w U) r m)⟩

theorem smulHom_app (U : A.Opens) (x : Γ(L, U)) : (smulHom L w).app U x = res w U • x := rfl

end R1Aux

theorem solution
    {S : Type u} [CommRing S] {A : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of S))
    (e : Spec (CommRingCat.of S) ⟶ A) (he : e ≫ f = 𝟙 _)
    (hΓ₀ : Function.Surjective (f.appTop).hom)
    (hΓ : ∀ r : S, Function.Surjective
      ((pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away r))))).appTop).hom)
    (L M : A.Modules) (hL : Scheme.Modules.IsInvertible L) (hM : Scheme.Modules.IsInvertible M)
    (ρL : (Scheme.Modules.pullback e).obj L ≅ SheafOfModules.unit (Spec (CommRingCat.of S)).ringCatSheaf)
    (ρM : (Scheme.Modules.pullback e).obj M ≅ SheafOfModules.unit (Spec (CommRingCat.of S)).ringCatSheaf)
    (hloc : ∀ s : ↥(Spec (CommRingCat.of S)), ∃ U : (Spec (CommRingCat.of S)).Opens, s ∈ U ∧
      Nonempty ((Scheme.Modules.pullback (f ⁻¹ᵁ U).ι).obj L ≅ (Scheme.Modules.pullback (f ⁻¹ᵁ U).ι).obj M)) :
    ∃ φ : L ≅ M, (Scheme.Modules.pullback e).mapIso φ = ρL ≪≫ ρM.symm := by
  classical

  obtain ⟨ψ⟩ := AlgebraicGeometry.Scheme.Modules.IsInvertible.nonempty_iso_of_locally_of_pullback_section_trivial
    f e he hΓ L M hL hM ⟨ρL⟩ ⟨ρM⟩ hloc

  have hN : Scheme.Modules.IsInvertible ((Scheme.Modules.pullback e).obj L) := hL.pullback e
  set γ : (Scheme.Modules.pullback e).obj L ⟶ (Scheme.Modules.pullback e).obj L :=
    (Scheme.Modules.pullback e).map ψ.hom ≫ ρM.hom ≫ ρL.inv with hγ
  set γ' : (Scheme.Modules.pullback e).obj L ⟶ (Scheme.Modules.pullback e).obj L :=
    ρL.hom ≫ ρM.inv ≫ (Scheme.Modules.pullback e).map ψ.inv with hγ'
  have hγγ' : γ' ≫ γ = 𝟙 _ := by
    simp only [hγ, hγ', Category.assoc, ← CategoryTheory.Functor.map_comp_assoc, Iso.inv_hom_id]
    rw [CategoryTheory.Functor.map_id, Category.id_comp, Iso.inv_hom_id_assoc, Iso.hom_inv_id]
  obtain ⟨s, hs⟩ := AlgebraicGeometry.Scheme.Modules.IsInvertible.exists_forall_app_eq_smul hN γ
  obtain ⟨s', hs'⟩ := AlgebraicGeometry.Scheme.Modules.IsInvertible.exists_forall_app_eq_smul hN γ'

  have hss : s * s' = 1 := by
    refine AlgebraicGeometry.Scheme.Modules.IsInvertible.eq_one_of_forall_smul_eq hN (s * s') (fun V t => ?_)
    rw [map_mul, mul_smul, ← hs', ← hs]
    change (γ' ≫ γ).app V t = t
    rw [hγγ', Scheme.Modules.Hom.id_app]
    rfl

  set w : Γ(A, ⊤) := f.appTop s' with hw
  set w' : Γ(A, ⊤) := f.appTop s with hw'
  have hww' : w' * w = 1 := by rw [hw, hw', ← map_mul, hss, map_one]
  have hw'w : w * w' = 1 := by rw [mul_comm, hww']
  let μ : L ≅ L :=
    { hom := R1Aux.smulHom L w
      inv := R1Aux.smulHom L w'
      hom_inv_id := by
        apply Scheme.Modules.hom_ext; intro U; ext x
        change R1Aux.res w' U • (R1Aux.res w U • x) = x
        rw [smul_smul, ← map_mul, hww', map_one, one_smul]
      inv_hom_id := by
        apply Scheme.Modules.hom_ext; intro U; ext x
        change R1Aux.res w U • (R1Aux.res w' U • x) = x
        rw [smul_smul, ← map_mul, hw'w, map_one, one_smul] }
  refine ⟨μ ≪≫ ψ, ?_⟩

  have hes' : e.appTop w = s' := by
    rw [hw, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, he, Scheme.Hom.id_appTop]
    rfl
  have heμ : ∀ (V : (Spec (CommRingCat.of S)).Opens) (t : Γ((Scheme.Modules.pullback e).obj L, V)),
      ((Scheme.Modules.pullback e).map μ.hom).app V t =
        (Spec (CommRingCat.of S)).presheaf.map (homOfLE (le_top : V ≤ ⊤)).op s' • t := by
    intro V t
    rw [AlgebraicGeometry.Scheme.Modules.pullback_map_app_eq_smul_of_forall_app_eq_smul e L w μ.hom
      (fun U x => rfl) V t, hes']

  have key : (Scheme.Modules.pullback e).map μ.hom ≫ γ = 𝟙 _ := by
    apply Scheme.Modules.hom_ext; intro V; ext t
    rw [Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.id_app]
    change γ.app V (((Scheme.Modules.pullback e).map μ.hom).app V t) = t
    rw [heμ, Scheme.Modules.Hom.app_smul, hs, smul_smul, ← map_mul, mul_comm, hss, map_one, one_smul]
  ext
  simp only [Functor.mapIso_hom, Iso.trans_hom, Iso.symm_hom, CategoryTheory.Functor.map_comp]
  have : (Scheme.Modules.pullback e).map ψ.hom = γ ≫ ρL.hom ≫ ρM.inv := by
    simp only [hγ, Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id, Category.comp_id]
  rw [this, ← Category.assoc, key, Category.id_comp]
end S_AlgebraicGeometry_Scheme_Modules_IsInvertible_exists_iso_pullback_mapIso_eq_of_locally_of_rigidified
end FermatProofs
end
section
attribute [-instance] AlgebraicGeometry.Scheme.PresheafOfModules.symmetricCategory SheafOfModules.instFaithfulRingSheafPModToPMod SheafOfModules.symmetricCategory AlgebraicGeometry.Scheme.PresheafOfModules.monoidalCategory AlgebraicGeometry.Scheme.PresheafOfModules.monoidalClosed SheafOfModules.instFullRingSheafPModToPMod SheafOfModules.monoidalCategory AlgebraicGeometry.Scheme.Modules.symmetricCategory SheafOfModules.monoidalClosed SheafOfModules.instIsLocalizationPModRingSheafSheafifyFunctorPresheafW SheafOfModules.sheafifyFunctor_monoidal AlgebraicGeometry.Scheme.Modules.monoidalClosed AlgebraicGeometry.instMonoidalPresheafOfModulesModulesSheafify AlgebraicGeometry.Scheme.Modules.monoidalCategory PresheafOfModules.instMonoidalClosed PresheafOfModules.InternalHom.instModuleCarrierObjOppositeCommRingCatSubtypePiFamilyMemAddSubgroupNaturalFamilies PresheafOfModules.InternalHom.instModuleCarrierObjOppositeRingCatCompCommRingCatForget₂RingHomCarrierCarrierAbPresheaf PresheafOfModules.InternalHom.instSMulCarrierObjOppositeCommRingCatSubtypePiFamilyMemAddSubgroupNaturalFamilies
attribute [-simp] AlgebraicGeometry.Scheme.Modules.toUnitSection_ofUnitSection AlgebraicGeometry.Scheme.Modules.pullbackSection_def AlgebraicGeometry.Scheme.Modules.ofUnitSection_toUnitSection SheafOfModules.tensorUnit_eq AlgebraicGeometry.Scheme.Modules.tensorUnit_eq PresheafOfModules.InternalHom.presheaf_map_apply PresheafOfModules.InternalHom.curryFamily_app PresheafOfModules.InternalHom.add_app PresheafOfModules.InternalHom.smul_app PresheafOfModules.InternalHom.zero_app PresheafOfModules.ihomObj_map_val PresheafOfModules.ihomFunctor_map PresheafOfModules.InternalHom.restrict_app PresheafOfModules.InternalHom.postcomp_app PresheafOfModules.InternalHom.neg_app PresheafOfModules.curry'_app_val PresheafOfModules.InternalHom.presheaf_obj PresheafOfModules.ihomFunctor_obj PresheafOfModules.ihomObj_obj PresheafOfModules.InternalHom.sub_app PresheafOfModules.ihomMap_app_val AlgebraicGeometry.RelEffCartierDiv.toRelEffDivisor_ofRelEffDivisor AlgebraicGeometry.RelEffCartierDiv.toRelEffDivisor_I AlgebraicGeometry.mapOnProdOver_fst_assoc AlgebraicGeometry.RelEffCartierDiv.mk.sizeOf_spec AlgebraicGeometry.RelEffCartierDiv.mk.injEq AlgebraicGeometry.mapOnProdOver_snd AlgebraicGeometry.mapOnProdOver_fst AlgebraicGeometry.mapOnProdOver_snd_assoc AlgebraicGeometry.mapOnProdOver_id AlgebraicCurve.RelEffDivisor.mk.sizeOf_spec AlgebraicCurve.mapOnProd_fst AlgebraicCurve.mapOnProd_fst_assoc AlgebraicCurve.mapOnProd_snd AlgebraicCurve.UnivDivisorPack.mk.injEq AlgebraicCurve.RelEffDivisor.mk.injEq AlgebraicCurve.UnivDivisorPack.mk.sizeOf_spec AlgebraicCurve.mapOnProd_snd_assoc AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_neg AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_zero
attribute [-simp] AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_sub AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_add

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

theorem AlgebraicGeometry.Scheme.Modules.IsInvertible.exists_iso_pullback_mapIso_eq_of_locally_of_rigidified
    {S : Type u} [CommRing S] {A : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of S))
    (e : Spec (CommRingCat.of S) ⟶ A) (he : e ≫ f = 𝟙 _)
    (hΓ₀ : Function.Surjective (f.appTop).hom)
    (hΓ : ∀ r : S, Function.Surjective
      ((pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away r))))).appTop).hom)
    (L M : A.Modules) (hL : Scheme.Modules.IsInvertible L) (hM : Scheme.Modules.IsInvertible M)
    (ρL : (Scheme.Modules.pullback e).obj L ≅ SheafOfModules.unit (Spec (CommRingCat.of S)).ringCatSheaf)
    (ρM : (Scheme.Modules.pullback e).obj M ≅ SheafOfModules.unit (Spec (CommRingCat.of S)).ringCatSheaf)
    (hloc : ∀ s : ↥(Spec (CommRingCat.of S)), ∃ U : (Spec (CommRingCat.of S)).Opens, s ∈ U ∧
      Nonempty ((Scheme.Modules.pullback (f ⁻¹ᵁ U).ι).obj L ≅ (Scheme.Modules.pullback (f ⁻¹ᵁ U).ι).obj M)) :
    ∃ φ : L ≅ M, (Scheme.Modules.pullback e).mapIso φ = ρL ≪≫ ρM.symm := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_exists_iso_pullback_mapIso_eq_of_locally_of_rigidified.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_trans_eq_of_pullback_mapIso_eq_of_surjective_appTop
attribute [-instance] AlgebraicGeometry.Scheme.PresheafOfModules.symmetricCategory SheafOfModules.instFaithfulRingSheafPModToPMod SheafOfModules.symmetricCategory AlgebraicGeometry.Scheme.PresheafOfModules.monoidalCategory AlgebraicGeometry.Scheme.PresheafOfModules.monoidalClosed SheafOfModules.instFullRingSheafPModToPMod SheafOfModules.monoidalCategory AlgebraicGeometry.Scheme.Modules.symmetricCategory SheafOfModules.monoidalClosed SheafOfModules.instIsLocalizationPModRingSheafSheafifyFunctorPresheafW SheafOfModules.sheafifyFunctor_monoidal AlgebraicGeometry.Scheme.Modules.monoidalClosed AlgebraicGeometry.instMonoidalPresheafOfModulesModulesSheafify AlgebraicGeometry.Scheme.Modules.monoidalCategory PresheafOfModules.instMonoidalClosed PresheafOfModules.InternalHom.instModuleCarrierObjOppositeCommRingCatSubtypePiFamilyMemAddSubgroupNaturalFamilies PresheafOfModules.InternalHom.instModuleCarrierObjOppositeRingCatCompCommRingCatForget₂RingHomCarrierCarrierAbPresheaf PresheafOfModules.InternalHom.instSMulCarrierObjOppositeCommRingCatSubtypePiFamilyMemAddSubgroupNaturalFamilies
attribute [-simp] AlgebraicGeometry.Scheme.Modules.toUnitSection_ofUnitSection AlgebraicGeometry.Scheme.Modules.pullbackSection_def AlgebraicGeometry.Scheme.Modules.ofUnitSection_toUnitSection SheafOfModules.tensorUnit_eq AlgebraicGeometry.Scheme.Modules.tensorUnit_eq PresheafOfModules.InternalHom.presheaf_map_apply PresheafOfModules.InternalHom.curryFamily_app PresheafOfModules.InternalHom.add_app PresheafOfModules.InternalHom.smul_app PresheafOfModules.InternalHom.zero_app PresheafOfModules.ihomObj_map_val PresheafOfModules.ihomFunctor_map PresheafOfModules.InternalHom.restrict_app PresheafOfModules.InternalHom.postcomp_app PresheafOfModules.InternalHom.neg_app PresheafOfModules.curry'_app_val PresheafOfModules.InternalHom.presheaf_obj PresheafOfModules.ihomFunctor_obj PresheafOfModules.ihomObj_obj PresheafOfModules.InternalHom.sub_app PresheafOfModules.ihomMap_app_val AlgebraicGeometry.RelEffCartierDiv.toRelEffDivisor_ofRelEffDivisor AlgebraicGeometry.RelEffCartierDiv.toRelEffDivisor_I AlgebraicGeometry.mapOnProdOver_fst_assoc AlgebraicGeometry.RelEffCartierDiv.mk.sizeOf_spec AlgebraicGeometry.RelEffCartierDiv.mk.injEq AlgebraicGeometry.mapOnProdOver_snd AlgebraicGeometry.mapOnProdOver_fst AlgebraicGeometry.mapOnProdOver_snd_assoc AlgebraicGeometry.mapOnProdOver_id AlgebraicCurve.RelEffDivisor.mk.sizeOf_spec AlgebraicCurve.mapOnProd_fst AlgebraicCurve.mapOnProd_fst_assoc AlgebraicCurve.mapOnProd_snd AlgebraicCurve.UnivDivisorPack.mk.injEq AlgebraicCurve.RelEffDivisor.mk.injEq AlgebraicCurve.UnivDivisorPack.mk.sizeOf_spec AlgebraicCurve.mapOnProd_snd_assoc

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

theorem solution
    {S : Type u} [CommRing S] {A : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of S))
    (e : Spec (CommRingCat.of S) ⟶ A) (he : e ≫ f = 𝟙 _)
    (hΓ₀ : Function.Surjective (f.appTop).hom)
    (L₁ L₂ L₃ : A.Modules) (hL₁ : Scheme.Modules.IsInvertible L₁)
    (ρ₁ : (Scheme.Modules.pullback e).obj L₁ ≅ SheafOfModules.unit (Spec (CommRingCat.of S)).ringCatSheaf)
    (ρ₂ : (Scheme.Modules.pullback e).obj L₂ ≅ SheafOfModules.unit (Spec (CommRingCat.of S)).ringCatSheaf)
    (ρ₃ : (Scheme.Modules.pullback e).obj L₃ ≅ SheafOfModules.unit (Spec (CommRingCat.of S)).ringCatSheaf)
    (φ₁₂ : L₁ ≅ L₂) (φ₂₃ : L₂ ≅ L₃) (φ₁₃ : L₁ ≅ L₃)
    (h₁₂ : (Scheme.Modules.pullback e).mapIso φ₁₂ = ρ₁ ≪≫ ρ₂.symm)
    (h₂₃ : (Scheme.Modules.pullback e).mapIso φ₂₃ = ρ₂ ≪≫ ρ₃.symm)
    (h₁₃ : (Scheme.Modules.pullback e).mapIso φ₁₃ = ρ₁ ≪≫ ρ₃.symm) :
    φ₁₂ ≪≫ φ₂₃ = φ₁₃ := by
  apply AlgebraicGeometry.Scheme.Modules.IsInvertible.iso_eq_of_pullback_section_map_eq_of_surjective_appTop f e he hΓ₀ L₁ L₃ hL₁
  have e12 := congrArg Iso.hom h₁₂
  have e23 := congrArg Iso.hom h₂₃
  have e13 := congrArg Iso.hom h₁₃
  simp only [Functor.mapIso_hom, Iso.trans_hom, Iso.symm_hom] at e12 e23 e13
  rw [Iso.trans_hom, Functor.map_comp, e12, e23, e13]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
end S_AlgebraicGeometry_Scheme_Modules_IsInvertible_trans_eq_of_pullback_mapIso_eq_of_surjective_appTop
end FermatProofs
end
section
attribute [-instance] AlgebraicGeometry.Scheme.PresheafOfModules.symmetricCategory SheafOfModules.instFaithfulRingSheafPModToPMod SheafOfModules.symmetricCategory AlgebraicGeometry.Scheme.PresheafOfModules.monoidalCategory AlgebraicGeometry.Scheme.PresheafOfModules.monoidalClosed SheafOfModules.instFullRingSheafPModToPMod SheafOfModules.monoidalCategory AlgebraicGeometry.Scheme.Modules.symmetricCategory SheafOfModules.monoidalClosed SheafOfModules.instIsLocalizationPModRingSheafSheafifyFunctorPresheafW SheafOfModules.sheafifyFunctor_monoidal AlgebraicGeometry.Scheme.Modules.monoidalClosed AlgebraicGeometry.instMonoidalPresheafOfModulesModulesSheafify AlgebraicGeometry.Scheme.Modules.monoidalCategory PresheafOfModules.instMonoidalClosed PresheafOfModules.InternalHom.instModuleCarrierObjOppositeCommRingCatSubtypePiFamilyMemAddSubgroupNaturalFamilies PresheafOfModules.InternalHom.instModuleCarrierObjOppositeRingCatCompCommRingCatForget₂RingHomCarrierCarrierAbPresheaf PresheafOfModules.InternalHom.instSMulCarrierObjOppositeCommRingCatSubtypePiFamilyMemAddSubgroupNaturalFamilies
attribute [-simp] AlgebraicGeometry.Scheme.Modules.toUnitSection_ofUnitSection AlgebraicGeometry.Scheme.Modules.pullbackSection_def AlgebraicGeometry.Scheme.Modules.ofUnitSection_toUnitSection SheafOfModules.tensorUnit_eq AlgebraicGeometry.Scheme.Modules.tensorUnit_eq PresheafOfModules.InternalHom.presheaf_map_apply PresheafOfModules.InternalHom.curryFamily_app PresheafOfModules.InternalHom.add_app PresheafOfModules.InternalHom.smul_app PresheafOfModules.InternalHom.zero_app PresheafOfModules.ihomObj_map_val PresheafOfModules.ihomFunctor_map PresheafOfModules.InternalHom.restrict_app PresheafOfModules.InternalHom.postcomp_app PresheafOfModules.InternalHom.neg_app PresheafOfModules.curry'_app_val PresheafOfModules.InternalHom.presheaf_obj PresheafOfModules.ihomFunctor_obj PresheafOfModules.ihomObj_obj PresheafOfModules.InternalHom.sub_app PresheafOfModules.ihomMap_app_val AlgebraicGeometry.RelEffCartierDiv.toRelEffDivisor_ofRelEffDivisor AlgebraicGeometry.RelEffCartierDiv.toRelEffDivisor_I AlgebraicGeometry.mapOnProdOver_fst_assoc AlgebraicGeometry.RelEffCartierDiv.mk.sizeOf_spec AlgebraicGeometry.RelEffCartierDiv.mk.injEq AlgebraicGeometry.mapOnProdOver_snd AlgebraicGeometry.mapOnProdOver_fst AlgebraicGeometry.mapOnProdOver_snd_assoc AlgebraicGeometry.mapOnProdOver_id AlgebraicCurve.RelEffDivisor.mk.sizeOf_spec AlgebraicCurve.mapOnProd_fst AlgebraicCurve.mapOnProd_fst_assoc AlgebraicCurve.mapOnProd_snd AlgebraicCurve.UnivDivisorPack.mk.injEq AlgebraicCurve.RelEffDivisor.mk.injEq AlgebraicCurve.UnivDivisorPack.mk.sizeOf_spec AlgebraicCurve.mapOnProd_snd_assoc

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

theorem AlgebraicGeometry.Scheme.Modules.IsInvertible.trans_eq_of_pullback_mapIso_eq_of_surjective_appTop
    {S : Type u} [CommRing S] {A : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of S))
    (e : Spec (CommRingCat.of S) ⟶ A) (he : e ≫ f = 𝟙 _)
    (hΓ₀ : Function.Surjective (f.appTop).hom)
    (L₁ L₂ L₃ : A.Modules) (hL₁ : Scheme.Modules.IsInvertible L₁)
    (ρ₁ : (Scheme.Modules.pullback e).obj L₁ ≅ SheafOfModules.unit (Spec (CommRingCat.of S)).ringCatSheaf)
    (ρ₂ : (Scheme.Modules.pullback e).obj L₂ ≅ SheafOfModules.unit (Spec (CommRingCat.of S)).ringCatSheaf)
    (ρ₃ : (Scheme.Modules.pullback e).obj L₃ ≅ SheafOfModules.unit (Spec (CommRingCat.of S)).ringCatSheaf)
    (φ₁₂ : L₁ ≅ L₂) (φ₂₃ : L₂ ≅ L₃) (φ₁₃ : L₁ ≅ L₃)
    (h₁₂ : (Scheme.Modules.pullback e).mapIso φ₁₂ = ρ₁ ≪≫ ρ₂.symm)
    (h₂₃ : (Scheme.Modules.pullback e).mapIso φ₂₃ = ρ₂ ≪≫ ρ₃.symm)
    (h₁₃ : (Scheme.Modules.pullback e).mapIso φ₁₃ = ρ₁ ≪≫ ρ₃.symm) :
    φ₁₂ ≪≫ φ₂₃ = φ₁₃ := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_trans_eq_of_pullback_mapIso_eq_of_surjective_appTop.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_Modules_forall_pullback_cocycle_of_cocycle_pullback_snd_fst

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

namespace R3

p2m_open "AlgebraicGeometry.Scheme.Modules CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat"

noncomputable abbrev F : Pseudofunctor (LocallyDiscrete Scheme.{u}ᵒᵖ) Cat :=
  (AlgebraicGeometry.Scheme.Modules.pseudofunctor.{u}).comp Bicategory.Adj.forget₁

theorem keyMC {a b d : LocallyDiscrete Scheme.{u}ᵒᵖ} (u' : a ⟶ b) (v' : b ⟶ d) (M : F.obj a) :
    (F.mapComp' u' v' (u' ≫ v') rfl).hom.toNatTrans.app M = (F.mapComp u' v').hom.toNatTrans.app M := by
  rw [Pseudofunctor.mapComp'_eq_mapComp]

theorem keyMC_inv {a b d : LocallyDiscrete Scheme.{u}ᵒᵖ} (u' : a ⟶ b) (v' : b ⟶ d) (M : F.obj a) :
    (F.mapComp' u' v' (u' ≫ v') rfl).inv.toNatTrans.app M = (F.mapComp u' v').inv.toNatTrans.app M := by
  rw [Pseudofunctor.mapComp'_eq_mapComp]

theorem mapComp'_hom_app {X₀ X₁ Y : Scheme.{u}} (f : X₀ ⟶ X₁) (g : X₁ ⟶ Y) (L : Y.Modules)
    (fg : X₀ ⟶ Y) (hfg : f ≫ g = fg) :
    (F.mapComp' g.op.toLoc f.op.toLoc fg.op.toLoc (by rw [← hfg]; rfl)).hom.toNatTrans.app L =
    (Scheme.Modules.pullbackCongr hfg.symm).hom.app L ≫ (Scheme.Modules.pullbackComp f g).inv.app L := by
  subst hfg
  simp only [Scheme.Modules.pullbackCongr, eqToIso_refl, Iso.refl_hom, NatTrans.id_app, Category.id_comp]
  exact keyMC g.op.toLoc f.op.toLoc L

theorem mapComp'_inv_app {X₀ X₁ Y : Scheme.{u}} (f : X₀ ⟶ X₁) (g : X₁ ⟶ Y) (L : Y.Modules)
    (fg : X₀ ⟶ Y) (hfg : f ≫ g = fg) :
    (F.mapComp' g.op.toLoc f.op.toLoc fg.op.toLoc (by rw [← hfg]; rfl)).inv.toNatTrans.app L =
    (Scheme.Modules.pullbackComp f g).hom.app L ≫ (Scheme.Modules.pullbackCongr hfg).hom.app L := by
  subst hfg
  simp only [Scheme.Modules.pullbackCongr, eqToIso_refl, Iso.refl_hom, NatTrans.id_app, Category.comp_id]
  exact keyMC_inv g.op.toLoc f.op.toLoc L

theorem pullHom_eq {Z' Z X₁ X₂ : Scheme.{u}} (e : Z' ⟶ Z) (f₁ : Z ⟶ X₁) (f₂ : Z ⟶ X₂) (g₁ : Z' ⟶ X₁) (g₂ : Z' ⟶ X₂)
    (h₁ : e ≫ f₁ = g₁) (h₂ : e ≫ f₂ = g₂)
    (M₁ : X₁.Modules) (M₂ : X₂.Modules)
    (φ : (Scheme.Modules.pullback f₁).obj M₁ ⟶ (Scheme.Modules.pullback f₂).obj M₂) :
    pullHom (F := F) (X₁ := X₁) (X₂ := X₂) (M₁ := M₁) (M₂ := M₂) (f₁ := f₁) (f₂ := f₂) φ e g₁ g₂ h₁ h₂ =
      (Scheme.Modules.pullbackCongr h₁.symm).hom.app M₁ ≫ (Scheme.Modules.pullbackComp e f₁).inv.app M₁ ≫
        (Scheme.Modules.pullback e).map φ ≫
        (Scheme.Modules.pullbackComp e f₂).hom.app M₂ ≫ (Scheme.Modules.pullbackCongr h₂).hom.app M₂ := by
  subst h₁ h₂
  dsimp only [pullHom]
  rw [mapComp'_hom_app e f₁ M₁ (e ≫ f₁) rfl, mapComp'_inv_app e f₂ M₂ (e ≫ f₂) rfl]
  simp only [Scheme.Modules.pullbackCongr, eqToIso_refl, Iso.refl_hom, NatTrans.id_app, Category.id_comp,
    Category.comp_id]
  rfl

set_option maxHeartbeats 1600000 in

theorem pullHom_comp_pullHom {X₁ X₂ X₃ Z Z' : Scheme.{u}}
    {M₁ : F.obj (.mk (op X₁))} {M₂ : F.obj (.mk (op X₂))} {M₃ : F.obj (.mk (op X₃))}
    {f₁ : Z ⟶ X₁} {f₂ : Z ⟶ X₂} {f₃ : Z ⟶ X₃}
    (α : (F.map f₁.op.toLoc).toFunctor.obj M₁ ⟶ (F.map f₂.op.toLoc).toFunctor.obj M₂)
    (β : (F.map f₂.op.toLoc).toFunctor.obj M₂ ⟶ (F.map f₃.op.toLoc).toFunctor.obj M₃)
    (e : Z' ⟶ Z) (g₁ : Z' ⟶ X₁) (g₂ : Z' ⟶ X₂) (g₃ : Z' ⟶ X₃)
    (h₁ : e ≫ f₁ = g₁) (h₂ : e ≫ f₂ = g₂) (h₃ : e ≫ f₃ = g₃) :
    pullHom (F := F) (X₁ := X₁) (X₂ := X₂) (M₁ := M₁) (M₂ := M₂) (f₁ := f₁) (f₂ := f₂) α e g₁ g₂ h₁ h₂ ≫
      pullHom (F := F) (X₁ := X₂) (X₂ := X₃) (M₁ := M₂) (M₂ := M₃) (f₁ := f₂) (f₂ := f₃) β e g₂ g₃ h₂ h₃ =
      pullHom (F := F) (X₁ := X₁) (X₂ := X₃) (M₁ := M₁) (M₂ := M₃) (f₁ := f₁) (f₂ := f₃) (α ≫ β) e g₁ g₃ h₁ h₃ := by
  dsimp only [pullHom]
  simp only [Functor.map_comp, Category.assoc]
  have hc : (F.mapComp' f₂.op.toLoc e.op.toLoc g₂.op.toLoc (by rw [← h₂]; rfl)).inv.toNatTrans.app M₂ ≫
      (F.mapComp' f₂.op.toLoc e.op.toLoc g₂.op.toLoc (by rw [← h₂]; rfl)).hom.toNatTrans.app M₂ = 𝟙 _ := by
    rw [← Cat.Hom₂.comp_app, Iso.inv_hom_id, Cat.Hom₂.id_app]
  rw [reassoc_of% hc]

end R3

namespace R3

p2m_open "CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat"

set_option maxHeartbeats 3200000 in

theorem chain_hom {Y : Scheme.{u}} {I : Type u} {X : I → Scheme.{u}} (ι : ∀ i, X i ⟶ Y) (M : ∀ i, (X i).Modules)
    (φ : ∀ i j : I,
      (Scheme.Modules.pullback (pullback.fst (ι i) (ι j))).obj (M i) ≅
        (Scheme.Modules.pullback (pullback.snd (ι i) (ι j))).obj (M j))
    (i j l : I) (T : Scheme.{u})
    (π₁₂ : T ⟶ pullback (ι i) (ι j)) (π₂₃ : T ⟶ pullback (ι j) (ι l)) (π₁₃ : T ⟶ pullback (ι i) (ι l))
    (h₂ : π₁₂ ≫ pullback.snd (ι i) (ι j) = π₂₃ ≫ pullback.fst (ι j) (ι l))
    (h₁ : π₁₃ ≫ pullback.fst (ι i) (ι l) = π₁₂ ≫ pullback.fst (ι i) (ι j))
    (h₃ : π₁₃ ≫ pullback.snd (ι i) (ι l) = π₂₃ ≫ pullback.snd (ι j) (ι l)) :
    (((Scheme.Modules.pullbackComp π₁₂ (pullback.fst (ι i) (ι j))).app (M i)).symm ≪≫
          (Scheme.Modules.pullback π₁₂).mapIso (φ i j) ≪≫
          (Scheme.Modules.pullbackComp π₁₂ (pullback.snd (ι i) (ι j))).app (M j) ≪≫
          (Scheme.Modules.pullbackCongr h₂).app (M j) ≪≫
          ((Scheme.Modules.pullbackComp π₂₃ (pullback.fst (ι j) (ι l))).app (M j)).symm ≪≫
          (Scheme.Modules.pullback π₂₃).mapIso (φ j l) ≪≫
          (Scheme.Modules.pullbackComp π₂₃ (pullback.snd (ι j) (ι l))).app (M l) ≪≫
          (Scheme.Modules.pullbackCongr h₃.symm).app (M l)).hom =
      pullHom (F := F) (X₁ := X i) (X₂ := X j) (M₁ := M i) (M₂ := M j)
          (f₁ := pullback.fst (ι i) (ι j)) (f₂ := pullback.snd (ι i) (ι j)) (φ i j).hom π₁₂
          (π₁₂ ≫ pullback.fst (ι i) (ι j)) (π₁₂ ≫ pullback.snd (ι i) (ι j)) rfl rfl ≫
        pullHom (F := F) (X₁ := X j) (X₂ := X l) (M₁ := M j) (M₂ := M l)
          (f₁ := pullback.fst (ι j) (ι l)) (f₂ := pullback.snd (ι j) (ι l)) (φ j l).hom π₂₃
          (π₁₂ ≫ pullback.snd (ι i) (ι j)) (π₁₃ ≫ pullback.snd (ι i) (ι l)) h₂.symm h₃.symm ∧
    ((Scheme.Modules.pullbackCongr h₁.symm).app (M i) ≪≫
          ((Scheme.Modules.pullbackComp π₁₃ (pullback.fst (ι i) (ι l))).app (M i)).symm ≪≫
          (Scheme.Modules.pullback π₁₃).mapIso (φ i l) ≪≫
          (Scheme.Modules.pullbackComp π₁₃ (pullback.snd (ι i) (ι l))).app (M l)).hom =
      pullHom (F := F) (X₁ := X i) (X₂ := X l) (M₁ := M i) (M₂ := M l)
          (f₁ := pullback.fst (ι i) (ι l)) (f₂ := pullback.snd (ι i) (ι l)) (φ i l).hom π₁₃
          (π₁₂ ≫ pullback.fst (ι i) (ι j)) (π₁₃ ≫ pullback.snd (ι i) (ι l)) h₁ rfl := by
  constructor
  · rw [pullHom_eq, pullHom_eq]
    simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Iso.app_hom, Iso.app_inv, Category.assoc,
      Scheme.Modules.pullbackCongr, eqToIso_refl, Iso.refl_hom, NatTrans.id_app, Category.id_comp, Category.comp_id]
  · rw [pullHom_eq]
    simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Iso.app_hom, Iso.app_inv, Category.assoc,
      Scheme.Modules.pullbackCongr, eqToIso_refl, Iso.refl_hom, NatTrans.id_app, Category.id_comp, Category.comp_id]

end R3

open R3 _root_.CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat in
set_option maxHeartbeats 3200000 in
theorem solution
    {Y : Scheme.{u}} {I : Type u} {X : I → Scheme.{u}} (ι : ∀ i, X i ⟶ Y)
    (M : ∀ i, (X i).Modules)
    (φ : ∀ i j : I,
      (Scheme.Modules.pullback (Limits.pullback.fst (ι i) (ι j))).obj (M i) ≅
        (Scheme.Modules.pullback (Limits.pullback.snd (ι i) (ι j))).obj (M j))
    (h0 : ∀ (i j l : I) (π₁₃ : Limits.pullback (Limits.pullback.snd (ι i) (ι j)) (Limits.pullback.fst (ι j) (ι l)) ⟶ Limits.pullback (ι i) (ι l))
      (h₁ : π₁₃ ≫ Limits.pullback.fst (ι i) (ι l) = (Limits.pullback.fst (Limits.pullback.snd (ι i) (ι j)) (Limits.pullback.fst (ι j) (ι l))) ≫ Limits.pullback.fst (ι i) (ι j))
      (h₃ : π₁₃ ≫ Limits.pullback.snd (ι i) (ι l) = (Limits.pullback.snd (Limits.pullback.snd (ι i) (ι j)) (Limits.pullback.fst (ι j) (ι l))) ≫ Limits.pullback.snd (ι j) (ι l)),

      ((Scheme.Modules.pullbackComp (Limits.pullback.fst (Limits.pullback.snd (ι i) (ι j)) (Limits.pullback.fst (ι j) (ι l))) (Limits.pullback.fst (ι i) (ι j))).app (M i)).symm ≪≫
          (Scheme.Modules.pullback (Limits.pullback.fst (Limits.pullback.snd (ι i) (ι j)) (Limits.pullback.fst (ι j) (ι l)))).mapIso (φ i j) ≪≫
          (Scheme.Modules.pullbackComp (Limits.pullback.fst (Limits.pullback.snd (ι i) (ι j)) (Limits.pullback.fst (ι j) (ι l))) (Limits.pullback.snd (ι i) (ι j))).app (M j) ≪≫
          (Scheme.Modules.pullbackCongr (Limits.pullback.condition)).app (M j) ≪≫
          ((Scheme.Modules.pullbackComp (Limits.pullback.snd (Limits.pullback.snd (ι i) (ι j)) (Limits.pullback.fst (ι j) (ι l))) (Limits.pullback.fst (ι j) (ι l))).app (M j)).symm ≪≫
          (Scheme.Modules.pullback (Limits.pullback.snd (Limits.pullback.snd (ι i) (ι j)) (Limits.pullback.fst (ι j) (ι l)))).mapIso (φ j l) ≪≫
          (Scheme.Modules.pullbackComp (Limits.pullback.snd (Limits.pullback.snd (ι i) (ι j)) (Limits.pullback.fst (ι j) (ι l))) (Limits.pullback.snd (ι j) (ι l))).app (M l) ≪≫
          (Scheme.Modules.pullbackCongr h₃.symm).app (M l)
        = (Scheme.Modules.pullbackCongr h₁.symm).app (M i) ≪≫
          ((Scheme.Modules.pullbackComp π₁₃ (Limits.pullback.fst (ι i) (ι l))).app (M i)).symm ≪≫
          (Scheme.Modules.pullback π₁₃).mapIso (φ i l) ≪≫
          (Scheme.Modules.pullbackComp π₁₃ (Limits.pullback.snd (ι i) (ι l))).app (M l)) :
    ∀ (i j l : I) (T : Scheme.{u})
      (π₁₂ : T ⟶ Limits.pullback (ι i) (ι j)) (π₂₃ : T ⟶ Limits.pullback (ι j) (ι l)) (π₁₃ : T ⟶ Limits.pullback (ι i) (ι l))
      (h₂ : π₁₂ ≫ Limits.pullback.snd (ι i) (ι j) = π₂₃ ≫ Limits.pullback.fst (ι j) (ι l))
      (h₁ : π₁₃ ≫ Limits.pullback.fst (ι i) (ι l) = π₁₂ ≫ Limits.pullback.fst (ι i) (ι j))
      (h₃ : π₁₃ ≫ Limits.pullback.snd (ι i) (ι l) = π₂₃ ≫ Limits.pullback.snd (ι j) (ι l)),

      ((Scheme.Modules.pullbackComp π₁₂ (Limits.pullback.fst (ι i) (ι j))).app (M i)).symm ≪≫
          (Scheme.Modules.pullback π₁₂).mapIso (φ i j) ≪≫
          (Scheme.Modules.pullbackComp π₁₂ (Limits.pullback.snd (ι i) (ι j))).app (M j) ≪≫
          (Scheme.Modules.pullbackCongr h₂).app (M j) ≪≫
          ((Scheme.Modules.pullbackComp π₂₃ (Limits.pullback.fst (ι j) (ι l))).app (M j)).symm ≪≫
          (Scheme.Modules.pullback π₂₃).mapIso (φ j l) ≪≫
          (Scheme.Modules.pullbackComp π₂₃ (Limits.pullback.snd (ι j) (ι l))).app (M l) ≪≫
          (Scheme.Modules.pullbackCongr h₃.symm).app (M l)
        = (Scheme.Modules.pullbackCongr h₁.symm).app (M i) ≪≫
          ((Scheme.Modules.pullbackComp π₁₃ (Limits.pullback.fst (ι i) (ι l))).app (M i)).symm ≪≫
          (Scheme.Modules.pullback π₁₃).mapIso (φ i l) ≪≫
          (Scheme.Modules.pullbackComp π₁₃ (Limits.pullback.snd (ι i) (ι l))).app (M l) := by
  intro i j l T π₁₂ π₂₃ π₁₃ h₂ h₁ h₃

  obtain ⟨u, hu⟩ : ∃ u : T ⟶ pullback (pullback.snd (ι i) (ι j)) (pullback.fst (ι j) (ι l)),
      u = pullback.lift π₁₂ π₂₃ h₂ := ⟨_, rfl⟩
  have hu₁ : u ≫ pullback.fst _ _ = π₁₂ := by rw [hu, pullback.lift_fst]
  have hu₂ : u ≫ pullback.snd _ _ = π₂₃ := by rw [hu, pullback.lift_snd]
  have w : (pullback.fst (pullback.snd (ι i) (ι j)) (pullback.fst (ι j) (ι l)) ≫ pullback.fst (ι i) (ι j)) ≫ ι i =
      (pullback.snd (pullback.snd (ι i) (ι j)) (pullback.fst (ι j) (ι l)) ≫ pullback.snd (ι j) (ι l)) ≫ ι l := by
    rw [Category.assoc, pullback.condition, ← Category.assoc, pullback.condition, Category.assoc,
      pullback.condition, Category.assoc]
  obtain ⟨pi0, hpi0⟩ : ∃ pi0 : pullback (pullback.snd (ι i) (ι j)) (pullback.fst (ι j) (ι l)) ⟶ pullback (ι i) (ι l),
      pi0 = pullback.lift _ _ w := ⟨_, rfl⟩
  have h10 : pi0 ≫ pullback.fst (ι i) (ι l) =
      pullback.fst (pullback.snd (ι i) (ι j)) (pullback.fst (ι j) (ι l)) ≫ pullback.fst (ι i) (ι j) := by
    rw [hpi0, pullback.lift_fst]
  have h30 : pi0 ≫ pullback.snd (ι i) (ι l) =
      pullback.snd (pullback.snd (ι i) (ι j)) (pullback.fst (ι j) (ι l)) ≫ pullback.snd (ι j) (ι l) := by
    rw [hpi0, pullback.lift_snd]
  have hu₃ : u ≫ pi0 = π₁₃ := by
    apply pullback.hom_ext
    · rw [Category.assoc, h10, ← Category.assoc, hu₁, h₁]
    · rw [Category.assoc, h30, ← Category.assoc, hu₂, h₃]

  have PH₀ := congrArg Iso.hom (h0 i j l pi0 h10 h30)
  obtain ⟨cL₀, cR₀⟩ := chain_hom ι M φ i j l _ (pullback.fst _ _) (pullback.snd _ _) pi0 pullback.condition h10 h30
  rw [cL₀, cR₀] at PH₀

  subst hu₁ hu₂ hu₃
  apply Iso.ext
  obtain ⟨cL, cR⟩ := chain_hom ι M φ i j l T (u ≫ pullback.fst _ _) (u ≫ pullback.snd _ _) (u ≫ pi0) h₂ h₁ h₃
  rw [cL, cR]
  have key := congrArg (fun t => pullHom (F := F) (X₁ := X i) (X₂ := X l) (M₁ := M i) (M₂ := M l)
      (f₁ := pullback.fst (pullback.snd (ι i) (ι j)) (pullback.fst (ι j) (ι l)) ≫ pullback.fst (ι i) (ι j))
      (f₂ := pi0 ≫ pullback.snd (ι i) (ι l)) t u
      ((u ≫ pullback.fst (pullback.snd (ι i) (ι j)) (pullback.fst (ι j) (ι l))) ≫ pullback.fst (ι i) (ι j))
      ((u ≫ pi0) ≫ pullback.snd (ι i) (ι l)) (Category.assoc _ _ _).symm (Category.assoc _ _ _).symm) PH₀
  rw [← pullHom_comp_pullHom _ _ u _ ((u ≫ pullback.fst (pullback.snd (ι i) (ι j)) (pullback.fst (ι j) (ι l))) ≫ pullback.snd (ι i) (ι j)) _
      (Category.assoc _ _ _).symm (Category.assoc _ _ _).symm (Category.assoc _ _ _).symm,
    pullHom_pullHom, pullHom_pullHom, pullHom_pullHom] at key
  exact key
end S_AlgebraicGeometry_Scheme_Modules_forall_pullback_cocycle_of_cocycle_pullback_snd_fst
end FermatProofs
end
section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

theorem AlgebraicGeometry.Scheme.Modules.forall_pullback_cocycle_of_cocycle_pullback_snd_fst
    {Y : Scheme.{u}} {I : Type u} {X : I → Scheme.{u}} (ι : ∀ i, X i ⟶ Y)
    (M : ∀ i, (X i).Modules)
    (φ : ∀ i j : I,
      (Scheme.Modules.pullback (Limits.pullback.fst (ι i) (ι j))).obj (M i) ≅
        (Scheme.Modules.pullback (Limits.pullback.snd (ι i) (ι j))).obj (M j))
    (h0 : ∀ (i j l : I) (π₁₃ : Limits.pullback (Limits.pullback.snd (ι i) (ι j)) (Limits.pullback.fst (ι j) (ι l)) ⟶ Limits.pullback (ι i) (ι l))
      (h₁ : π₁₃ ≫ Limits.pullback.fst (ι i) (ι l) = (Limits.pullback.fst (Limits.pullback.snd (ι i) (ι j)) (Limits.pullback.fst (ι j) (ι l))) ≫ Limits.pullback.fst (ι i) (ι j))
      (h₃ : π₁₃ ≫ Limits.pullback.snd (ι i) (ι l) = (Limits.pullback.snd (Limits.pullback.snd (ι i) (ι j)) (Limits.pullback.fst (ι j) (ι l))) ≫ Limits.pullback.snd (ι j) (ι l)),

      ((Scheme.Modules.pullbackComp (Limits.pullback.fst (Limits.pullback.snd (ι i) (ι j)) (Limits.pullback.fst (ι j) (ι l))) (Limits.pullback.fst (ι i) (ι j))).app (M i)).symm ≪≫
          (Scheme.Modules.pullback (Limits.pullback.fst (Limits.pullback.snd (ι i) (ι j)) (Limits.pullback.fst (ι j) (ι l)))).mapIso (φ i j) ≪≫
          (Scheme.Modules.pullbackComp (Limits.pullback.fst (Limits.pullback.snd (ι i) (ι j)) (Limits.pullback.fst (ι j) (ι l))) (Limits.pullback.snd (ι i) (ι j))).app (M j) ≪≫
          (Scheme.Modules.pullbackCongr (Limits.pullback.condition)).app (M j) ≪≫
          ((Scheme.Modules.pullbackComp (Limits.pullback.snd (Limits.pullback.snd (ι i) (ι j)) (Limits.pullback.fst (ι j) (ι l))) (Limits.pullback.fst (ι j) (ι l))).app (M j)).symm ≪≫
          (Scheme.Modules.pullback (Limits.pullback.snd (Limits.pullback.snd (ι i) (ι j)) (Limits.pullback.fst (ι j) (ι l)))).mapIso (φ j l) ≪≫
          (Scheme.Modules.pullbackComp (Limits.pullback.snd (Limits.pullback.snd (ι i) (ι j)) (Limits.pullback.fst (ι j) (ι l))) (Limits.pullback.snd (ι j) (ι l))).app (M l) ≪≫
          (Scheme.Modules.pullbackCongr h₃.symm).app (M l)
        = (Scheme.Modules.pullbackCongr h₁.symm).app (M i) ≪≫
          ((Scheme.Modules.pullbackComp π₁₃ (Limits.pullback.fst (ι i) (ι l))).app (M i)).symm ≪≫
          (Scheme.Modules.pullback π₁₃).mapIso (φ i l) ≪≫
          (Scheme.Modules.pullbackComp π₁₃ (Limits.pullback.snd (ι i) (ι l))).app (M l)) :
    ∀ (i j l : I) (T : Scheme.{u})
      (π₁₂ : T ⟶ Limits.pullback (ι i) (ι j)) (π₂₃ : T ⟶ Limits.pullback (ι j) (ι l)) (π₁₃ : T ⟶ Limits.pullback (ι i) (ι l))
      (h₂ : π₁₂ ≫ Limits.pullback.snd (ι i) (ι j) = π₂₃ ≫ Limits.pullback.fst (ι j) (ι l))
      (h₁ : π₁₃ ≫ Limits.pullback.fst (ι i) (ι l) = π₁₂ ≫ Limits.pullback.fst (ι i) (ι j))
      (h₃ : π₁₃ ≫ Limits.pullback.snd (ι i) (ι l) = π₂₃ ≫ Limits.pullback.snd (ι j) (ι l)),

      ((Scheme.Modules.pullbackComp π₁₂ (Limits.pullback.fst (ι i) (ι j))).app (M i)).symm ≪≫
          (Scheme.Modules.pullback π₁₂).mapIso (φ i j) ≪≫
          (Scheme.Modules.pullbackComp π₁₂ (Limits.pullback.snd (ι i) (ι j))).app (M j) ≪≫
          (Scheme.Modules.pullbackCongr h₂).app (M j) ≪≫
          ((Scheme.Modules.pullbackComp π₂₃ (Limits.pullback.fst (ι j) (ι l))).app (M j)).symm ≪≫
          (Scheme.Modules.pullback π₂₃).mapIso (φ j l) ≪≫
          (Scheme.Modules.pullbackComp π₂₃ (Limits.pullback.snd (ι j) (ι l))).app (M l) ≪≫
          (Scheme.Modules.pullbackCongr h₃.symm).app (M l)
        = (Scheme.Modules.pullbackCongr h₁.symm).app (M i) ≪≫
          ((Scheme.Modules.pullbackComp π₁₃ (Limits.pullback.fst (ι i) (ι l))).app (M i)).symm ≪≫
          (Scheme.Modules.pullback π₁₃).mapIso (φ i l) ≪≫
          (Scheme.Modules.pullbackComp π₁₃ (Limits.pullback.snd (ι i) (ι l))).app (M l) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_forall_pullback_cocycle_of_cocycle_pullback_snd_fst.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_exists_pullback_iso_cocycle_of_charts_of_rigidified_of_surjective_appTop
attribute [-instance] AlgebraicGeometry.Scheme.PresheafOfModules.symmetricCategory SheafOfModules.instFaithfulRingSheafPModToPMod SheafOfModules.symmetricCategory AlgebraicGeometry.Scheme.PresheafOfModules.monoidalCategory AlgebraicGeometry.Scheme.PresheafOfModules.monoidalClosed SheafOfModules.instFullRingSheafPModToPMod SheafOfModules.monoidalCategory AlgebraicGeometry.Scheme.Modules.symmetricCategory SheafOfModules.monoidalClosed SheafOfModules.instIsLocalizationPModRingSheafSheafifyFunctorPresheafW SheafOfModules.sheafifyFunctor_monoidal AlgebraicGeometry.Scheme.Modules.monoidalClosed AlgebraicGeometry.instMonoidalPresheafOfModulesModulesSheafify AlgebraicGeometry.Scheme.Modules.monoidalCategory PresheafOfModules.instMonoidalClosed PresheafOfModules.InternalHom.instModuleCarrierObjOppositeCommRingCatSubtypePiFamilyMemAddSubgroupNaturalFamilies PresheafOfModules.InternalHom.instModuleCarrierObjOppositeRingCatCompCommRingCatForget₂RingHomCarrierCarrierAbPresheaf PresheafOfModules.InternalHom.instSMulCarrierObjOppositeCommRingCatSubtypePiFamilyMemAddSubgroupNaturalFamilies
attribute [-simp] AlgebraicGeometry.Scheme.Modules.toUnitSection_ofUnitSection AlgebraicGeometry.Scheme.Modules.pullbackSection_def AlgebraicGeometry.Scheme.Modules.ofUnitSection_toUnitSection SheafOfModules.tensorUnit_eq AlgebraicGeometry.Scheme.Modules.tensorUnit_eq PresheafOfModules.InternalHom.presheaf_map_apply PresheafOfModules.InternalHom.curryFamily_app PresheafOfModules.InternalHom.add_app PresheafOfModules.InternalHom.smul_app PresheafOfModules.InternalHom.zero_app PresheafOfModules.ihomObj_map_val PresheafOfModules.ihomFunctor_map PresheafOfModules.InternalHom.restrict_app PresheafOfModules.InternalHom.postcomp_app PresheafOfModules.InternalHom.neg_app PresheafOfModules.curry'_app_val PresheafOfModules.InternalHom.presheaf_obj PresheafOfModules.ihomFunctor_obj PresheafOfModules.ihomObj_obj PresheafOfModules.InternalHom.sub_app PresheafOfModules.ihomMap_app_val AlgebraicGeometry.RelEffCartierDiv.toRelEffDivisor_ofRelEffDivisor AlgebraicGeometry.RelEffCartierDiv.toRelEffDivisor_I AlgebraicGeometry.mapOnProdOver_fst_assoc AlgebraicGeometry.RelEffCartierDiv.mk.sizeOf_spec AlgebraicGeometry.RelEffCartierDiv.mk.injEq AlgebraicGeometry.mapOnProdOver_snd AlgebraicGeometry.mapOnProdOver_fst AlgebraicGeometry.mapOnProdOver_snd_assoc AlgebraicGeometry.mapOnProdOver_id AlgebraicCurve.RelEffDivisor.mk.sizeOf_spec AlgebraicCurve.mapOnProd_fst AlgebraicCurve.mapOnProd_fst_assoc AlgebraicCurve.mapOnProd_snd AlgebraicCurve.UnivDivisorPack.mk.injEq AlgebraicCurve.RelEffDivisor.mk.injEq AlgebraicCurve.UnivDivisorPack.mk.sizeOf_spec AlgebraicCurve.mapOnProd_snd_assoc AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_neg AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_zero
attribute [-simp] AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_sub AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_add

set_option autoImplicit false

p2m_open "CategoryTheory CategoryTheory.Limits AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_exists_pullback_iso_cocycle_of_charts_of_rigidified_of_surjective_appTop.AlgebraicGeometry NeronModelInfra GoodReductionJacobian"
open scoped TensorProduct

universe u

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "Spec.map_comp Surjective Scheme.Modules.pushforward Scheme.Modules.pushforwardComp Scheme.Modules.pullback Scheme.Hom Spec Spec.map Scheme Scheme.Modules.pseudofunctor_associativity IsOpenImmersion Scheme.Modules.pullbackCongr Scheme.Modules.pullbackPushforwardAdjunction Scheme.Modules Scheme.Hom.comp_preimage Scheme.Modules.conjugateEquiv_pullbackComp_inv Scheme.Modules.pullbackComp Scheme.Modules.IsInvertible Scheme.Modules.pullbackUnitIso Scheme.exists_overlaps_toSpecAway_section_of_charts_of_isPullback_of_surjective_appTop Scheme.Modules.IsInvertible.exists_iso_pullback_mapIso_eq_of_locally_of_rigidified Scheme.Modules.IsInvertible.trans_eq_of_pullback_mapIso_eq_of_surjective_appTop Scheme.Modules.forall_pullback_cocycle_of_cocycle_pullback_snd_fst Scheme.Modules.pullback_mapIso_pullback_mapIso_eq_of_pullback_mapIso_eq"
namespace Scheme
p2m_export "AlgebraicGeometry.Scheme" "ringCatSheaf Modules.pushforward Modules.pushforwardComp Modules.pullback Hom Modules.pseudofunctor_associativity Modules.pullbackCongr Modules.pullbackPushforwardAdjunction Modules Opens Hom.comp_preimage Modules.conjugateEquiv_pullbackComp_inv Modules.pullbackComp Modules.IsInvertible Modules.pullbackUnitIso exists_overlaps_toSpecAway_section_of_charts_of_isPullback_of_surjective_appTop Modules.IsInvertible.exists_iso_pullback_mapIso_eq_of_locally_of_rigidified Modules.IsInvertible.trans_eq_of_pullback_mapIso_eq_of_surjective_appTop Modules.forall_pullback_cocycle_of_cocycle_pullback_snd_fst Modules.pullback_mapIso_pullback_mapIso_eq_of_pullback_mapIso_eq"
namespace Modules
p2m_export "AlgebraicGeometry.Scheme.Modules" "pushforward pushforwardComp pullback Hom pseudofunctor_associativity pullbackCongr pullbackPushforwardAdjunction conjugateEquiv_pullbackComp_inv pullbackComp IsInvertible pullbackUnitIso IsInvertible.exists_iso_pullback_mapIso_eq_of_locally_of_rigidified IsInvertible.trans_eq_of_pullback_mapIso_eq_of_surjective_appTop forall_pullback_cocycle_of_cocycle_pullback_snd_fst pullback_mapIso_pullback_mapIso_eq_of_pullback_mapIso_eq"
namespace RigidifiedTransportCoherence
p2m_open "AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme AlgebraicGeometry"

theorem assoc_hom {W X Y Z : Scheme.{u}} (a : W ⟶ X) (b : X ⟶ Y) (c : Y ⟶ Z) (N : Z.Modules) :
    (Scheme.Modules.pullback a).map ((Scheme.Modules.pullbackComp b c).inv.app N) ≫
      (Scheme.Modules.pullbackComp a b).hom.app ((Scheme.Modules.pullback c).obj N) ≫
        (Scheme.Modules.pullbackComp (a ≫ b) c).hom.app N =
    (Scheme.Modules.pullbackComp a (b ≫ c)).hom.app N ≫
      (Scheme.Modules.pullbackCongr (Category.assoc a b c).symm).hom.app N := by
  have h := congrArg (fun t => t.app N) (Scheme.Modules.pseudofunctor_associativity a b c)
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app, Functor.associator_hom_app,
    eqToHom_app] at h
  have h2 : (Scheme.Modules.pullbackCongr (Category.assoc a b c).symm).hom.app N =
      eqToHom (by rw [Category.assoc]) := by
    simp only [Scheme.Modules.pullbackCongr, eqToIso.hom, eqToHom_app]
  rw [h2, ← h, Iso.hom_inv_id_app_assoc]
  congr 1

theorem assoc_hom' {W X Y Z : Scheme.{u}} (a : W ⟶ X) (b : X ⟶ Y) (c : Y ⟶ Z) (N : Z.Modules) :
    (Scheme.Modules.pullbackComp a b).hom.app ((Scheme.Modules.pullback c).obj N) ≫
        (Scheme.Modules.pullbackComp (a ≫ b) c).hom.app N =
    (Scheme.Modules.pullback a).map ((Scheme.Modules.pullbackComp b c).hom.app N) ≫
      (Scheme.Modules.pullbackComp a (b ≫ c)).hom.app N ≫
      (Scheme.Modules.pullbackCongr (Category.assoc a b c).symm).hom.app N := by
  have h := assoc_hom a b c N
  calc (Scheme.Modules.pullbackComp a b).hom.app ((Scheme.Modules.pullback c).obj N) ≫
          (Scheme.Modules.pullbackComp (a ≫ b) c).hom.app N
      = (Scheme.Modules.pullback a).map ((Scheme.Modules.pullbackComp b c).hom.app N) ≫
          ((Scheme.Modules.pullback a).map ((Scheme.Modules.pullbackComp b c).inv.app N) ≫
            (Scheme.Modules.pullbackComp a b).hom.app ((Scheme.Modules.pullback c).obj N) ≫
              (Scheme.Modules.pullbackComp (a ≫ b) c).hom.app N) := by
        rw [← Functor.map_comp_assoc, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id, Category.id_comp]
        try rfl
    _ = _ := by
        rw [h]
        try rfl

theorem cg_hom_app_self {X Y : Scheme.{u}} {a : X ⟶ Y} (h : a = a) (N : Y.Modules) :
    (Scheme.Modules.pullbackCongr h).hom.app N = 𝟙 _ := by
  simp [Scheme.Modules.pullbackCongr]

theorem cg_trans {X Y : Scheme.{u}} {a b c : X ⟶ Y} (h : a = b) (h' : b = c) (N : Y.Modules) :
    (Scheme.Modules.pullbackCongr h).hom.app N ≫ (Scheme.Modules.pullbackCongr h').hom.app N =
      (Scheme.Modules.pullbackCongr (h.trans h')).hom.app N := by
  subst h' h; simp [Scheme.Modules.pullbackCongr]

theorem cg_inv {X Y : Scheme.{u}} {a b : X ⟶ Y} (h : a = b) (N : Y.Modules) :
    (Scheme.Modules.pullbackCongr h).inv.app N = (Scheme.Modules.pullbackCongr h.symm).hom.app N := by
  subst h; simp [Scheme.Modules.pullbackCongr]

theorem map_pullbackCongr_pullbackComp {W X Y : Scheme.{u}} (a : W ⟶ X) {b b' : X ⟶ Y} (h : b = b') (N : Y.Modules) :
    (Scheme.Modules.pullback a).map ((Scheme.Modules.pullbackCongr h).hom.app N) ≫
        (Scheme.Modules.pullbackComp a b').hom.app N =
    (Scheme.Modules.pullbackComp a b).hom.app N ≫
      (Scheme.Modules.pullbackCongr (show a ≫ b = a ≫ b' by rw [h])).hom.app N := by
  subst h; simp [Scheme.Modules.pullbackCongr]

theorem cg_pc {W X Y : Scheme.{u}} {a a' : W ⟶ X} (h : a = a') (b : X ⟶ Y) (N : Y.Modules) :
    (Scheme.Modules.pullbackCongr h).hom.app ((Scheme.Modules.pullback b).obj N) ≫
        (Scheme.Modules.pullbackComp a' b).hom.app N =
    (Scheme.Modules.pullbackComp a b).hom.app N ≫
      (Scheme.Modules.pullbackCongr (show a ≫ b = a' ≫ b by rw [h])).hom.app N := by
  subst h; simp [Scheme.Modules.pullbackCongr]

theorem cg_unitIso {X Y : Scheme.{u}} {a a' : X ⟶ Y} (h : a = a') :
    (Scheme.Modules.pullbackCongr h).hom.app _ ≫ (Scheme.Modules.pullbackUnitIso a').hom =
      (Scheme.Modules.pullbackUnitIso a).hom := by
  subst h; simp [Scheme.Modules.pullbackCongr]

theorem assoc_hom'' {W X Y Z : Scheme.{u}} (a : W ⟶ X) (b : X ⟶ Y) (c : Y ⟶ Z) (N : Z.Modules) :
    (Scheme.Modules.pullbackComp a b).inv.app ((Scheme.Modules.pullback c).obj N) ≫
      (Scheme.Modules.pullback a).map ((Scheme.Modules.pullbackComp b c).hom.app N) ≫
        (Scheme.Modules.pullbackComp a (b ≫ c)).hom.app N =
    (Scheme.Modules.pullbackComp (a ≫ b) c).hom.app N ≫
      (Scheme.Modules.pullbackCongr (Category.assoc a b c)).hom.app N := by
  rw [← cancel_epi ((Scheme.Modules.pullbackComp a b).hom.app ((Scheme.Modules.pullback c).obj N)),
    Iso.hom_inv_id_app_assoc]
  have t := assoc_hom' a b c N
  try dsimp only [Functor.comp_obj] at t
  try dsimp only [Functor.comp_obj]
  rw [reassoc_of% t, cg_trans, cg_hom_app_self, Category.comp_id]

theorem pullbackUnitIso_comp {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (Scheme.Modules.pullbackComp f g).inv.app (SheafOfModules.unit Z.ringCatSheaf) ≫
      (Scheme.Modules.pullback f).map (Scheme.Modules.pullbackUnitIso g).hom ≫
        (Scheme.Modules.pullbackUnitIso f).hom =
    (Scheme.Modules.pullbackUnitIso (f ≫ g)).hom := by
  let κ : ∀ {A B : Scheme.{u}} (h : A ⟶ B),
      (Scheme.Modules.pullback h).obj (SheafOfModules.unit B.ringCatSheaf) ⟶ SheafOfModules.unit A.ringCatSheaf :=
    fun h => SheafOfModules.pullbackObjUnitToUnit h.toRingCatSheafHom
  let η : ∀ {A B : Scheme.{u}} (h : A ⟶ B),
      SheafOfModules.unit B.ringCatSheaf ⟶ (Scheme.Modules.pushforward h).obj (SheafOfModules.unit A.ringCatSheaf) :=
    fun h => SheafOfModules.unitToPushforwardObjUnit h.toRingCatSheafHom
  have hu : ∀ {A B : Scheme.{u}} (h : A ⟶ B), (Scheme.Modules.pullbackUnitIso h).hom = κ h := fun h => rfl
  rw [hu, hu, hu]
  apply ((Scheme.Modules.pullbackPushforwardAdjunction (f ≫ g)).homEquiv _ _).injective
  have key : ∀ (c : Z.Modules) (b : X.Modules)
      (h : (Scheme.Modules.pullback f).obj ((Scheme.Modules.pullback g).obj c) ⟶ b),
      (Scheme.Modules.pullbackPushforwardAdjunction (f ≫ g)).homEquiv _ _
          ((Scheme.Modules.pullbackComp f g).inv.app c ≫ h) =
        ((Scheme.Modules.pullbackPushforwardAdjunction g).comp
            (Scheme.Modules.pullbackPushforwardAdjunction f)).homEquiv _ _ h ≫
          (Scheme.Modules.pushforwardComp f g).hom.app b := by
    intro c b h
    rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, Functor.map_comp]
    have u := unit_conjugateEquiv
      ((Scheme.Modules.pullbackPushforwardAdjunction g).comp (Scheme.Modules.pullbackPushforwardAdjunction f))
      (Scheme.Modules.pullbackPushforwardAdjunction (f ≫ g)) (Scheme.Modules.pullbackComp f g).inv c
    rw [Scheme.Modules.conjugateEquiv_pullbackComp_inv] at u
    calc (Scheme.Modules.pullbackPushforwardAdjunction (f ≫ g)).unit.app c ≫
            (Scheme.Modules.pushforward (f ≫ g)).map ((Scheme.Modules.pullbackComp f g).inv.app c) ≫
              (Scheme.Modules.pushforward (f ≫ g)).map h
        = (((Scheme.Modules.pullbackPushforwardAdjunction g).comp
              (Scheme.Modules.pullbackPushforwardAdjunction f)).unit.app c ≫
            (Scheme.Modules.pushforwardComp f g).hom.app ((Scheme.Modules.pullback g ⋙ Scheme.Modules.pullback f).obj c)) ≫
              (Scheme.Modules.pushforward (f ≫ g)).map h := by simp only [u, Category.assoc]
      _ = _ := by
        rw [Category.assoc]
        congr 1
  rw [key]
  have hcomp : ∀ (c : Z.Modules) (b : X.Modules)
      (h : (Scheme.Modules.pullback f).obj ((Scheme.Modules.pullback g).obj c) ⟶ b),
      ((Scheme.Modules.pullbackPushforwardAdjunction g).comp
          (Scheme.Modules.pullbackPushforwardAdjunction f)).homEquiv _ _ h =
        (Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _
          ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _ h) := by
    intro c b h; rw [Adjunction.comp_homEquiv]; rfl
  rw [hcomp]
  have e1 : ∀ {A B : Scheme.{u}} (h : A ⟶ B),
      (Scheme.Modules.pullbackPushforwardAdjunction h).homEquiv _ _ (κ h) = η h := by
    intro A B h; simp only [κ, η]
    exact SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit h.toRingCatSheafHom
  refine Eq.trans ?_ (e1 (f ≫ g)).symm
  have H : (Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _
      ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _
        ((Scheme.Modules.pullback f).map (κ g) ≫ κ f)) ≫
      (Scheme.Modules.pushforwardComp f g).hom.app _ = η (f ≫ g) := by
    rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right, e1, e1]
    simp only [η]
    ext U x
    rfl
  exact H

noncomputable def rigAlong {X B Z : Scheme.{u}} (N : X.Modules) (ε : B ⟶ X)
    (ρ : (Scheme.Modules.pullback ε).obj N ≅ SheafOfModules.unit B.ringCatSheaf)
    (z : Z ⟶ X) (w : Z ⟶ B) (h : z = w ≫ ε) :
    (Scheme.Modules.pullback z).obj N ≅ SheafOfModules.unit Z.ringCatSheaf :=
  (Scheme.Modules.pullbackCongr h).app N ≪≫ ((Scheme.Modules.pullbackComp w ε).app N).symm ≪≫
    (Scheme.Modules.pullback w).mapIso ρ ≪≫ Scheme.Modules.pullbackUnitIso w

theorem rigAlong_hom {X B Z : Scheme.{u}} (N : X.Modules) (ε : B ⟶ X)
    (ρ : (Scheme.Modules.pullback ε).obj N ≅ SheafOfModules.unit B.ringCatSheaf)
    (z : Z ⟶ X) (w : Z ⟶ B) (h : z = w ≫ ε) :
    (rigAlong N ε ρ z w h).hom = (Scheme.Modules.pullbackCongr h).hom.app N ≫
      (Scheme.Modules.pullbackComp w ε).inv.app N ≫ (Scheme.Modules.pullback w).map ρ.hom ≫
        (Scheme.Modules.pullbackUnitIso w).hom := by
  simp [rigAlong]

theorem rigAlong_congr {X B Z : Scheme.{u}} (N : X.Modules) (ε : B ⟶ X)
    (ρ : (Scheme.Modules.pullback ε).obj N ≅ SheafOfModules.unit B.ringCatSheaf)
    {z z' : Z ⟶ X} (hz : z = z') {w w' : Z ⟶ B} (hw : w = w') (h : z = w ≫ ε) (h' : z' = w' ≫ ε) :
    rigAlong N ε ρ z w h = (Scheme.Modules.pullbackCongr hz).app N ≪≫ rigAlong N ε ρ z' w' h' := by
  subst hz hw
  ext
  simp [Scheme.Modules.pullbackCongr]

theorem transport_rigAlong {X B E P C : Scheme.{u}} (N : X.Modules) (ε : B ⟶ X)
    (ρ : (Scheme.Modules.pullback ε).obj N ≅ SheafOfModules.unit B.ringCatSheaf)
    (q : P ⟶ X) (eP : C ⟶ P) (v : C ⟶ B) (hv : eP ≫ q = v ≫ ε)
    (m : E ⟶ P) (u : E ⟶ C) (hm : m = u ≫ eP) :
    (Scheme.Modules.pullbackCongr hm).app ((Scheme.Modules.pullback q).obj N) ≪≫
      ((Scheme.Modules.pullbackComp u eP).app ((Scheme.Modules.pullback q).obj N)).symm ≪≫
      (Scheme.Modules.pullback u).mapIso
        ((Scheme.Modules.pullbackComp eP q).app N ≪≫ rigAlong N ε ρ (eP ≫ q) v hv) ≪≫
      Scheme.Modules.pullbackUnitIso u =
    (Scheme.Modules.pullbackComp m q).app N ≪≫
      rigAlong N ε ρ (m ≫ q) (u ≫ v) (by rw [hm, Category.assoc, hv, Category.assoc]) := by
  subst hm
  refine Iso.ext ?_
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Iso.app_inv, Functor.mapIso_hom, rigAlong_hom,
    Functor.map_comp, Category.assoc, cg_hom_app_self, Category.id_comp, Functor.comp_obj]
  try dsimp only [Functor.comp_obj]
  have s1 : (Scheme.Modules.pullback u).map (Scheme.Modules.pullbackUnitIso v).hom ≫
      (Scheme.Modules.pullbackUnitIso u).hom =
      (Scheme.Modules.pullbackComp u v).hom.app _ ≫ (Scheme.Modules.pullbackUnitIso (u ≫ v)).hom := by
    rw [← pullbackUnitIso_comp u v, Iso.hom_inv_id_app_assoc]
    try rfl
  try dsimp only [Functor.comp_obj] at s1
  rw [s1]
  have s2 : (Scheme.Modules.pullback u).map ((Scheme.Modules.pullback v).map ρ.hom) ≫
      (Scheme.Modules.pullbackComp u v).hom.app (SheafOfModules.unit B.ringCatSheaf) =
      (Scheme.Modules.pullbackComp u v).hom.app ((Scheme.Modules.pullback ε).obj N) ≫
        (Scheme.Modules.pullback (u ≫ v)).map ρ.hom :=
    (Scheme.Modules.pullbackComp u v).hom.naturality ρ.hom
  try dsimp only [Functor.comp_obj] at s2
  rw [reassoc_of% s2]
  have s3a := assoc_hom u v ε N
  have s3 := (Iso.eq_comp_inv ((Scheme.Modules.pullbackComp (u ≫ v) ε).app N)).mpr
    ((Category.assoc _ _ _).trans s3a)
  simp only [Iso.app_inv, Category.assoc] at s3
  try dsimp only [Functor.comp_obj] at s3
  rw [reassoc_of% s3]
  have s4 := map_pullbackCongr_pullbackComp u hv N
  try dsimp only [Functor.comp_obj] at s4
  rw [reassoc_of% s4]
  have s5 := assoc_hom'' u eP q N
  try dsimp only [Functor.comp_obj] at s5
  rw [reassoc_of% s5]
  rw [reassoc_of% (cg_trans _ _ N)]
  rw [reassoc_of% (cg_trans _ _ N)]

theorem nf_coherence {X B E T P P' : Scheme.{u}} (N : X.Modules) (ε : B ⟶ X)
    (ρ : (Scheme.Modules.pullback ε).obj N ≅ SheafOfModules.unit B.ringCatSheaf)
    (eT : E ⟶ T) (p : T ⟶ P) (q : P ⟶ X) (p' : T ⟶ P') (q' : P' ⟶ X) (hpq : p ≫ q = p' ≫ q')
    (w w' : E ⟶ B) (hw : w = w') (h : (eT ≫ p) ≫ q = w ≫ ε) (h' : (eT ≫ p') ≫ q' = w' ≫ ε) :
    (Scheme.Modules.pullbackComp eT p).app ((Scheme.Modules.pullback q).obj N) ≪≫
      (Scheme.Modules.pullbackComp (eT ≫ p) q).app N ≪≫ rigAlong N ε ρ ((eT ≫ p) ≫ q) w h =
    (Scheme.Modules.pullback eT).mapIso
        ((Scheme.Modules.pullbackComp p q).app N ≪≫ (Scheme.Modules.pullbackCongr hpq).app N ≪≫
          ((Scheme.Modules.pullbackComp p' q').app N).symm) ≪≫
      (Scheme.Modules.pullbackComp eT p').app ((Scheme.Modules.pullback q').obj N) ≪≫
      (Scheme.Modules.pullbackComp (eT ≫ p') q').app N ≪≫ rigAlong N ε ρ ((eT ≫ p') ≫ q') w' h' := by
  subst hw
  refine Iso.ext ?_
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Iso.app_inv, Functor.mapIso_hom, rigAlong_hom,
    Functor.map_comp, Category.assoc, Functor.comp_obj]
  try dsimp only [Functor.comp_obj]
  have t1 := assoc_hom' eT p q N
  have t2 := assoc_hom' eT p' q' N
  try dsimp only [Functor.comp_obj] at t1 t2
  rw [reassoc_of% t1, reassoc_of% t2]
  have s6 : (Scheme.Modules.pullback eT).map ((Scheme.Modules.pullbackComp p' q').inv.app N) ≫
      (Scheme.Modules.pullback eT).map ((Scheme.Modules.pullbackComp p' q').hom.app N) = 𝟙 _ := by
    rw [← Functor.map_comp, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id]
  try dsimp only [Functor.comp_obj] at s6
  rw [reassoc_of% s6]
  have s7 := map_pullbackCongr_pullbackComp eT hpq N
  try dsimp only [Functor.comp_obj] at s7
  rw [reassoc_of% s7]
  rw [reassoc_of% (cg_trans _ _ N)]
  rw [reassoc_of% (cg_trans _ _ N)]
  rw [reassoc_of% (cg_trans _ _ N)]

end AlgebraicGeometry.Scheme.Modules.RigidifiedTransportCoherence

namespace RigidifiedChartCocycle
open AlgebraicGeometry.Scheme.Modules.RigidifiedTransportCoherence

noncomputable def NF {X B E T P : Scheme.{u}} (eT : E ⟶ T) (p : T ⟶ P) (q : P ⟶ X) (N : X.Modules) (ε : B ⟶ X)
    (ρ : (Scheme.Modules.pullback ε).obj N ≅ SheafOfModules.unit B.ringCatSheaf)
    (w : E ⟶ B) (h : (eT ≫ p) ≫ q = w ≫ ε) :
    (Scheme.Modules.pullback eT).obj ((Scheme.Modules.pullback p).obj ((Scheme.Modules.pullback q).obj N)) ≅
      SheafOfModules.unit E.ringCatSheaf :=
  (Scheme.Modules.pullbackComp eT p).app ((Scheme.Modules.pullback q).obj N) ≪≫
    (Scheme.Modules.pullbackComp (eT ≫ p) q).app N ≪≫ rigAlong N ε ρ ((eT ≫ p) ≫ q) w h

theorem mapIso_mapIso_eq_NF {X₁ X₂ B₁ B₂ E T P C : Scheme.{u}}
    (eT : E ⟶ T) (p : T ⟶ P) (eP : C ⟶ P) (u : E ⟶ C) (hsq : eT ≫ p = u ≫ eP)
    (q₁ : P ⟶ X₁) (q₂ : P ⟶ X₂) (N₁ : X₁.Modules) (N₂ : X₂.Modules)
    (ε₁ : B₁ ⟶ X₁) (ε₂ : B₂ ⟶ X₂)
    (ρ₁ : (Scheme.Modules.pullback ε₁).obj N₁ ≅ SheafOfModules.unit B₁.ringCatSheaf)
    (ρ₂ : (Scheme.Modules.pullback ε₂).obj N₂ ≅ SheafOfModules.unit B₂.ringCatSheaf)
    (v₁ : C ⟶ B₁) (v₂ : C ⟶ B₂) (hv₁ : eP ≫ q₁ = v₁ ≫ ε₁) (hv₂ : eP ≫ q₂ = v₂ ≫ ε₂)
    (φ : (Scheme.Modules.pullback q₁).obj N₁ ≅ (Scheme.Modules.pullback q₂).obj N₂)
    (hφ : (Scheme.Modules.pullback eP).mapIso φ =
      ((Scheme.Modules.pullbackComp eP q₁).app N₁ ≪≫ rigAlong N₁ ε₁ ρ₁ (eP ≫ q₁) v₁ hv₁) ≪≫
        ((Scheme.Modules.pullbackComp eP q₂).app N₂ ≪≫ rigAlong N₂ ε₂ ρ₂ (eP ≫ q₂) v₂ hv₂).symm) :
    (Scheme.Modules.pullback eT).mapIso ((Scheme.Modules.pullback p).mapIso φ) =
      NF eT p q₁ N₁ ε₁ ρ₁ (u ≫ v₁) (by rw [hsq, Category.assoc, hv₁, Category.assoc]) ≪≫
        (NF eT p q₂ N₂ ε₂ ρ₂ (u ≫ v₂) (by rw [hsq, Category.assoc, hv₂, Category.assoc])).symm := by
  refine (AlgebraicGeometry.Scheme.Modules.pullback_mapIso_pullback_mapIso_eq_of_pullback_mapIso_eq p eP eT u hsq _ _ _ _ φ hφ).trans ?_
  have t₁ := transport_rigAlong N₁ ε₁ ρ₁ q₁ eP v₁ hv₁ (eT ≫ p) u hsq
  have t₂ := transport_rigAlong N₂ ε₂ ρ₂ q₂ eP v₂ hv₂ (eT ≫ p) u hsq
  have e₁ := congrArg (fun z => (Scheme.Modules.pullbackComp eT p).app ((Scheme.Modules.pullback q₁).obj N₁) ≪≫ z) t₁
  have e₂ := congrArg (fun z => (Scheme.Modules.pullbackComp eT p).app ((Scheme.Modules.pullback q₂).obj N₂) ≪≫ z) t₂
  exact congrArg₂ (fun a b => a ≪≫ Iso.symm b) e₁ e₂

end RigidifiedChartCocycle

theorem solution
    {S : Type u} [CommRing S] {k : ℕ} (r : Fin k → S) (hr : Ideal.span (Set.range r) = ⊤)
    (B : Fin k → Type u) [∀ i, CommRing (B i)] [∀ i, Algebra S (B i)] [∀ i, IsLocalization.Away (r i) (B i)]
    {Y : Scheme.{u}} (f : Y ⟶ Spec (CommRingCat.of S))
    {A' : Fin k → Scheme.{u}} (f' : ∀ i, A' i ⟶ Spec (CommRingCat.of (B i))) (ι : ∀ i, A' i ⟶ Y)
    [∀ i, IsOpenImmersion (ι i)]
    (hsq : ∀ i, CategoryTheory.IsPullback (ι i) (f' i) f (Spec.map (CommRingCat.ofHom (algebraMap S (B i)))))
    (hsurj : ∀ y : ↥Y, ∃ (i : Fin k) (x : ↥(A' i)), (ι i).base x = y)
    (hΓ : ∀ i, Function.Surjective ((f' i).appTop).hom ∧
      ∀ r : B i, Function.Surjective
        ((pullback.snd (f' i) (Spec.map (CommRingCat.ofHom (algebraMap (B i) (Localization.Away r))))).appTop).hom)
    (e : ∀ i, Spec (CommRingCat.of (B i)) ⟶ A' i) (he : ∀ i, e i ≫ f' i = 𝟙 _)
    (heagree : ∀ (i j : Fin k) (C : Type u) [CommRing C] [Algebra S C] [IsLocalization.Away (r i * r j) C]
        (ρ₁ : B i →ₐ[S] C) (ρ₂ : B j →ₐ[S] C),
        Spec.map (CommRingCat.ofHom ρ₁.toRingHom) ≫ e i ≫ ι i = Spec.map (CommRingCat.ofHom ρ₂.toRingHom) ≫ e j ≫ ι j)
    (M : ∀ i, (A' i).Modules) (hM : ∀ i, Scheme.Modules.IsInvertible (M i))
    (hrig : ∀ i, Nonempty ((Scheme.Modules.pullback (e i)).obj (M i) ≅ SheafOfModules.unit (Spec (CommRingCat.of (B i))).ringCatSheaf))
    (hloc : ∀ (i j : Fin k) (q : ↥(Limits.pullback (ι i) (ι j))), ∃ U : (Spec (CommRingCat.of S)).Opens,
        (pullback.fst (ι i) (ι j) ≫ ι i ≫ f).base q ∈ U ∧
        Nonempty
          ((Scheme.Modules.pullback ((pullback.fst (ι i) (ι j) ≫ ι i ≫ f) ⁻¹ᵁ U).ι).obj
              ((Scheme.Modules.pullback (pullback.fst (ι i) (ι j))).obj (M i)) ≅
            (Scheme.Modules.pullback ((pullback.fst (ι i) (ι j) ≫ ι i ≫ f) ⁻¹ᵁ U).ι).obj
              ((Scheme.Modules.pullback (pullback.snd (ι i) (ι j))).obj (M j)))) :
    ∃ φ : ∀ i j : Fin k,
        (Scheme.Modules.pullback (Limits.pullback.fst (ι i) (ι j))).obj (M i) ≅
          (Scheme.Modules.pullback (Limits.pullback.snd (ι i) (ι j))).obj (M j),
      ∀ (i j l : Fin k) (T : Scheme.{u})
      (π₁₂ : T ⟶ Limits.pullback (ι i) (ι j)) (π₂₃ : T ⟶ Limits.pullback (ι j) (ι l)) (π₁₃ : T ⟶ Limits.pullback (ι i) (ι l))
      (h₂ : π₁₂ ≫ Limits.pullback.snd (ι i) (ι j) = π₂₃ ≫ Limits.pullback.fst (ι j) (ι l))
      (h₁ : π₁₃ ≫ Limits.pullback.fst (ι i) (ι l) = π₁₂ ≫ Limits.pullback.fst (ι i) (ι j))
      (h₃ : π₁₃ ≫ Limits.pullback.snd (ι i) (ι l) = π₂₃ ≫ Limits.pullback.snd (ι j) (ι l)),

      ((Scheme.Modules.pullbackComp π₁₂ (Limits.pullback.fst (ι i) (ι j))).app (M i)).symm ≪≫
          (Scheme.Modules.pullback π₁₂).mapIso (φ i j) ≪≫
          (Scheme.Modules.pullbackComp π₁₂ (Limits.pullback.snd (ι i) (ι j))).app (M j) ≪≫
          (Scheme.Modules.pullbackCongr h₂).app (M j) ≪≫
          ((Scheme.Modules.pullbackComp π₂₃ (Limits.pullback.fst (ι j) (ι l))).app (M j)).symm ≪≫
          (Scheme.Modules.pullback π₂₃).mapIso (φ j l) ≪≫
          (Scheme.Modules.pullbackComp π₂₃ (Limits.pullback.snd (ι j) (ι l))).app (M l) ≪≫
          (Scheme.Modules.pullbackCongr h₃.symm).app (M l)
        = (Scheme.Modules.pullbackCongr h₁.symm).app (M i) ≪≫
          ((Scheme.Modules.pullbackComp π₁₃ (Limits.pullback.fst (ι i) (ι l))).app (M i)).symm ≪≫
          (Scheme.Modules.pullback π₁₃).mapIso (φ i l) ≪≫
          (Scheme.Modules.pullbackComp π₁₃ (Limits.pullback.snd (ι i) (ι l))).app (M l) := by
  classical

  obtain ⟨ρ₁, ρ₂, fP, eP, hsec, hoverS, hfst, hsnd, hΓ₀, hΓA, htrip⟩ :=
    AlgebraicGeometry.Scheme.exists_overlaps_toSpecAway_section_of_charts_of_isPullback_of_surjective_appTop
      r B f f' ι hsq hΓ e he heagree

  let ρL : ∀ i j : Fin k, (Scheme.Modules.pullback (eP i j)).obj
      ((Scheme.Modules.pullback (Limits.pullback.fst (ι i) (ι j))).obj (M i)) ≅
        SheafOfModules.unit (Spec (CommRingCat.of (Localization.Away (r i * r j)))).ringCatSheaf :=
    fun i j => (Scheme.Modules.pullbackComp (eP i j) (Limits.pullback.fst (ι i) (ι j))).app (M i) ≪≫
      AlgebraicGeometry.Scheme.Modules.RigidifiedTransportCoherence.rigAlong (M i) (e i) (Classical.choice (hrig i))
        (eP i j ≫ Limits.pullback.fst (ι i) (ι j)) (Spec.map (CommRingCat.ofHom (ρ₁ i j).toRingHom)) (hfst i j)
  let ρM : ∀ i j : Fin k, (Scheme.Modules.pullback (eP i j)).obj
      ((Scheme.Modules.pullback (Limits.pullback.snd (ι i) (ι j))).obj (M j)) ≅
        SheafOfModules.unit (Spec (CommRingCat.of (Localization.Away (r i * r j)))).ringCatSheaf :=
    fun i j => (Scheme.Modules.pullbackComp (eP i j) (Limits.pullback.snd (ι i) (ι j))).app (M j) ≪≫
      AlgebraicGeometry.Scheme.Modules.RigidifiedTransportCoherence.rigAlong (M j) (e j) (Classical.choice (hrig j))
        (eP i j ≫ Limits.pullback.snd (ι i) (ι j)) (Spec.map (CommRingCat.ofHom (ρ₂ i j).toRingHom)) (hsnd i j)

  have hlocP : ∀ (i j : Fin k) (s : ↥(Spec (CommRingCat.of (Localization.Away (r i * r j))))),
      ∃ U : (Spec (CommRingCat.of (Localization.Away (r i * r j)))).Opens, s ∈ U ∧
        Nonempty ((Scheme.Modules.pullback ((fP i j) ⁻¹ᵁ U).ι).obj
            ((Scheme.Modules.pullback (Limits.pullback.fst (ι i) (ι j))).obj (M i)) ≅
          (Scheme.Modules.pullback ((fP i j) ⁻¹ᵁ U).ι).obj
            ((Scheme.Modules.pullback (Limits.pullback.snd (ι i) (ι j))).obj (M j))) := by
    intro i j s
    obtain ⟨U, hqU, hne⟩ := hloc i j ((eP i j).base s)
    refine ⟨Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away (r i * r j)))) ⁻¹ᵁ U, ?_, ?_⟩
    · change (eP i j ≫ Limits.pullback.fst (ι i) (ι j) ≫ ι i ≫ f).base s ∈ U at hqU
      rwa [← hoverS i j, reassoc_of% (hsec i j)] at hqU
    · have hV : (fP i j) ⁻¹ᵁ (Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away (r i * r j)))) ⁻¹ᵁ U) =
          (Limits.pullback.fst (ι i) (ι j) ≫ ι i ≫ f) ⁻¹ᵁ U := by
        rw [← Scheme.Hom.comp_preimage, hoverS]
      rw [hV]
      exact hne

  have hR1 := fun i j : Fin k =>
    AlgebraicGeometry.Scheme.Modules.IsInvertible.exists_iso_pullback_mapIso_eq_of_locally_of_rigidified
      (fP i j) (eP i j) (hsec i j) (hΓ₀ i j) (hΓA i j)
      ((Scheme.Modules.pullback (Limits.pullback.fst (ι i) (ι j))).obj (M i))
      ((Scheme.Modules.pullback (Limits.pullback.snd (ι i) (ι j))).obj (M j))
      ((hM i).pullback _) ((hM j).pullback _) (ρL i j) (ρM i j) (hlocP i j)
  choose φ hφ using hR1
  refine ⟨φ, ?_⟩

  have h0 : ∀ (i j l : Fin k) (π₁₃ : Limits.pullback (Limits.pullback.snd (ι i) (ι j)) (Limits.pullback.fst (ι j) (ι l)) ⟶ Limits.pullback (ι i) (ι l))
      (h₁ : π₁₃ ≫ Limits.pullback.fst (ι i) (ι l) = (Limits.pullback.fst (Limits.pullback.snd (ι i) (ι j)) (Limits.pullback.fst (ι j) (ι l))) ≫ Limits.pullback.fst (ι i) (ι j))
      (h₃ : π₁₃ ≫ Limits.pullback.snd (ι i) (ι l) = (Limits.pullback.snd (Limits.pullback.snd (ι i) (ι j)) (Limits.pullback.fst (ι j) (ι l))) ≫ Limits.pullback.snd (ι j) (ι l)),

      ((Scheme.Modules.pullbackComp (Limits.pullback.fst (Limits.pullback.snd (ι i) (ι j)) (Limits.pullback.fst (ι j) (ι l))) (Limits.pullback.fst (ι i) (ι j))).app (M i)).symm ≪≫
          (Scheme.Modules.pullback (Limits.pullback.fst (Limits.pullback.snd (ι i) (ι j)) (Limits.pullback.fst (ι j) (ι l)))).mapIso (φ i j) ≪≫
          (Scheme.Modules.pullbackComp (Limits.pullback.fst (Limits.pullback.snd (ι i) (ι j)) (Limits.pullback.fst (ι j) (ι l))) (Limits.pullback.snd (ι i) (ι j))).app (M j) ≪≫
          (Scheme.Modules.pullbackCongr (Limits.pullback.condition)).app (M j) ≪≫
          ((Scheme.Modules.pullbackComp (Limits.pullback.snd (Limits.pullback.snd (ι i) (ι j)) (Limits.pullback.fst (ι j) (ι l))) (Limits.pullback.fst (ι j) (ι l))).app (M j)).symm ≪≫
          (Scheme.Modules.pullback (Limits.pullback.snd (Limits.pullback.snd (ι i) (ι j)) (Limits.pullback.fst (ι j) (ι l)))).mapIso (φ j l) ≪≫
          (Scheme.Modules.pullbackComp (Limits.pullback.snd (Limits.pullback.snd (ι i) (ι j)) (Limits.pullback.fst (ι j) (ι l))) (Limits.pullback.snd (ι j) (ι l))).app (M l) ≪≫
          (Scheme.Modules.pullbackCongr h₃.symm).app (M l)
        = (Scheme.Modules.pullbackCongr h₁.symm).app (M i) ≪≫
          ((Scheme.Modules.pullbackComp π₁₃ (Limits.pullback.fst (ι i) (ι l))).app (M i)).symm ≪≫
          (Scheme.Modules.pullback π₁₃).mapIso (φ i l) ≪≫
          (Scheme.Modules.pullbackComp π₁₃ (Limits.pullback.snd (ι i) (ι l))).app (M l) := by
    intro i j l π₁₃ h₁ h₃
    obtain ⟨fT, eT, σ₁₂, σ₂₃, σ₁₃, hTorsionSectionIdeal, hTΓ, hT12, hT23, hT13⟩ := htrip i j l π₁₃ h₁ h₃

    set p1 := Limits.pullback.fst (Limits.pullback.snd (ι i) (ι j)) (Limits.pullback.fst (ι j) (ι l)) with hp1
    set p2 := Limits.pullback.snd (Limits.pullback.snd (ι i) (ι j)) (Limits.pullback.fst (ι j) (ι l)) with hp2
    set u₁₂ := Spec.map (CommRingCat.ofHom σ₁₂.toRingHom) with hu₁₂
    set u₂₃ := Spec.map (CommRingCat.ofHom σ₂₃.toRingHom) with hu₂₃
    set u₁₃ := Spec.map (CommRingCat.ofHom σ₁₃.toRingHom) with hu₁₃
    let ρi := Classical.choice (hrig i)
    let ρj := Classical.choice (hrig j)
    let ρl := Classical.choice (hrig l)

    have hw : ∀ (m : Fin k) {D D' : Type u} [CommRing D] [CommRing D'] [Algebra S D] [Algebra S D']
        (a : B m →ₐ[S] D) (a' : B m →ₐ[S] D')
        (b : D →ₐ[S] Localization.Away (r i * r j * r l)) (b' : D' →ₐ[S] Localization.Away (r i * r j * r l)),
        Spec.map (CommRingCat.ofHom b.toRingHom) ≫ Spec.map (CommRingCat.ofHom a.toRingHom) =
          Spec.map (CommRingCat.ofHom b'.toRingHom) ≫ Spec.map (CommRingCat.ofHom a'.toRingHom) := by
      intro m D D' _ _ _ _ a a' b b'
      rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
      congr 2
      exact congrArg AlgHom.toRingHom
        ((IsLocalization.algHom_subsingleton (Submonoid.powers (r m))).elim (b.comp a) (b'.comp a'))

    have h12 := RigidifiedChartCocycle.mapIso_mapIso_eq_NF eT p1 (eP i j) u₁₂ hT12
      (Limits.pullback.fst (ι i) (ι j)) (Limits.pullback.snd (ι i) (ι j)) (M i) (M j) (e i) (e j) ρi ρj
      (Spec.map (CommRingCat.ofHom (ρ₁ i j).toRingHom)) (Spec.map (CommRingCat.ofHom (ρ₂ i j).toRingHom))
      (hfst i j) (hsnd i j) (φ i j) (hφ i j)
    have h23raw := RigidifiedChartCocycle.mapIso_mapIso_eq_NF eT p2 (eP j l) u₂₃ hT23
      (Limits.pullback.fst (ι j) (ι l)) (Limits.pullback.snd (ι j) (ι l)) (M j) (M l) (e j) (e l) ρj ρl
      (Spec.map (CommRingCat.ofHom (ρ₁ j l).toRingHom)) (Spec.map (CommRingCat.ofHom (ρ₂ j l).toRingHom))
      (hfst j l) (hsnd j l) (φ j l) (hφ j l)
    have h13raw := RigidifiedChartCocycle.mapIso_mapIso_eq_NF eT π₁₃ (eP i l) u₁₃ hT13
      (Limits.pullback.fst (ι i) (ι l)) (Limits.pullback.snd (ι i) (ι l)) (M i) (M l) (e i) (e l) ρi ρl
      (Spec.map (CommRingCat.ofHom (ρ₁ i l).toRingHom)) (Spec.map (CommRingCat.ofHom (ρ₂ i l).toRingHom))
      (hfst i l) (hsnd i l) (φ i l) (hφ i l)

    have P₁ : (eT ≫ p1) ≫ (Limits.pullback.fst (ι i) (ι j)) = (u₁₂ ≫ Spec.map (CommRingCat.ofHom (ρ₁ i j).toRingHom)) ≫ e i := by rw [hT12, Category.assoc, hfst, Category.assoc]
    have P₁' : (eT ≫ π₁₃) ≫ (Limits.pullback.fst (ι i) (ι l)) = (u₁₃ ≫ Spec.map (CommRingCat.ofHom (ρ₁ i l).toRingHom)) ≫ e i := by rw [hT13, Category.assoc, hfst, Category.assoc]
    have P₂ : (eT ≫ p1) ≫ (Limits.pullback.snd (ι i) (ι j)) = (u₁₂ ≫ Spec.map (CommRingCat.ofHom (ρ₂ i j).toRingHom)) ≫ e j := by rw [hT12, Category.assoc, hsnd, Category.assoc]
    have P₂' : (eT ≫ p2) ≫ (Limits.pullback.fst (ι j) (ι l)) = (u₂₃ ≫ Spec.map (CommRingCat.ofHom (ρ₁ j l).toRingHom)) ≫ e j := by rw [hT23, Category.assoc, hfst, Category.assoc]
    have P₃ : (eT ≫ p2) ≫ (Limits.pullback.snd (ι j) (ι l)) = (u₂₃ ≫ Spec.map (CommRingCat.ofHom (ρ₂ j l).toRingHom)) ≫ e l := by rw [hT23, Category.assoc, hsnd, Category.assoc]
    have P₃' : (eT ≫ π₁₃) ≫ (Limits.pullback.snd (ι i) (ι l)) = (u₁₃ ≫ Spec.map (CommRingCat.ofHom (ρ₂ i l).toRingHom)) ≫ e l := by rw [hT13, Category.assoc, hsnd, Category.assoc]

    have c_i : RigidifiedChartCocycle.NF eT p1 (Limits.pullback.fst (ι i) (ι j)) (M i) (e i) ρi (u₁₂ ≫ Spec.map (CommRingCat.ofHom (ρ₁ i j).toRingHom)) P₁ =
        (Scheme.Modules.pullback eT).mapIso ((Scheme.Modules.pullbackComp p1 (Limits.pullback.fst (ι i) (ι j))).app (M i) ≪≫ (Scheme.Modules.pullbackCongr h₁.symm).app (M i) ≪≫ ((Scheme.Modules.pullbackComp π₁₃ (Limits.pullback.fst (ι i) (ι l))).app (M i)).symm) ≪≫ RigidifiedChartCocycle.NF eT π₁₃ (Limits.pullback.fst (ι i) (ι l)) (M i) (e i) ρi (u₁₃ ≫ Spec.map (CommRingCat.ofHom (ρ₁ i l).toRingHom)) P₁' :=
      AlgebraicGeometry.Scheme.Modules.RigidifiedTransportCoherence.nf_coherence (M i) (e i) ρi eT p1 (Limits.pullback.fst (ι i) (ι j)) π₁₃ (Limits.pullback.fst (ι i) (ι l)) h₁.symm _ _
        (hw i (ρ₁ i j) (ρ₁ i l) σ₁₂ σ₁₃) P₁ P₁'
    have c_j : RigidifiedChartCocycle.NF eT p1 (Limits.pullback.snd (ι i) (ι j)) (M j) (e j) ρj (u₁₂ ≫ Spec.map (CommRingCat.ofHom (ρ₂ i j).toRingHom)) P₂ =
        (Scheme.Modules.pullback eT).mapIso ((Scheme.Modules.pullbackComp p1 (Limits.pullback.snd (ι i) (ι j))).app (M j) ≪≫ (Scheme.Modules.pullbackCongr (Limits.pullback.condition)).app (M j) ≪≫ ((Scheme.Modules.pullbackComp p2 (Limits.pullback.fst (ι j) (ι l))).app (M j)).symm) ≪≫ RigidifiedChartCocycle.NF eT p2 (Limits.pullback.fst (ι j) (ι l)) (M j) (e j) ρj (u₂₃ ≫ Spec.map (CommRingCat.ofHom (ρ₁ j l).toRingHom)) P₂' :=
      AlgebraicGeometry.Scheme.Modules.RigidifiedTransportCoherence.nf_coherence (M j) (e j) ρj eT p1 (Limits.pullback.snd (ι i) (ι j)) p2 (Limits.pullback.fst (ι j) (ι l)) Limits.pullback.condition _ _
        (hw j (ρ₂ i j) (ρ₁ j l) σ₁₂ σ₂₃) P₂ P₂'
    have c_l : RigidifiedChartCocycle.NF eT p2 (Limits.pullback.snd (ι j) (ι l)) (M l) (e l) ρl (u₂₃ ≫ Spec.map (CommRingCat.ofHom (ρ₂ j l).toRingHom)) P₃ =
        (Scheme.Modules.pullback eT).mapIso ((Scheme.Modules.pullbackComp p2 (Limits.pullback.snd (ι j) (ι l))).app (M l) ≪≫ (Scheme.Modules.pullbackCongr h₃.symm).app (M l) ≪≫ ((Scheme.Modules.pullbackComp π₁₃ (Limits.pullback.snd (ι i) (ι l))).app (M l)).symm) ≪≫ RigidifiedChartCocycle.NF eT π₁₃ (Limits.pullback.snd (ι i) (ι l)) (M l) (e l) ρl (u₁₃ ≫ Spec.map (CommRingCat.ofHom (ρ₂ i l).toRingHom)) P₃' :=
      AlgebraicGeometry.Scheme.Modules.RigidifiedTransportCoherence.nf_coherence (M l) (e l) ρl eT p2 (Limits.pullback.snd (ι j) (ι l)) π₁₃ (Limits.pullback.snd (ι i) (ι l)) h₃.symm _ _
        (hw l (ρ₂ j l) (ρ₂ i l) σ₂₃ σ₁₃) P₃ P₃'

    have h12' : (Scheme.Modules.pullback eT).mapIso ((Scheme.Modules.pullback p1).mapIso (φ i j)) = RigidifiedChartCocycle.NF eT p1 (Limits.pullback.fst (ι i) (ι j)) (M i) (e i) ρi (u₁₂ ≫ Spec.map (CommRingCat.ofHom (ρ₁ i j).toRingHom)) P₁ ≪≫ (RigidifiedChartCocycle.NF eT p1 (Limits.pullback.snd (ι i) (ι j)) (M j) (e j) ρj (u₁₂ ≫ Spec.map (CommRingCat.ofHom (ρ₂ i j).toRingHom)) P₂).symm := h12
    have h23c : (Scheme.Modules.pullback eT).mapIso (((Scheme.Modules.pullbackComp p1 (Limits.pullback.snd (ι i) (ι j))).app (M j) ≪≫ (Scheme.Modules.pullbackCongr (Limits.pullback.condition)).app (M j) ≪≫ ((Scheme.Modules.pullbackComp p2 (Limits.pullback.fst (ι j) (ι l))).app (M j)).symm) ≪≫ ((Scheme.Modules.pullback p2).mapIso (φ j l)) ≪≫ ((Scheme.Modules.pullbackComp p2 (Limits.pullback.snd (ι j) (ι l))).app (M l) ≪≫ (Scheme.Modules.pullbackCongr h₃.symm).app (M l) ≪≫ ((Scheme.Modules.pullbackComp π₁₃ (Limits.pullback.snd (ι i) (ι l))).app (M l)).symm)) = ((Scheme.Modules.pullback eT).mapIso ((Scheme.Modules.pullbackComp p1 (Limits.pullback.snd (ι i) (ι j))).app (M j) ≪≫ (Scheme.Modules.pullbackCongr (Limits.pullback.condition)).app (M j) ≪≫ ((Scheme.Modules.pullbackComp p2 (Limits.pullback.fst (ι j) (ι l))).app (M j)).symm) ≪≫ RigidifiedChartCocycle.NF eT p2 (Limits.pullback.fst (ι j) (ι l)) (M j) (e j) ρj (u₂₃ ≫ Spec.map (CommRingCat.ofHom (ρ₁ j l).toRingHom)) P₂') ≪≫ (RigidifiedChartCocycle.NF eT π₁₃ (Limits.pullback.snd (ι i) (ι l)) (M l) (e l) ρl (u₁₃ ≫ Spec.map (CommRingCat.ofHom (ρ₂ i l).toRingHom)) P₃').symm :=
      calc (Scheme.Modules.pullback eT).mapIso (((Scheme.Modules.pullbackComp p1 (Limits.pullback.snd (ι i) (ι j))).app (M j) ≪≫ (Scheme.Modules.pullbackCongr (Limits.pullback.condition)).app (M j) ≪≫ ((Scheme.Modules.pullbackComp p2 (Limits.pullback.fst (ι j) (ι l))).app (M j)).symm) ≪≫ ((Scheme.Modules.pullback p2).mapIso (φ j l)) ≪≫ ((Scheme.Modules.pullbackComp p2 (Limits.pullback.snd (ι j) (ι l))).app (M l) ≪≫ (Scheme.Modules.pullbackCongr h₃.symm).app (M l) ≪≫ ((Scheme.Modules.pullbackComp π₁₃ (Limits.pullback.snd (ι i) (ι l))).app (M l)).symm))
          = (Scheme.Modules.pullback eT).mapIso ((Scheme.Modules.pullbackComp p1 (Limits.pullback.snd (ι i) (ι j))).app (M j) ≪≫ (Scheme.Modules.pullbackCongr (Limits.pullback.condition)).app (M j) ≪≫ ((Scheme.Modules.pullbackComp p2 (Limits.pullback.fst (ι j) (ι l))).app (M j)).symm) ≪≫ ((Scheme.Modules.pullback eT).mapIso ((Scheme.Modules.pullback p2).mapIso (φ j l)) ≪≫ (Scheme.Modules.pullback eT).mapIso ((Scheme.Modules.pullbackComp p2 (Limits.pullback.snd (ι j) (ι l))).app (M l) ≪≫ (Scheme.Modules.pullbackCongr h₃.symm).app (M l) ≪≫ ((Scheme.Modules.pullbackComp π₁₃ (Limits.pullback.snd (ι i) (ι l))).app (M l)).symm)) :=
            ((Scheme.Modules.pullback eT).mapIso_trans _ _).trans (congrArg (fun z => (Scheme.Modules.pullback eT).mapIso ((Scheme.Modules.pullbackComp p1 (Limits.pullback.snd (ι i) (ι j))).app (M j) ≪≫ (Scheme.Modules.pullbackCongr (Limits.pullback.condition)).app (M j) ≪≫ ((Scheme.Modules.pullbackComp p2 (Limits.pullback.fst (ι j) (ι l))).app (M j)).symm) ≪≫ z) ((Scheme.Modules.pullback eT).mapIso_trans _ _))
        _ = (Scheme.Modules.pullback eT).mapIso ((Scheme.Modules.pullbackComp p1 (Limits.pullback.snd (ι i) (ι j))).app (M j) ≪≫ (Scheme.Modules.pullbackCongr (Limits.pullback.condition)).app (M j) ≪≫ ((Scheme.Modules.pullbackComp p2 (Limits.pullback.fst (ι j) (ι l))).app (M j)).symm) ≪≫ ((RigidifiedChartCocycle.NF eT p2 (Limits.pullback.fst (ι j) (ι l)) (M j) (e j) ρj (u₂₃ ≫ Spec.map (CommRingCat.ofHom (ρ₁ j l).toRingHom)) P₂' ≪≫ (RigidifiedChartCocycle.NF eT p2 (Limits.pullback.snd (ι j) (ι l)) (M l) (e l) ρl (u₂₃ ≫ Spec.map (CommRingCat.ofHom (ρ₂ j l).toRingHom)) P₃).symm) ≪≫ (Scheme.Modules.pullback eT).mapIso ((Scheme.Modules.pullbackComp p2 (Limits.pullback.snd (ι j) (ι l))).app (M l) ≪≫ (Scheme.Modules.pullbackCongr h₃.symm).app (M l) ≪≫ ((Scheme.Modules.pullbackComp π₁₃ (Limits.pullback.snd (ι i) (ι l))).app (M l)).symm)) :=
            congrArg (fun z => (Scheme.Modules.pullback eT).mapIso ((Scheme.Modules.pullbackComp p1 (Limits.pullback.snd (ι i) (ι j))).app (M j) ≪≫ (Scheme.Modules.pullbackCongr (Limits.pullback.condition)).app (M j) ≪≫ ((Scheme.Modules.pullbackComp p2 (Limits.pullback.fst (ι j) (ι l))).app (M j)).symm) ≪≫ (z ≪≫ (Scheme.Modules.pullback eT).mapIso ((Scheme.Modules.pullbackComp p2 (Limits.pullback.snd (ι j) (ι l))).app (M l) ≪≫ (Scheme.Modules.pullbackCongr h₃.symm).app (M l) ≪≫ ((Scheme.Modules.pullbackComp π₁₃ (Limits.pullback.snd (ι i) (ι l))).app (M l)).symm))) h23raw
        _ = (Scheme.Modules.pullback eT).mapIso ((Scheme.Modules.pullbackComp p1 (Limits.pullback.snd (ι i) (ι j))).app (M j) ≪≫ (Scheme.Modules.pullbackCongr (Limits.pullback.condition)).app (M j) ≪≫ ((Scheme.Modules.pullbackComp p2 (Limits.pullback.fst (ι j) (ι l))).app (M j)).symm) ≪≫ ((RigidifiedChartCocycle.NF eT p2 (Limits.pullback.fst (ι j) (ι l)) (M j) (e j) ρj (u₂₃ ≫ Spec.map (CommRingCat.ofHom (ρ₁ j l).toRingHom)) P₂' ≪≫ ((Scheme.Modules.pullback eT).mapIso ((Scheme.Modules.pullbackComp p2 (Limits.pullback.snd (ι j) (ι l))).app (M l) ≪≫ (Scheme.Modules.pullbackCongr h₃.symm).app (M l) ≪≫ ((Scheme.Modules.pullbackComp π₁₃ (Limits.pullback.snd (ι i) (ι l))).app (M l)).symm) ≪≫ RigidifiedChartCocycle.NF eT π₁₃ (Limits.pullback.snd (ι i) (ι l)) (M l) (e l) ρl (u₁₃ ≫ Spec.map (CommRingCat.ofHom (ρ₂ i l).toRingHom)) P₃').symm) ≪≫ (Scheme.Modules.pullback eT).mapIso ((Scheme.Modules.pullbackComp p2 (Limits.pullback.snd (ι j) (ι l))).app (M l) ≪≫ (Scheme.Modules.pullbackCongr h₃.symm).app (M l) ≪≫ ((Scheme.Modules.pullbackComp π₁₃ (Limits.pullback.snd (ι i) (ι l))).app (M l)).symm)) :=
            congrArg (fun z => (Scheme.Modules.pullback eT).mapIso ((Scheme.Modules.pullbackComp p1 (Limits.pullback.snd (ι i) (ι j))).app (M j) ≪≫ (Scheme.Modules.pullbackCongr (Limits.pullback.condition)).app (M j) ≪≫ ((Scheme.Modules.pullbackComp p2 (Limits.pullback.fst (ι j) (ι l))).app (M j)).symm) ≪≫ ((RigidifiedChartCocycle.NF eT p2 (Limits.pullback.fst (ι j) (ι l)) (M j) (e j) ρj (u₂₃ ≫ Spec.map (CommRingCat.ofHom (ρ₁ j l).toRingHom)) P₂' ≪≫ Iso.symm z) ≪≫ (Scheme.Modules.pullback eT).mapIso ((Scheme.Modules.pullbackComp p2 (Limits.pullback.snd (ι j) (ι l))).app (M l) ≪≫ (Scheme.Modules.pullbackCongr h₃.symm).app (M l) ≪≫ ((Scheme.Modules.pullbackComp π₁₃ (Limits.pullback.snd (ι i) (ι l))).app (M l)).symm))) c_l
        _ = ((Scheme.Modules.pullback eT).mapIso ((Scheme.Modules.pullbackComp p1 (Limits.pullback.snd (ι i) (ι j))).app (M j) ≪≫ (Scheme.Modules.pullbackCongr (Limits.pullback.condition)).app (M j) ≪≫ ((Scheme.Modules.pullbackComp p2 (Limits.pullback.fst (ι j) (ι l))).app (M j)).symm) ≪≫ RigidifiedChartCocycle.NF eT p2 (Limits.pullback.fst (ι j) (ι l)) (M j) (e j) ρj (u₂₃ ≫ Spec.map (CommRingCat.ofHom (ρ₁ j l).toRingHom)) P₂') ≪≫ (RigidifiedChartCocycle.NF eT π₁₃ (Limits.pullback.snd (ι i) (ι l)) (M l) (e l) ρl (u₁₃ ≫ Spec.map (CommRingCat.ofHom (ρ₂ i l).toRingHom)) P₃').symm := by
            simp only [Iso.trans_symm, Iso.trans_assoc, Iso.symm_self_id, Iso.trans_refl]
            try (dsimp only [Functor.comp_obj]); try rfl
    have h23 : (Scheme.Modules.pullback eT).mapIso (((Scheme.Modules.pullbackComp p1 (Limits.pullback.snd (ι i) (ι j))).app (M j) ≪≫ (Scheme.Modules.pullbackCongr (Limits.pullback.condition)).app (M j) ≪≫ ((Scheme.Modules.pullbackComp p2 (Limits.pullback.fst (ι j) (ι l))).app (M j)).symm) ≪≫ ((Scheme.Modules.pullback p2).mapIso (φ j l)) ≪≫ ((Scheme.Modules.pullbackComp p2 (Limits.pullback.snd (ι j) (ι l))).app (M l) ≪≫ (Scheme.Modules.pullbackCongr h₃.symm).app (M l) ≪≫ ((Scheme.Modules.pullbackComp π₁₃ (Limits.pullback.snd (ι i) (ι l))).app (M l)).symm)) = RigidifiedChartCocycle.NF eT p1 (Limits.pullback.snd (ι i) (ι j)) (M j) (e j) ρj (u₁₂ ≫ Spec.map (CommRingCat.ofHom (ρ₂ i j).toRingHom)) P₂ ≪≫ (RigidifiedChartCocycle.NF eT π₁₃ (Limits.pullback.snd (ι i) (ι l)) (M l) (e l) ρl (u₁₃ ≫ Spec.map (CommRingCat.ofHom (ρ₂ i l).toRingHom)) P₃').symm :=
      h23c.trans (congrArg (fun z => z ≪≫ (RigidifiedChartCocycle.NF eT π₁₃ (Limits.pullback.snd (ι i) (ι l)) (M l) (e l) ρl (u₁₃ ≫ Spec.map (CommRingCat.ofHom (ρ₂ i l).toRingHom)) P₃').symm) c_j.symm)
    have h13 : (Scheme.Modules.pullback eT).mapIso (((Scheme.Modules.pullbackComp p1 (Limits.pullback.fst (ι i) (ι j))).app (M i) ≪≫ (Scheme.Modules.pullbackCongr h₁.symm).app (M i) ≪≫ ((Scheme.Modules.pullbackComp π₁₃ (Limits.pullback.fst (ι i) (ι l))).app (M i)).symm) ≪≫ ((Scheme.Modules.pullback π₁₃).mapIso (φ i l))) = RigidifiedChartCocycle.NF eT p1 (Limits.pullback.fst (ι i) (ι j)) (M i) (e i) ρi (u₁₂ ≫ Spec.map (CommRingCat.ofHom (ρ₁ i j).toRingHom)) P₁ ≪≫ (RigidifiedChartCocycle.NF eT π₁₃ (Limits.pullback.snd (ι i) (ι l)) (M l) (e l) ρl (u₁₃ ≫ Spec.map (CommRingCat.ofHom (ρ₂ i l).toRingHom)) P₃').symm :=
      calc (Scheme.Modules.pullback eT).mapIso (((Scheme.Modules.pullbackComp p1 (Limits.pullback.fst (ι i) (ι j))).app (M i) ≪≫ (Scheme.Modules.pullbackCongr h₁.symm).app (M i) ≪≫ ((Scheme.Modules.pullbackComp π₁₃ (Limits.pullback.fst (ι i) (ι l))).app (M i)).symm) ≪≫ ((Scheme.Modules.pullback π₁₃).mapIso (φ i l)))
          = (Scheme.Modules.pullback eT).mapIso ((Scheme.Modules.pullbackComp p1 (Limits.pullback.fst (ι i) (ι j))).app (M i) ≪≫ (Scheme.Modules.pullbackCongr h₁.symm).app (M i) ≪≫ ((Scheme.Modules.pullbackComp π₁₃ (Limits.pullback.fst (ι i) (ι l))).app (M i)).symm) ≪≫ (Scheme.Modules.pullback eT).mapIso ((Scheme.Modules.pullback π₁₃).mapIso (φ i l)) := (Scheme.Modules.pullback eT).mapIso_trans _ _
        _ = (Scheme.Modules.pullback eT).mapIso ((Scheme.Modules.pullbackComp p1 (Limits.pullback.fst (ι i) (ι j))).app (M i) ≪≫ (Scheme.Modules.pullbackCongr h₁.symm).app (M i) ≪≫ ((Scheme.Modules.pullbackComp π₁₃ (Limits.pullback.fst (ι i) (ι l))).app (M i)).symm) ≪≫ (RigidifiedChartCocycle.NF eT π₁₃ (Limits.pullback.fst (ι i) (ι l)) (M i) (e i) ρi (u₁₃ ≫ Spec.map (CommRingCat.ofHom (ρ₁ i l).toRingHom)) P₁' ≪≫ (RigidifiedChartCocycle.NF eT π₁₃ (Limits.pullback.snd (ι i) (ι l)) (M l) (e l) ρl (u₁₃ ≫ Spec.map (CommRingCat.ofHom (ρ₂ i l).toRingHom)) P₃').symm) := congrArg (fun z => (Scheme.Modules.pullback eT).mapIso ((Scheme.Modules.pullbackComp p1 (Limits.pullback.fst (ι i) (ι j))).app (M i) ≪≫ (Scheme.Modules.pullbackCongr h₁.symm).app (M i) ≪≫ ((Scheme.Modules.pullbackComp π₁₃ (Limits.pullback.fst (ι i) (ι l))).app (M i)).symm) ≪≫ z) h13raw
        _ = ((Scheme.Modules.pullback eT).mapIso ((Scheme.Modules.pullbackComp p1 (Limits.pullback.fst (ι i) (ι j))).app (M i) ≪≫ (Scheme.Modules.pullbackCongr h₁.symm).app (M i) ≪≫ ((Scheme.Modules.pullbackComp π₁₃ (Limits.pullback.fst (ι i) (ι l))).app (M i)).symm) ≪≫ RigidifiedChartCocycle.NF eT π₁₃ (Limits.pullback.fst (ι i) (ι l)) (M i) (e i) ρi (u₁₃ ≫ Spec.map (CommRingCat.ofHom (ρ₁ i l).toRingHom)) P₁') ≪≫ (RigidifiedChartCocycle.NF eT π₁₃ (Limits.pullback.snd (ι i) (ι l)) (M l) (e l) ρl (u₁₃ ≫ Spec.map (CommRingCat.ofHom (ρ₂ i l).toRingHom)) P₃').symm := (Iso.trans_assoc _ _ _).symm
        _ = RigidifiedChartCocycle.NF eT p1 (Limits.pullback.fst (ι i) (ι j)) (M i) (e i) ρi (u₁₂ ≫ Spec.map (CommRingCat.ofHom (ρ₁ i j).toRingHom)) P₁ ≪≫ (RigidifiedChartCocycle.NF eT π₁₃ (Limits.pullback.snd (ι i) (ι l)) (M l) (e l) ρl (u₁₃ ≫ Spec.map (CommRingCat.ofHom (ρ₂ i l).toRingHom)) P₃').symm := congrArg (fun z => z ≪≫ (RigidifiedChartCocycle.NF eT π₁₃ (Limits.pullback.snd (ι i) (ι l)) (M l) (e l) ρl (u₁₃ ≫ Spec.map (CommRingCat.ofHom (ρ₂ i l).toRingHom)) P₃').symm) c_i.symm

    have hR2 : ((Scheme.Modules.pullback p1).mapIso (φ i j)) ≪≫ (((Scheme.Modules.pullbackComp p1 (Limits.pullback.snd (ι i) (ι j))).app (M j) ≪≫ (Scheme.Modules.pullbackCongr (Limits.pullback.condition)).app (M j) ≪≫ ((Scheme.Modules.pullbackComp p2 (Limits.pullback.fst (ι j) (ι l))).app (M j)).symm) ≪≫ ((Scheme.Modules.pullback p2).mapIso (φ j l)) ≪≫ ((Scheme.Modules.pullbackComp p2 (Limits.pullback.snd (ι j) (ι l))).app (M l) ≪≫ (Scheme.Modules.pullbackCongr h₃.symm).app (M l) ≪≫ ((Scheme.Modules.pullbackComp π₁₃ (Limits.pullback.snd (ι i) (ι l))).app (M l)).symm)) = (((Scheme.Modules.pullbackComp p1 (Limits.pullback.fst (ι i) (ι j))).app (M i) ≪≫ (Scheme.Modules.pullbackCongr h₁.symm).app (M i) ≪≫ ((Scheme.Modules.pullbackComp π₁₃ (Limits.pullback.fst (ι i) (ι l))).app (M i)).symm) ≪≫ ((Scheme.Modules.pullback π₁₃).mapIso (φ i l))) :=
      AlgebraicGeometry.Scheme.Modules.IsInvertible.trans_eq_of_pullback_mapIso_eq_of_surjective_appTop fT eT hTorsionSectionIdeal hTΓ
        ((Scheme.Modules.pullback p1).obj ((Scheme.Modules.pullback (Limits.pullback.fst (ι i) (ι j))).obj (M i)))
        ((Scheme.Modules.pullback p1).obj ((Scheme.Modules.pullback (Limits.pullback.snd (ι i) (ι j))).obj (M j)))
        ((Scheme.Modules.pullback π₁₃).obj ((Scheme.Modules.pullback (Limits.pullback.snd (ι i) (ι l))).obj (M l)))
        (((hM i).pullback _).pullback _)
        (RigidifiedChartCocycle.NF eT p1 (Limits.pullback.fst (ι i) (ι j)) (M i) (e i) ρi (u₁₂ ≫ Spec.map (CommRingCat.ofHom (ρ₁ i j).toRingHom)) P₁) (RigidifiedChartCocycle.NF eT p1 (Limits.pullback.snd (ι i) (ι j)) (M j) (e j) ρj (u₁₂ ≫ Spec.map (CommRingCat.ofHom (ρ₂ i j).toRingHom)) P₂) (RigidifiedChartCocycle.NF eT π₁₃ (Limits.pullback.snd (ι i) (ι l)) (M l) (e l) ρl (u₁₃ ≫ Spec.map (CommRingCat.ofHom (ρ₂ i l).toRingHom)) P₃')
        ((Scheme.Modules.pullback p1).mapIso (φ i j)) (((Scheme.Modules.pullbackComp p1 (Limits.pullback.snd (ι i) (ι j))).app (M j) ≪≫ (Scheme.Modules.pullbackCongr (Limits.pullback.condition)).app (M j) ≪≫ ((Scheme.Modules.pullbackComp p2 (Limits.pullback.fst (ι j) (ι l))).app (M j)).symm) ≪≫ ((Scheme.Modules.pullback p2).mapIso (φ j l)) ≪≫ ((Scheme.Modules.pullbackComp p2 (Limits.pullback.snd (ι j) (ι l))).app (M l) ≪≫ (Scheme.Modules.pullbackCongr h₃.symm).app (M l) ≪≫ ((Scheme.Modules.pullbackComp π₁₃ (Limits.pullback.snd (ι i) (ι l))).app (M l)).symm)) (((Scheme.Modules.pullbackComp p1 (Limits.pullback.fst (ι i) (ι j))).app (M i) ≪≫ (Scheme.Modules.pullbackCongr h₁.symm).app (M i) ≪≫ ((Scheme.Modules.pullbackComp π₁₃ (Limits.pullback.fst (ι i) (ι l))).app (M i)).symm) ≪≫ ((Scheme.Modules.pullback π₁₃).mapIso (φ i l))) h12' h23 h13
    have hfin := congrArg (fun Φ => ((Scheme.Modules.pullbackComp p1 (Limits.pullback.fst (ι i) (ι j))).app (M i)).symm ≪≫ Φ ≪≫ (Scheme.Modules.pullbackComp π₁₃ (Limits.pullback.snd (ι i) (ι l))).app (M l)) hR2
    dsimp only [Functor.comp_obj] at hfin ⊢
    simp only [Iso.trans_assoc, Iso.symm_self_id_assoc, Iso.symm_self_id, Iso.trans_refl] at hfin
    exact hfin

  have key := AlgebraicGeometry.Scheme.Modules.forall_pullback_cocycle_of_cocycle_pullback_snd_fst
    (I := ULift.{u, 0} (Fin k)) (X := fun i => A' i.down) (fun i => ι i.down) (fun i => M i.down)
    (fun i j => φ i.down j.down) (fun i j l π₁₃ h₁ h₃ => h0 i.down j.down l.down π₁₃ h₁ h₃)
  intro i j l T π₁₂ π₂₃ π₁₃ h₂ h₁ h₃
  exact key ⟨i⟩ ⟨j⟩ ⟨l⟩ T π₁₂ π₂₃ π₁₃ h₂ h₁ h₃
end S_AlgebraicGeometry_Scheme_Modules_IsInvertible_exists_pullback_iso_cocycle_of_charts_of_rigidified_of_surjective_appTop
end FermatProofs
end
section
attribute [-instance] AlgebraicGeometry.Scheme.PresheafOfModules.symmetricCategory SheafOfModules.instFaithfulRingSheafPModToPMod SheafOfModules.symmetricCategory AlgebraicGeometry.Scheme.PresheafOfModules.monoidalCategory AlgebraicGeometry.Scheme.PresheafOfModules.monoidalClosed SheafOfModules.instFullRingSheafPModToPMod SheafOfModules.monoidalCategory AlgebraicGeometry.Scheme.Modules.symmetricCategory SheafOfModules.monoidalClosed SheafOfModules.instIsLocalizationPModRingSheafSheafifyFunctorPresheafW SheafOfModules.sheafifyFunctor_monoidal AlgebraicGeometry.Scheme.Modules.monoidalClosed AlgebraicGeometry.instMonoidalPresheafOfModulesModulesSheafify AlgebraicGeometry.Scheme.Modules.monoidalCategory PresheafOfModules.instMonoidalClosed PresheafOfModules.InternalHom.instModuleCarrierObjOppositeCommRingCatSubtypePiFamilyMemAddSubgroupNaturalFamilies PresheafOfModules.InternalHom.instModuleCarrierObjOppositeRingCatCompCommRingCatForget₂RingHomCarrierCarrierAbPresheaf PresheafOfModules.InternalHom.instSMulCarrierObjOppositeCommRingCatSubtypePiFamilyMemAddSubgroupNaturalFamilies
attribute [-simp] AlgebraicGeometry.Scheme.Modules.toUnitSection_ofUnitSection AlgebraicGeometry.Scheme.Modules.pullbackSection_def AlgebraicGeometry.Scheme.Modules.ofUnitSection_toUnitSection SheafOfModules.tensorUnit_eq AlgebraicGeometry.Scheme.Modules.tensorUnit_eq PresheafOfModules.InternalHom.presheaf_map_apply PresheafOfModules.InternalHom.curryFamily_app PresheafOfModules.InternalHom.add_app PresheafOfModules.InternalHom.smul_app PresheafOfModules.InternalHom.zero_app PresheafOfModules.ihomObj_map_val PresheafOfModules.ihomFunctor_map PresheafOfModules.InternalHom.restrict_app PresheafOfModules.InternalHom.postcomp_app PresheafOfModules.InternalHom.neg_app PresheafOfModules.curry'_app_val PresheafOfModules.InternalHom.presheaf_obj PresheafOfModules.ihomFunctor_obj PresheafOfModules.ihomObj_obj PresheafOfModules.InternalHom.sub_app PresheafOfModules.ihomMap_app_val AlgebraicGeometry.RelEffCartierDiv.toRelEffDivisor_ofRelEffDivisor AlgebraicGeometry.RelEffCartierDiv.toRelEffDivisor_I AlgebraicGeometry.mapOnProdOver_fst_assoc AlgebraicGeometry.RelEffCartierDiv.mk.sizeOf_spec AlgebraicGeometry.RelEffCartierDiv.mk.injEq AlgebraicGeometry.mapOnProdOver_snd AlgebraicGeometry.mapOnProdOver_fst AlgebraicGeometry.mapOnProdOver_snd_assoc AlgebraicGeometry.mapOnProdOver_id AlgebraicCurve.RelEffDivisor.mk.sizeOf_spec AlgebraicCurve.mapOnProd_fst AlgebraicCurve.mapOnProd_fst_assoc AlgebraicCurve.mapOnProd_snd AlgebraicCurve.UnivDivisorPack.mk.injEq AlgebraicCurve.RelEffDivisor.mk.injEq AlgebraicCurve.UnivDivisorPack.mk.sizeOf_spec AlgebraicCurve.mapOnProd_snd_assoc AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_neg AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_zero
attribute [-simp] AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_sub AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_add

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open scoped TensorProduct

universe u

theorem AlgebraicGeometry.Scheme.Modules.IsInvertible.exists_pullback_iso_cocycle_of_charts_of_rigidified_of_surjective_appTop
    {S : Type u} [CommRing S] {k : ℕ} (r : Fin k → S) (hr : Ideal.span (Set.range r) = ⊤)
    (B : Fin k → Type u) [∀ i, CommRing (B i)] [∀ i, Algebra S (B i)] [∀ i, IsLocalization.Away (r i) (B i)]
    {Y : Scheme.{u}} (f : Y ⟶ Spec (CommRingCat.of S))
    {A' : Fin k → Scheme.{u}} (f' : ∀ i, A' i ⟶ Spec (CommRingCat.of (B i))) (ι : ∀ i, A' i ⟶ Y)
    [∀ i, IsOpenImmersion (ι i)]
    (hsq : ∀ i, CategoryTheory.IsPullback (ι i) (f' i) f (Spec.map (CommRingCat.ofHom (algebraMap S (B i)))))
    (hsurj : ∀ y : ↥Y, ∃ (i : Fin k) (x : ↥(A' i)), (ι i).base x = y)
    (hΓ : ∀ i, Function.Surjective ((f' i).appTop).hom ∧
      ∀ r : B i, Function.Surjective
        ((pullback.snd (f' i) (Spec.map (CommRingCat.ofHom (algebraMap (B i) (Localization.Away r))))).appTop).hom)
    (e : ∀ i, Spec (CommRingCat.of (B i)) ⟶ A' i) (he : ∀ i, e i ≫ f' i = 𝟙 _)
    (heagree : ∀ (i j : Fin k) (C : Type u) [CommRing C] [Algebra S C] [IsLocalization.Away (r i * r j) C]
        (ρ₁ : B i →ₐ[S] C) (ρ₂ : B j →ₐ[S] C),
        Spec.map (CommRingCat.ofHom ρ₁.toRingHom) ≫ e i ≫ ι i = Spec.map (CommRingCat.ofHom ρ₂.toRingHom) ≫ e j ≫ ι j)
    (M : ∀ i, (A' i).Modules) (hM : ∀ i, Scheme.Modules.IsInvertible (M i))
    (hrig : ∀ i, Nonempty ((Scheme.Modules.pullback (e i)).obj (M i) ≅ SheafOfModules.unit (Spec (CommRingCat.of (B i))).ringCatSheaf))
    (hloc : ∀ (i j : Fin k) (q : ↥(Limits.pullback (ι i) (ι j))), ∃ U : (Spec (CommRingCat.of S)).Opens,
        (pullback.fst (ι i) (ι j) ≫ ι i ≫ f).base q ∈ U ∧
        Nonempty
          ((Scheme.Modules.pullback ((pullback.fst (ι i) (ι j) ≫ ι i ≫ f) ⁻¹ᵁ U).ι).obj
              ((Scheme.Modules.pullback (pullback.fst (ι i) (ι j))).obj (M i)) ≅
            (Scheme.Modules.pullback ((pullback.fst (ι i) (ι j) ≫ ι i ≫ f) ⁻¹ᵁ U).ι).obj
              ((Scheme.Modules.pullback (pullback.snd (ι i) (ι j))).obj (M j)))) :
    ∃ φ : ∀ i j : Fin k,
        (Scheme.Modules.pullback (Limits.pullback.fst (ι i) (ι j))).obj (M i) ≅
          (Scheme.Modules.pullback (Limits.pullback.snd (ι i) (ι j))).obj (M j),
      ∀ (i j l : Fin k) (T : Scheme.{u})
      (π₁₂ : T ⟶ Limits.pullback (ι i) (ι j)) (π₂₃ : T ⟶ Limits.pullback (ι j) (ι l)) (π₁₃ : T ⟶ Limits.pullback (ι i) (ι l))
      (h₂ : π₁₂ ≫ Limits.pullback.snd (ι i) (ι j) = π₂₃ ≫ Limits.pullback.fst (ι j) (ι l))
      (h₁ : π₁₃ ≫ Limits.pullback.fst (ι i) (ι l) = π₁₂ ≫ Limits.pullback.fst (ι i) (ι j))
      (h₃ : π₁₃ ≫ Limits.pullback.snd (ι i) (ι l) = π₂₃ ≫ Limits.pullback.snd (ι j) (ι l)),

      ((Scheme.Modules.pullbackComp π₁₂ (Limits.pullback.fst (ι i) (ι j))).app (M i)).symm ≪≫
          (Scheme.Modules.pullback π₁₂).mapIso (φ i j) ≪≫
          (Scheme.Modules.pullbackComp π₁₂ (Limits.pullback.snd (ι i) (ι j))).app (M j) ≪≫
          (Scheme.Modules.pullbackCongr h₂).app (M j) ≪≫
          ((Scheme.Modules.pullbackComp π₂₃ (Limits.pullback.fst (ι j) (ι l))).app (M j)).symm ≪≫
          (Scheme.Modules.pullback π₂₃).mapIso (φ j l) ≪≫
          (Scheme.Modules.pullbackComp π₂₃ (Limits.pullback.snd (ι j) (ι l))).app (M l) ≪≫
          (Scheme.Modules.pullbackCongr h₃.symm).app (M l)
        = (Scheme.Modules.pullbackCongr h₁.symm).app (M i) ≪≫
          ((Scheme.Modules.pullbackComp π₁₃ (Limits.pullback.fst (ι i) (ι l))).app (M i)).symm ≪≫
          (Scheme.Modules.pullback π₁₃).mapIso (φ i l) ≪≫
          (Scheme.Modules.pullbackComp π₁₃ (Limits.pullback.snd (ι i) (ι l))).app (M l) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_exists_pullback_iso_cocycle_of_charts_of_rigidified_of_surjective_appTop.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_of_forall_pullback_iso_of_isOpenImmersion

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u v

theorem solution
    {Y : Scheme.{u}} {I : Type v} {X : I → Scheme.{u}} (ι : ∀ i, X i ⟶ Y) [∀ i, IsOpenImmersion (ι i)]
    (hι : ∀ y : ↥Y, ∃ (i : I) (x : ↥(X i)), (ι i).base x = y)
    (M : ∀ i, (X i).Modules) (hM : ∀ i, Scheme.Modules.IsInvertible (M i))
    (Mg : Y.Modules) (ψ : ∀ i, (Scheme.Modules.pullback (ι i)).obj Mg ≅ M i) :
    Scheme.Modules.IsInvertible Mg := by
  refine ⟨fun y => ?_⟩
  obtain ⟨i, x, rfl⟩ := hι y
  obtain ⟨U, hxU, ⟨eU⟩⟩ := (hM i).exists_trivialization x
  let e := Scheme.Hom.isoImage (ι i) U
  have hV : ((ι i) ''ᵁ U).ι = e.inv ≫ U.ι ≫ ι i :=
    (Iso.eq_inv_comp e).mpr (Scheme.Hom.isoImage_hom_ι (ι i) U)
  refine ⟨(ι i) ''ᵁ U, (Scheme.Hom.apply_mem_image_iff (ι i)).mpr hxU, ⟨?_⟩⟩
  exact (Scheme.Modules.pullbackCongr hV).app Mg ≪≫
    ((Scheme.Modules.pullbackComp e.inv (U.ι ≫ ι i)).app Mg).symm ≪≫
    (Scheme.Modules.pullback e.inv).mapIso
      (((Scheme.Modules.pullbackComp U.ι (ι i)).app Mg).symm ≪≫ (Scheme.Modules.pullback U.ι).mapIso (ψ i) ≪≫ eU) ≪≫
    Scheme.Modules.pullbackUnitIso e.inv
end S_AlgebraicGeometry_Scheme_Modules_IsInvertible_of_forall_pullback_iso_of_isOpenImmersion
end FermatProofs
end
section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u v

theorem AlgebraicGeometry.Scheme.Modules.IsInvertible.of_forall_pullback_iso_of_isOpenImmersion
    {Y : Scheme.{u}} {I : Type v} {X : I → Scheme.{u}} (ι : ∀ i, X i ⟶ Y) [∀ i, IsOpenImmersion (ι i)]
    (hι : ∀ y : ↥Y, ∃ (i : I) (x : ↥(X i)), (ι i).base x = y)
    (M : ∀ i, (X i).Modules) (hM : ∀ i, Scheme.Modules.IsInvertible (M i))
    (Mg : Y.Modules) (ψ : ∀ i, (Scheme.Modules.pullback (ι i)).obj Mg ≅ M i) :
    Scheme.Modules.IsInvertible Mg := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_of_forall_pullback_iso_of_isOpenImmersion.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_exists_forall_pullback_iso_of_charts_of_rigidified_of_surjective_appTop
attribute [-instance] AlgebraicGeometry.Scheme.PresheafOfModules.symmetricCategory SheafOfModules.instFaithfulRingSheafPModToPMod SheafOfModules.symmetricCategory AlgebraicGeometry.Scheme.PresheafOfModules.monoidalCategory AlgebraicGeometry.Scheme.PresheafOfModules.monoidalClosed SheafOfModules.instFullRingSheafPModToPMod SheafOfModules.monoidalCategory AlgebraicGeometry.Scheme.Modules.symmetricCategory SheafOfModules.monoidalClosed SheafOfModules.instIsLocalizationPModRingSheafSheafifyFunctorPresheafW SheafOfModules.sheafifyFunctor_monoidal AlgebraicGeometry.Scheme.Modules.monoidalClosed AlgebraicGeometry.instMonoidalPresheafOfModulesModulesSheafify AlgebraicGeometry.Scheme.Modules.monoidalCategory PresheafOfModules.instMonoidalClosed PresheafOfModules.InternalHom.instModuleCarrierObjOppositeCommRingCatSubtypePiFamilyMemAddSubgroupNaturalFamilies PresheafOfModules.InternalHom.instModuleCarrierObjOppositeRingCatCompCommRingCatForget₂RingHomCarrierCarrierAbPresheaf PresheafOfModules.InternalHom.instSMulCarrierObjOppositeCommRingCatSubtypePiFamilyMemAddSubgroupNaturalFamilies
attribute [-simp] AlgebraicGeometry.Scheme.Modules.toUnitSection_ofUnitSection AlgebraicGeometry.Scheme.Modules.pullbackSection_def AlgebraicGeometry.Scheme.Modules.ofUnitSection_toUnitSection SheafOfModules.tensorUnit_eq AlgebraicGeometry.Scheme.Modules.tensorUnit_eq PresheafOfModules.InternalHom.presheaf_map_apply PresheafOfModules.InternalHom.curryFamily_app PresheafOfModules.InternalHom.add_app PresheafOfModules.InternalHom.smul_app PresheafOfModules.InternalHom.zero_app PresheafOfModules.ihomObj_map_val PresheafOfModules.ihomFunctor_map PresheafOfModules.InternalHom.restrict_app PresheafOfModules.InternalHom.postcomp_app PresheafOfModules.InternalHom.neg_app PresheafOfModules.curry'_app_val PresheafOfModules.InternalHom.presheaf_obj PresheafOfModules.ihomFunctor_obj PresheafOfModules.ihomObj_obj PresheafOfModules.InternalHom.sub_app PresheafOfModules.ihomMap_app_val AlgebraicGeometry.RelEffCartierDiv.toRelEffDivisor_ofRelEffDivisor AlgebraicGeometry.RelEffCartierDiv.toRelEffDivisor_I AlgebraicGeometry.mapOnProdOver_fst_assoc AlgebraicGeometry.RelEffCartierDiv.mk.sizeOf_spec AlgebraicGeometry.RelEffCartierDiv.mk.injEq AlgebraicGeometry.mapOnProdOver_snd AlgebraicGeometry.mapOnProdOver_fst AlgebraicGeometry.mapOnProdOver_snd_assoc AlgebraicGeometry.mapOnProdOver_id AlgebraicCurve.RelEffDivisor.mk.sizeOf_spec AlgebraicCurve.mapOnProd_fst AlgebraicCurve.mapOnProd_fst_assoc AlgebraicCurve.mapOnProd_snd AlgebraicCurve.UnivDivisorPack.mk.injEq AlgebraicCurve.RelEffDivisor.mk.injEq AlgebraicCurve.UnivDivisorPack.mk.sizeOf_spec AlgebraicCurve.mapOnProd_snd_assoc AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_neg AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_zero
attribute [-simp] AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_sub AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_add

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open scoped TensorProduct

universe u

theorem solution
    {S : Type u} [CommRing S] {k : ℕ} (r : Fin k → S) (hr : Ideal.span (Set.range r) = ⊤)
    (B : Fin k → Type u) [∀ i, CommRing (B i)] [∀ i, Algebra S (B i)] [∀ i, IsLocalization.Away (r i) (B i)]
    {Y : Scheme.{u}} (f : Y ⟶ Spec (CommRingCat.of S))
    {A' : Fin k → Scheme.{u}} (f' : ∀ i, A' i ⟶ Spec (CommRingCat.of (B i))) (ι : ∀ i, A' i ⟶ Y)
    [∀ i, IsOpenImmersion (ι i)]
    (hsq : ∀ i, CategoryTheory.IsPullback (ι i) (f' i) f (Spec.map (CommRingCat.ofHom (algebraMap S (B i)))))
    (hsurj : ∀ y : ↥Y, ∃ (i : Fin k) (x : ↥(A' i)), (ι i).base x = y)
    (hΓ : ∀ i, Function.Surjective ((f' i).appTop).hom ∧
      ∀ r : B i, Function.Surjective
        ((pullback.snd (f' i) (Spec.map (CommRingCat.ofHom (algebraMap (B i) (Localization.Away r))))).appTop).hom)
    (e : ∀ i, Spec (CommRingCat.of (B i)) ⟶ A' i) (he : ∀ i, e i ≫ f' i = 𝟙 _)
    (heagree : ∀ (i j : Fin k) (C : Type u) [CommRing C] [Algebra S C] [IsLocalization.Away (r i * r j) C]
        (ρ₁ : B i →ₐ[S] C) (ρ₂ : B j →ₐ[S] C),
        Spec.map (CommRingCat.ofHom ρ₁.toRingHom) ≫ e i ≫ ι i = Spec.map (CommRingCat.ofHom ρ₂.toRingHom) ≫ e j ≫ ι j)
    (M : ∀ i, (A' i).Modules) (hM : ∀ i, Scheme.Modules.IsInvertible (M i))
    (hrig : ∀ i, Nonempty ((Scheme.Modules.pullback (e i)).obj (M i) ≅ SheafOfModules.unit (Spec (CommRingCat.of (B i))).ringCatSheaf))
    (hloc : ∀ (i j : Fin k) (q : ↥(Limits.pullback (ι i) (ι j))), ∃ U : (Spec (CommRingCat.of S)).Opens,
        (pullback.fst (ι i) (ι j) ≫ ι i ≫ f).base q ∈ U ∧
        Nonempty
          ((Scheme.Modules.pullback ((pullback.fst (ι i) (ι j) ≫ ι i ≫ f) ⁻¹ᵁ U).ι).obj
              ((Scheme.Modules.pullback (pullback.fst (ι i) (ι j))).obj (M i)) ≅
            (Scheme.Modules.pullback ((pullback.fst (ι i) (ι j) ≫ ι i ≫ f) ⁻¹ᵁ U).ι).obj
              ((Scheme.Modules.pullback (pullback.snd (ι i) (ι j))).obj (M j)))) :
    ∃ Mg : Y.Modules, Scheme.Modules.IsInvertible Mg ∧ ∀ i, Nonempty ((Scheme.Modules.pullback (ι i)).obj Mg ≅ M i) := by
  obtain ⟨φ, hφ⟩ := AlgebraicGeometry.Scheme.Modules.IsInvertible.exists_pullback_iso_cocycle_of_charts_of_rigidified_of_surjective_appTop r hr B f f' ι hsq hsurj hΓ e he heagree M hM hrig hloc
  have hι' : ∀ y : ↥Y, ∃ (i : ULift.{u, 0} (Fin k)) (x : ↥(A' i.down)), (ι i.down).base x = y := by
    intro y
    obtain ⟨i, x, hx⟩ := hsurj y
    exact ⟨⟨i⟩, x, hx⟩
  obtain ⟨Mg, ψ, -⟩ :=
    AlgebraicGeometry.Scheme.Modules.exists_forall_pullback_iso_of_cocycle (I := ULift.{u, 0} (Fin k)) (X := fun i => A' i.down)
      (fun i => ι i.down) hι' (fun i => M i.down) (fun i j => φ i.down j.down)
      (fun i j l T π₁₂ π₂₃ π₁₃ h₂ h₁ h₃ => hφ i.down j.down l.down T π₁₂ π₂₃ π₁₃ h₂ h₁ h₃)
  refine ⟨Mg, ?_, fun i => ⟨ψ ⟨i⟩⟩⟩
  exact AlgebraicGeometry.Scheme.Modules.IsInvertible.of_forall_pullback_iso_of_isOpenImmersion (fun i : ULift.{u, 0} (Fin k) => ι i.down) hι'
    (fun i => M i.down) (fun i => hM i.down) Mg ψ
end S_AlgebraicGeometry_Scheme_Modules_IsInvertible_exists_forall_pullback_iso_of_charts_of_rigidified_of_surjective_appTop
end FermatProofs
end
section
attribute [-instance] AlgebraicGeometry.Scheme.PresheafOfModules.symmetricCategory SheafOfModules.instFaithfulRingSheafPModToPMod SheafOfModules.symmetricCategory AlgebraicGeometry.Scheme.PresheafOfModules.monoidalCategory AlgebraicGeometry.Scheme.PresheafOfModules.monoidalClosed SheafOfModules.instFullRingSheafPModToPMod SheafOfModules.monoidalCategory AlgebraicGeometry.Scheme.Modules.symmetricCategory SheafOfModules.monoidalClosed SheafOfModules.instIsLocalizationPModRingSheafSheafifyFunctorPresheafW SheafOfModules.sheafifyFunctor_monoidal AlgebraicGeometry.Scheme.Modules.monoidalClosed AlgebraicGeometry.instMonoidalPresheafOfModulesModulesSheafify AlgebraicGeometry.Scheme.Modules.monoidalCategory PresheafOfModules.instMonoidalClosed PresheafOfModules.InternalHom.instModuleCarrierObjOppositeCommRingCatSubtypePiFamilyMemAddSubgroupNaturalFamilies PresheafOfModules.InternalHom.instModuleCarrierObjOppositeRingCatCompCommRingCatForget₂RingHomCarrierCarrierAbPresheaf PresheafOfModules.InternalHom.instSMulCarrierObjOppositeCommRingCatSubtypePiFamilyMemAddSubgroupNaturalFamilies
attribute [-simp] AlgebraicGeometry.Scheme.Modules.toUnitSection_ofUnitSection AlgebraicGeometry.Scheme.Modules.pullbackSection_def AlgebraicGeometry.Scheme.Modules.ofUnitSection_toUnitSection SheafOfModules.tensorUnit_eq AlgebraicGeometry.Scheme.Modules.tensorUnit_eq PresheafOfModules.InternalHom.presheaf_map_apply PresheafOfModules.InternalHom.curryFamily_app PresheafOfModules.InternalHom.add_app PresheafOfModules.InternalHom.smul_app PresheafOfModules.InternalHom.zero_app PresheafOfModules.ihomObj_map_val PresheafOfModules.ihomFunctor_map PresheafOfModules.InternalHom.restrict_app PresheafOfModules.InternalHom.postcomp_app PresheafOfModules.InternalHom.neg_app PresheafOfModules.curry'_app_val PresheafOfModules.InternalHom.presheaf_obj PresheafOfModules.ihomFunctor_obj PresheafOfModules.ihomObj_obj PresheafOfModules.InternalHom.sub_app PresheafOfModules.ihomMap_app_val AlgebraicGeometry.RelEffCartierDiv.toRelEffDivisor_ofRelEffDivisor AlgebraicGeometry.RelEffCartierDiv.toRelEffDivisor_I AlgebraicGeometry.mapOnProdOver_fst_assoc AlgebraicGeometry.RelEffCartierDiv.mk.sizeOf_spec AlgebraicGeometry.RelEffCartierDiv.mk.injEq AlgebraicGeometry.mapOnProdOver_snd AlgebraicGeometry.mapOnProdOver_fst AlgebraicGeometry.mapOnProdOver_snd_assoc AlgebraicGeometry.mapOnProdOver_id AlgebraicCurve.RelEffDivisor.mk.sizeOf_spec AlgebraicCurve.mapOnProd_fst AlgebraicCurve.mapOnProd_fst_assoc AlgebraicCurve.mapOnProd_snd AlgebraicCurve.UnivDivisorPack.mk.injEq AlgebraicCurve.RelEffDivisor.mk.injEq AlgebraicCurve.UnivDivisorPack.mk.sizeOf_spec AlgebraicCurve.mapOnProd_snd_assoc AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_neg AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_zero
attribute [-simp] AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_sub AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_add

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open scoped TensorProduct

universe u

theorem AlgebraicGeometry.Scheme.Modules.IsInvertible.exists_forall_pullback_iso_of_charts_of_rigidified_of_surjective_appTop
    {S : Type u} [CommRing S] {k : ℕ} (r : Fin k → S) (hr : Ideal.span (Set.range r) = ⊤)
    (B : Fin k → Type u) [∀ i, CommRing (B i)] [∀ i, Algebra S (B i)] [∀ i, IsLocalization.Away (r i) (B i)]
    {Y : Scheme.{u}} (f : Y ⟶ Spec (CommRingCat.of S))
    {A' : Fin k → Scheme.{u}} (f' : ∀ i, A' i ⟶ Spec (CommRingCat.of (B i))) (ι : ∀ i, A' i ⟶ Y)
    [∀ i, IsOpenImmersion (ι i)]
    (hsq : ∀ i, CategoryTheory.IsPullback (ι i) (f' i) f (Spec.map (CommRingCat.ofHom (algebraMap S (B i)))))
    (hsurj : ∀ y : ↥Y, ∃ (i : Fin k) (x : ↥(A' i)), (ι i).base x = y)
    (hΓ : ∀ i, Function.Surjective ((f' i).appTop).hom ∧
      ∀ r : B i, Function.Surjective
        ((pullback.snd (f' i) (Spec.map (CommRingCat.ofHom (algebraMap (B i) (Localization.Away r))))).appTop).hom)
    (e : ∀ i, Spec (CommRingCat.of (B i)) ⟶ A' i) (he : ∀ i, e i ≫ f' i = 𝟙 _)
    (heagree : ∀ (i j : Fin k) (C : Type u) [CommRing C] [Algebra S C] [IsLocalization.Away (r i * r j) C]
        (ρ₁ : B i →ₐ[S] C) (ρ₂ : B j →ₐ[S] C),
        Spec.map (CommRingCat.ofHom ρ₁.toRingHom) ≫ e i ≫ ι i = Spec.map (CommRingCat.ofHom ρ₂.toRingHom) ≫ e j ≫ ι j)
    (M : ∀ i, (A' i).Modules) (hM : ∀ i, Scheme.Modules.IsInvertible (M i))
    (hrig : ∀ i, Nonempty ((Scheme.Modules.pullback (e i)).obj (M i) ≅ SheafOfModules.unit (Spec (CommRingCat.of (B i))).ringCatSheaf))
    (hloc : ∀ (i j : Fin k) (q : ↥(Limits.pullback (ι i) (ι j))), ∃ U : (Spec (CommRingCat.of S)).Opens,
        (pullback.fst (ι i) (ι j) ≫ ι i ≫ f).base q ∈ U ∧
        Nonempty
          ((Scheme.Modules.pullback ((pullback.fst (ι i) (ι j) ≫ ι i ≫ f) ⁻¹ᵁ U).ι).obj
              ((Scheme.Modules.pullback (pullback.fst (ι i) (ι j))).obj (M i)) ≅
            (Scheme.Modules.pullback ((pullback.fst (ι i) (ι j) ≫ ι i ≫ f) ⁻¹ᵁ U).ι).obj
              ((Scheme.Modules.pullback (pullback.snd (ι i) (ι j))).obj (M j)))) :
    ∃ Mg : Y.Modules, Scheme.Modules.IsInvertible Mg ∧ ∀ i, Nonempty ((Scheme.Modules.pullback (ι i)).obj Mg ≅ M i) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_exists_forall_pullback_iso_of_charts_of_rigidified_of_surjective_appTop.solution
end
