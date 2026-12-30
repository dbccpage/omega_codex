import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FixedPlaceCount.ConstantExtension

noncomputable section

namespace PadicSections
namespace G
namespace GeometricPlaceAction

set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false

open B GeometricTowerFields

variable {p : ℕ} {K : Type} [Field K] (L' : IntermediateField K (HE.Cl K))

def restrictAutToStableSubfield (σ : HE.GK K) (h : ∀ a ∈ L', σ a ∈ L') : L' →+* L' where
  toFun a := ⟨σ a, h a a.2⟩
  map_one' := by apply Subtype.ext; simp
  map_mul' a b := by apply Subtype.ext; simp
  map_zero' := by apply Subtype.ext; simp
  map_add' a b := by apply Subtype.ext; simp

theorem coe_restrictAut_apply (σ : HE.GK K) (h : ∀ a ∈ L', σ a ∈ L') (a : L') :
    ((restrictAutToStableSubfield L' σ h a : L') : HE.Cl K) = σ a := rfl

def Dat (Γ : Type) [Group Γ] (lift : Γ → HE.GK K) : Prop :=
  (∀ γ, ∀ a ∈ L', lift γ a ∈ L') ∧ (∀ γ δ, ∀ a ∈ L', lift (γ * δ) a = lift γ (lift δ a)) ∧
    (∀ a ∈ L', lift 1 a = a) ∧ (∀ γ, lift γ ∈ HE.barPart p ⊤)

variable [Algebra (kk p K) L'] {Γ : Type} [Group Γ] {lift : Γ → HE.GK K}

theorem restrictAut_inv₂ (hD : Dat (p := p) L' Γ lift) (γ : Γ) (a : L') :
    restrictAutToStableSubfield L' (lift γ⁻¹) (hD.1 _) (restrictAutToStableSubfield L' (lift γ) (hD.1 _) a) = a := by
  apply Subtype.ext
  rw [coe_restrictAut_apply, coe_restrictAut_apply, ← hD.2.1 _ _ _ a.2, inv_mul_cancel, hD.2.2.1 _ a.2]

theorem restrictedAutomorphism_on_constants (h : ∀ c : kk p K, ((algebraMap (kk p K) L' c : L') : HE.Cl K) = c)
    (hD : Dat (p := p) L' Γ lift) (γ : Γ) (c : kk p K) :
    restrictAutToStableSubfield L' (lift γ) (hD.1 _) (algebraMap (kk p K) L' c) = algebraMap (kk p K) L' c := by
  apply Subtype.ext
  rw [coe_restrictAut_apply, h]
  exact GeometricFixesConstants.geometric_apply_constant _ (hD.2.2.2 γ) c

def pl (h : ∀ c : kk p K, ((algebraMap (kk p K) L' c : L') : HE.Cl K) = c)
    (hD : Dat (p := p) L' Γ lift) (γ : Γ) (x : HPlace (kk p K) L') : HPlace (kk p K) L' :=
  ⟨x.1.comap (restrictAutToStableSubfield L' (lift γ⁻¹) (hD.1 _)), fun c => by
    show restrictAutToStableSubfield L' (lift γ⁻¹) (hD.1 _) (algebraMap (kk p K) L' c) ∈ x.1
    rw [restrictedAutomorphism_on_constants L' h hD]; exact x.2.1 c, fun ht => x.2.2 (by
    ext a
    refine ⟨fun _ => ValuationSubring.mem_top _, fun _ => ?_⟩
    have : restrictAutToStableSubfield L' (lift γ) (hD.1 _) a ∈ x.1.comap (restrictAutToStableSubfield L' (lift γ⁻¹) (hD.1 _)) := by
      rw [ht]; exact ValuationSubring.mem_top _
    rw [ValuationSubring.mem_comap, restrictAut_inv₂ L' hD γ a] at this
    exact this)⟩

theorem mem_place_restrictedAut_aux (h : ∀ c : kk p K, ((algebraMap (kk p K) L' c : L') : HE.Cl K) = c)
    (hD : Dat (p := p) L' Γ lift) (γ : Γ) (x : HPlace (kk p K) L') (a : L') :
    a ∈ (pl L' h hD γ x).1 ↔ restrictAutToStableSubfield L' (lift γ⁻¹) (hD.1 _) a ∈ x.1 := Iff.rfl

def geometricPlaceAction₂ (h : ∀ c : kk p K, ((algebraMap (kk p K) L' c : L') : HE.Cl K) = c)
    (hD : Dat (p := p) L' Γ lift) : MulAction Γ (HPlace (kk p K) L') where
  smul := pl L' h hD
  one_smul x := by
    apply Subtype.ext; ext a
    show a ∈ (pl L' h hD 1 x).1 ↔ _
    rw [mem_place_restrictedAut_aux]
    have : restrictAutToStableSubfield L' (lift 1⁻¹) (hD.1 _) a = a := by
      apply Subtype.ext; rw [coe_restrictAut_apply, inv_one, hD.2.2.1 _ a.2]
    rw [this]
  mul_smul γ δ x := by
    apply Subtype.ext; ext a
    show a ∈ (pl L' h hD (γ * δ) x).1 ↔ a ∈ (pl L' h hD γ (pl L' h hD δ x)).1
    rw [mem_place_restrictedAut_aux, mem_place_restrictedAut_aux, mem_place_restrictedAut_aux]
    have : restrictAutToStableSubfield L' (lift (γ * δ)⁻¹) (hD.1 _) a =
        restrictAutToStableSubfield L' (lift δ⁻¹) (hD.1 _) (restrictAutToStableSubfield L' (lift γ⁻¹) (hD.1 _) a) := by
      apply Subtype.ext; rw [coe_restrictAut_apply, coe_restrictAut_apply, coe_restrictAut_apply, mul_inv_rev, hD.2.1 _ _ _ a.2]
    rw [this]

end GeometricPlaceAction
end G
end PadicSections
