import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FixedPlaceCount.RestrictedAutomorphism

noncomputable section

namespace PadicSections
namespace G
namespace PlaceRestrictionFrobenius

open B GeometricTowerFields GeometricPlaceAction

set_option linter.unusedSectionVars false

variable {p : ℕ} {K : Type} [Field K] (L' : IntermediateField K (HE.Cl K)) [Algebra (kk p K) L']

def Phi (φ : HE.GK K) (hφk : ∀ a ∈ L', φ a ∈ L') (hφs : ∀ a ∈ L', ∃ b ∈ L', φ b = a)
    (hφc : ∀ c : kk p K, ∃ c2 : kk p K, φ (c : HE.Cl K) = c2)
    (h : ∀ c : kk p K, ((algebraMap (kk p K) L' c : L') : HE.Cl K) = c)
    (x : HPlace (kk p K) L') : HPlace (kk p K) L' :=
  ⟨x.1.comap (restrictAutToStableSubfield L' φ hφk), fun c => by
    obtain ⟨c2, hc2⟩ := hφc c
    have : restrictAutToStableSubfield L' φ hφk (algebraMap (kk p K) L' c) = algebraMap (kk p K) L' c2 := by
      apply Subtype.ext; rw [coe_restrictAut_apply, h, h, hc2]
    show restrictAutToStableSubfield L' φ hφk (algebraMap (kk p K) L' c) ∈ x.1
    rw [this]; exact x.2.1 c2, fun ht => x.2.2 (by
    ext a
    refine ⟨fun _ => ValuationSubring.mem_top _, fun _ => ?_⟩
    obtain ⟨b, hb, hba⟩ := hφs a a.2
    have : (⟨b, hb⟩ : L') ∈ x.1.comap (restrictAutToStableSubfield L' φ hφk) := by rw [ht]; exact ValuationSubring.mem_top _
    rw [ValuationSubring.mem_comap] at this
    have e : restrictAutToStableSubfield L' φ hφk ⟨b, hb⟩ = a := Subtype.ext (by rw [coe_restrictAut_apply]; exact hba)
    rwa [e] at this)⟩

theorem Phi_inj (φ : HE.GK K) (hφk : ∀ a ∈ L', φ a ∈ L') (hφs : ∀ a ∈ L', ∃ b ∈ L', φ b = a)
    (hφc : ∀ c : kk p K, ∃ c2 : kk p K, φ (c : HE.Cl K) = c2)
    (h : ∀ c : kk p K, ((algebraMap (kk p K) L' c : L') : HE.Cl K) = c) :
    Function.Injective (Phi L' φ hφk hφs hφc h) := by
  intro x x' e
  apply Subtype.ext; ext a
  obtain ⟨b, hb, hba⟩ := hφs a a.2
  have ea : restrictAutToStableSubfield L' φ hφk ⟨b, hb⟩ = a := Subtype.ext (by rw [coe_restrictAut_apply]; exact hba)
  have := congrArg (fun y : HPlace (kk p K) L' => (⟨b, hb⟩ : L') ∈ y.1) e
  simp only [Phi, ValuationSubring.mem_comap, ea] at this
  exact Iff.of_eq this

theorem phFix_iff (σ : HE.GK K) (hσ : ∀ a ∈ L', σ a ∈ L') (x : ValuationSubring L') :
    (∀ a b : L', σ (a : HE.Cl K) = b → (a ∈ x ↔ b ∈ x)) ↔ x.comap (restrictAutToStableSubfield L' σ hσ) = x := by
  constructor
  · intro hf; ext a
    rw [ValuationSubring.mem_comap]
    exact (hf a _ (coe_restrictAut_apply L' σ hσ a).symm).symm
  · intro he a b hab
    have : restrictAutToStableSubfield L' σ hσ a = b := Subtype.ext (by rw [coe_restrictAut_apply]; exact hab)
    rw [← this, ← ValuationSubring.mem_comap, he]

theorem fix_eq (h : ∀ c : kk p K, ((algebraMap (kk p K) L' c : L') : HE.Cl K) = c)
    {Γ : Type} [Group Γ] {lift : Γ → HE.GK K} (hD : Dat (p := p) L' Γ lift)
    (φ : HE.GK K) (hφk : ∀ a ∈ L', φ a ∈ L') (hφs : ∀ a ∈ L', ∃ b ∈ L', φ b = a)
    (hφc : ∀ c : kk p K, ∃ c2 : kk p K, φ (c : HE.Cl K) = c2) (γ : Γ)
    (hs : ∀ a ∈ L', (lift γ * φ) a ∈ L') (x : HPlace (kk p K) L') :
    x.1.comap (restrictAutToStableSubfield L' (lift γ * φ) hs) = (Phi L' φ hφk hφs hφc h (pl L' h hD γ⁻¹ x)).1 := by
  ext a
  show restrictAutToStableSubfield L' (lift γ * φ) hs a ∈ x.1 ↔ restrictAutToStableSubfield L' (lift γ⁻¹⁻¹) (hD.1 _) (restrictAutToStableSubfield L' φ hφk a) ∈ x.1
  have : restrictAutToStableSubfield L' (lift γ * φ) hs a = restrictAutToStableSubfield L' (lift γ⁻¹⁻¹) (hD.1 _) (restrictAutToStableSubfield L' φ hφk a) := by
    apply Subtype.ext; rw [coe_restrictAut_apply, coe_restrictAut_apply, coe_restrictAut_apply, inv_inv, AlgEquiv.mul_apply]
  rw [this]

def prj (hLL : LL p K ≤ L') (x : HPlace (kk p K) L') : ValuationSubring (LL p K) :=
  x.1.comap (IntermediateField.inclusion hLL).toRingHom

theorem proj_place_frobenius_aux (h : ∀ c : kk p K, ((algebraMap (kk p K) L' c : L') : HE.Cl K) = c)
    {Γ : Type} [Group Γ] {lift : Γ → HE.GK K} (hD : Dat (p := p) L' Γ lift) (hLL : LL p K ≤ L')
    (γ : Γ) (x : HPlace (kk p K) L') : prj L' hLL (pl L' h hD γ x) = prj L' hLL x := by
  ext a
  show restrictAutToStableSubfield L' (lift γ⁻¹) (hD.1 _) (IntermediateField.inclusion hLL a) ∈ x.1 ↔
    IntermediateField.inclusion hLL a ∈ x.1
  have : restrictAutToStableSubfield L' (lift γ⁻¹) (hD.1 _) (IntermediateField.inclusion hLL a) =
      IntermediateField.inclusion hLL a := by
    apply Subtype.ext; rw [coe_restrictAut_apply]
    exact GeometricFixesConstants.geometric_apply_of_mem_constantExtension _ (hD.2.2.2 _) _ a.2
  rw [this]

theorem prj_Phi (φ : HE.GK K) (hφk : ∀ a ∈ L', φ a ∈ L') (hφs : ∀ a ∈ L', ∃ b ∈ L', φ b = a)
    (hφc : ∀ c : kk p K, ∃ c2 : kk p K, φ (c : HE.Cl K) = c2)
    (h : ∀ c : kk p K, ((algebraMap (kk p K) L' c : L') : HE.Cl K) = c) (hLL : LL p K ≤ L')
    (hφL : ∀ a : LL p K, φ (a : HE.Cl K) ∈ LL p K) (x : HPlace (kk p K) L')
    (hfx : ∀ a b : LL p K, φ (a : HE.Cl K) = b → (a ∈ prj L' hLL x ↔ b ∈ prj L' hLL x)) :
    prj L' hLL (Phi L' φ hφk hφs hφc h x) = prj L' hLL x := by
  ext a
  show restrictAutToStableSubfield L' φ hφk (IntermediateField.inclusion hLL a) ∈ x.1 ↔ a ∈ prj L' hLL x
  have : restrictAutToStableSubfield L' φ hφk (IntermediateField.inclusion hLL a) =
      IntermediateField.inclusion hLL ⟨φ a, hφL a⟩ := by
    apply Subtype.ext; rw [coe_restrictAut_apply]; rfl
  rw [this, hfx a ⟨φ a, hφL a⟩ rfl]
  rfl

end PlaceRestrictionFrobenius
end G
end PadicSections
