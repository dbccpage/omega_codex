import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.ReciprocityPrimePower.Defs
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.ReciprocityPrimePower.FrobeniusProduct
import Gln.AnabelianGeometry.Foundations.Valuations.PlacesAboveCount.Conjugacy
import Gln.AnabelianGeometry.Foundations.LFunctions.GeometricTower.PlaceDegree

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

open HE

variable {K : Type} [Field K]

theorem mem_act_valuationSubring_iff (g : GK K) (u : ValuationSubring (Cl K)) (a : Cl K) :
    a ∈ act g u ↔ g.symm a ∈ u := Iff.rfl

theorem act_valuationSubring_mul (g h : GK K) (u : ValuationSubring (Cl K)) :
    act (g * h) u = act g (act h u) := by
  ext a; rw [mem_act_valuationSubring_iff, mem_act_valuationSubring_iff, mem_act_valuationSubring_iff]; rfl

theorem valuationSubring_act_one (u : ValuationSubring (Cl K)) : act (1 : GK K) u = u := by
  ext a; rw [mem_act_valuationSubring_iff]; rfl

theorem act_inv_act_valuationSubring₂ (g : GK K) (u : ValuationSubring (Cl K)) : act g⁻¹ (act g u) = u := by
  rw [← act_valuationSubring_mul, inv_mul_cancel, valuationSubring_act_one]

theorem comap_galois_eq_act_inv (s : GK K) (u : ValuationSubring (Cl K)) :
    u.comap ((s : Cl K →+* Cl K)) = act s⁻¹ u := by
  ext a; rw [mem_act_valuationSubring_iff]; rfl

theorem act_eq_self_of_frobAt (F : GK K) (w : ValuationSubring (Cl K)) (h : FrobAt F w) : act F w = w := by
  ext a
  rw [mem_act_valuationSubring_iff, ← h.1 (F.symm a), AlgEquiv.apply_symm_apply]

theorem inv_mem_geometricGroupOfSubfield {p : ℕ} {t : GK K} (ht : t ∈ GeometricGroupOfSubfield (constantExtensionSubfield p K)) :
    t⁻¹ ∈ GeometricGroupOfSubfield (constantExtensionSubfield p K) := by
  intro z hz
  have := ht z hz
  calc t⁻¹ z = t⁻¹ (t z) := by rw [this]
    _ = z := by rw [← AlgEquiv.mul_apply, inv_mul_cancel]; rfl

theorem mul_mem_geometricGroupOfSubfield {p : ℕ} {s t : GK K} (hs : s ∈ GeometricGroupOfSubfield (constantExtensionSubfield p K))
    (ht : t ∈ GeometricGroupOfSubfield (constantExtensionSubfield p K)) : s * t ∈ GeometricGroupOfSubfield (constantExtensionSubfield p K) := by
  intro z hz; rw [AlgEquiv.mul_apply, ht z hz, hs z hz]

theorem comap_act_constantExtension_of_geometric {p : ℕ} {t : GK K} (ht : t ∈ GeometricGroupOfSubfield (constantExtensionSubfield p K)) (w : ValuationSubring (Cl K)) :
    (act t w).comap (algebraMap (constantExtensionSubfield p K) (Cl K)) = w.comap (algebraMap (constantExtensionSubfield p K) (Cl K)) := by
  ext z
  rw [ValuationSubring.mem_comap, ValuationSubring.mem_comap, mem_act_valuationSubring_iff, algebraMap_constantExtensionSubfield_apply]
  have h1 := inv_mem_geometricGroupOfSubfield ht (z : Cl K) z.2
  have h2 : t.symm (z : Cl K) = t⁻¹ (z : Cl K) := rfl
  rw [h2, h1]

theorem comap_constantExtension_ne_top {p : ℕ} (w : ValuationSubring (Cl K)) (hw : w ≠ ⊤) :
    w.comap (algebraMap (constantExtensionSubfield p K) (Cl K)) ≠ ⊤ := by
  intro h
  apply PlaceBelowFiniteField.below_ne_top w hw
  ext a
  refine ⟨fun _ => trivial, fun _ => ?_⟩
  have : (⟨algebraMap K (Cl K) a, constantExtensionSubfield_K a⟩ : constantExtensionSubfield p K) ∈ w.comap (algebraMap (constantExtensionSubfield p K) (Cl K)) := by
    rw [h]; trivial
  exact this

theorem exists_geometric_act_eq_of_comap_eq {p : ℕ} (hp : p.Prime) {ka : Type} [Field ka] [Finite ka] [CharP ka p]
    [Algebra ka K] (w w' : ValuationSubring (Cl K))
    (h : w.comap (algebraMap (constantExtensionSubfield p K) (Cl K)) = w'.comap (algebraMap (constantExtensionSubfield p K) (Cl K))) :
    ∃ s : GK K, s ∈ GeometricGroupOfSubfield (constantExtensionSubfield p K) ∧ act s w = w' := by
  have hLe := constantExtensionPlacesOverFinite_L (ka := ka) (K := K) hp
  have hmem : ∀ z : Cl K, z ∈ ConstantFieldCompositum₃ ka K ↔ z ∈ constantExtensionSubfield p K := fun z => by
    rw [← hLe]; rfl
  have hc : w.comap (ConstantFieldCompositum₃ ka K).val.toRingHom = w'.comap (ConstantFieldCompositum₃ ka K).val.toRingHom := by
    ext z
    have := SetLike.ext_iff.1 h ⟨z, (hmem z).1 z.2⟩
    rw [ValuationSubring.mem_comap, ValuationSubring.mem_comap, algebraMap_constantExtensionSubfield_apply] at this
    exact this
  obtain ⟨g, hg, hgw⟩ := valuationSubringsConjugate_holds K (ConstantFieldCompositum₃ ka K) w w' hc
  exact ⟨g, fun z hz => hg z ((hmem z).2 hz), hgw⟩

end FunctionFieldLFunctionRoots
end G
end PadicSections
