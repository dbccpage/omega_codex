import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.ReciprocityPrimePower.GeometricConjugacy

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

open HE

variable {K : Type} [Field K] {l : ℕ} [Fact l.Prime]

theorem valuationSubring_act_top (g : GK K) : act g (⊤ : ValuationSubring (Cl K)) = ⊤ := by
  ext a; exact ⟨fun _ => trivial, fun _ => trivial⟩

theorem act_valuationSubring_ne_top (g : GK K) {w : ValuationSubring (Cl K)} (hw : w ≠ ⊤) : act g w ≠ ⊤ := by
  intro h; apply hw
  rw [← act_inv_act_valuationSubring₂ g w, h, valuationSubring_act_top]

theorem comap_chosenClosureValuationOver (p : ℕ) (V : ValuationSubring (constantExtensionSubfield p K)) :
    (chosenClosureValuationOver p V).comap (algebraMap (constantExtensionSubfield p K) (Cl K)) = V := by
  obtain ⟨W, hW⟩ := ptAvgVal_ext (F := constantExtensionSubfield p K) (E := Cl K) V
  exact Classical.epsilon_spec (p := fun w : ValuationSubring (Cl K) =>
    w.comap (algebraMap (constantExtensionSubfield p K) (Cl K)) = V) ⟨W, hW⟩

theorem chosenClosureValuationOver_ne_top (p : ℕ) {V : ValuationSubring (constantExtensionSubfield p K)} (hV : V ≠ ⊤) :
    chosenClosureValuationOver p V ≠ ⊤ := by
  intro h; apply hV
  rw [← comap_chosenClosureValuationOver p V, h]
  ext z; exact ⟨fun _ => trivial, fun _ => trivial⟩

theorem conj_mem_geometric {p : ℕ} (ph t : GK K) (ht : t ∈ GeometricGroupOfSubfield (constantExtensionSubfield p K)) :
    ph * t * ph⁻¹ ∈ GeometricGroupOfSubfield (constantExtensionSubfield p K) := by
  intro z hz
  have h1 := ht (ph⁻¹ z) (frobeniusQuotientMemConstantExt_stable ph⁻¹ z hz)
  rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, h1, ← AlgEquiv.mul_apply, mul_inv_cancel]; rfl

section
variable {p : ℕ} (et : GK K →* (PadicAlgCl l)ˣ)
  (hst : ∀ w : ValuationSubring (Cl K), w ≠ ⊤ → ∀ s ∈ GeometricGroupOfSubfield (constantExtensionSubfield p K), act s w = w → et s = 1)
include hst

theorem placeIndex_eq_of_act_base (w : ValuationSubring (Cl K)) (hw : w ≠ ⊤) (s : GK K)
    (hs : s ∈ GeometricGroupOfSubfield (constantExtensionSubfield p K))
    (h : act s (chosenClosureValuationOver p (w.comap (algebraMap (constantExtensionSubfield p K) (Cl K)))) = w) :
    valuationCharacterIndex p et w = et s := by
  have hex : ∃ s : GK K, s ∈ GeometricGroupOfSubfield (constantExtensionSubfield p K) ∧
      act s (chosenClosureValuationOver p (w.comap (algebraMap (constantExtensionSubfield p K) (Cl K)))) = w := ⟨s, hs, h⟩
  unfold valuationCharacterIndex
  rw [dif_pos hex]
  obtain ⟨hs0, h0⟩ := Classical.choose_spec hex
  set s0 := Classical.choose hex
  set β := chosenClosureValuationOver p (w.comap (algebraMap (constantExtensionSubfield p K) (Cl K)))
  have hβ : β ≠ ⊤ := chosenClosureValuationOver_ne_top p (comap_constantExtension_ne_top w hw)
  have hfix : act (s⁻¹ * s0) β = β := by
    rw [act_valuationSubring_mul, h0, ← h, act_inv_act_valuationSubring₂]
  have := hst β hβ (s⁻¹ * s0) (mul_mem_geometricGroupOfSubfield (inv_mem_geometricGroupOfSubfield hs) hs0) hfix
  rw [map_mul, map_inv, inv_mul_eq_one] at this
  exact this.symm

theorem valuationCharacterIndex_act (hp : p.Prime) {ka : Type} [Field ka] [Finite ka] [CharP ka p]
    [Algebra ka K] (t : GK K) (ht : t ∈ GeometricGroupOfSubfield (constantExtensionSubfield p K)) (w : ValuationSubring (Cl K))
    (hw : w ≠ ⊤) : valuationCharacterIndex p et (act t w) = et t * valuationCharacterIndex p et w := by
  set V := w.comap (algebraMap (constantExtensionSubfield p K) (Cl K))
  obtain ⟨s, hs, hsw⟩ := exists_geometric_act_eq_of_comap_eq (ka := ka) hp (chosenClosureValuationOver p V) w (comap_chosenClosureValuationOver p V)
  have h1 := placeIndex_eq_of_act_base et hst w hw s hs hsw
  have hres := comap_act_constantExtension_of_geometric ht w
  have h2 : act (t * s) (chosenClosureValuationOver p ((act t w).comap (algebraMap (constantExtensionSubfield p K) (Cl K)))) = act t w := by
    rw [hres, act_valuationSubring_mul, hsw]
  rw [placeIndex_eq_of_act_base et hst (act t w) (act_valuationSubring_ne_top t hw) (t * s) (mul_mem_geometricGroupOfSubfield ht hs) h2,
    map_mul, h1]

theorem frobeniusIndexRatio_eq_index_act_mul_inv (hp : p.Prime) {ka : Type} [Field ka] [Finite ka] [CharP ka p]
    [Algebra ka K] (ph : GK K) (w : ValuationSubring (Cl K)) (hw : w ≠ ⊤) :
    frobeniusIndexRatio p et ph (w.comap (algebraMap (constantExtensionSubfield p K) (Cl K))) =
      valuationCharacterIndex p et (act ph w) * (valuationCharacterIndex p et w)⁻¹ := by
  set V := w.comap (algebraMap (constantExtensionSubfield p K) (Cl K))
  have hβ : chosenClosureValuationOver p V ≠ ⊤ := chosenClosureValuationOver_ne_top p (comap_constantExtension_ne_top w hw)
  obtain ⟨t, ht, htw⟩ := exists_geometric_act_eq_of_comap_eq (ka := ka) hp (chosenClosureValuationOver p V) w (comap_chosenClosureValuationOver p V)
  have h1 := valuationCharacterIndex_act et hst hp (ka := ka) t ht _ hβ
  rw [htw] at h1
  have hph : act ph w = act (ph * t * ph⁻¹) (act ph (chosenClosureValuationOver p V)) := by
    rw [← htw, ← act_valuationSubring_mul, ← act_valuationSubring_mul]; congr 1; group
  have h2 := valuationCharacterIndex_act et hst hp (ka := ka) (ph * t * ph⁻¹) (conj_mem_geometric ph t ht)
    _ (act_valuationSubring_ne_top ph hβ)
  rw [← hph] at h2
  have he : et (ph * t * ph⁻¹) = et t := by
    rw [map_mul, map_mul, mul_comm (et ph), mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]
  unfold frobeniusIndexRatio
  rw [h2, h1, he, mul_inv_rev]
  rw [mul_comm (valuationCharacterIndex p et (chosenClosureValuationOver p V))⁻¹, ← mul_assoc, mul_comm (et t * _), ← mul_assoc,
    inv_mul_cancel, one_mul]

end

end FunctionFieldLFunctionRoots
end G
end PadicSections
