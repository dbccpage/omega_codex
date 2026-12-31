import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.RestrictionToInertia.FrobeniusPowers
import Gln.AnabelianGeometry.Foundations.LFunctions.LPolynomialDegree.NormFixedByFrobenius

noncomputable section

namespace PadicSections
namespace G
namespace LFunctionModPrime

open Polynomial

section Bas4

variable {K Om : Type} [Field K] [Field Om] [Algebra K Om]

def resBas4_push (t : Om ≃ₐ[K] Om) (w : ValuationSubring Om) : ValuationSubring Om :=
  w.comap (t⁻¹ : Om ≃ₐ[K] Om).toRingEquiv.toRingHom

theorem resBas4_mem (t : Om ≃ₐ[K] Om) (w : ValuationSubring Om) (x : Om) :
    x ∈ resBas4_push t w ↔ t⁻¹ x ∈ w := Iff.rfl

theorem resBas4_lt (t : Om ≃ₐ[K] Om) (w : ValuationSubring Om) (x : Om) :
    (resBas4_push t w).valuation x < 1 ↔ w.valuation (t⁻¹ x) < 1 := by
  rw [ResidueValueFrobenius.valuation_lt_one_iff_eq_zero_or_inv_notMem₂₆, ResidueValueFrobenius.valuation_lt_one_iff_eq_zero_or_inv_notMem₂₆, resBas4_mem, ← map_inv₀, map_eq_zero]

theorem resBas4_ne_top (t : Om ≃ₐ[K] Om) {w : ValuationSubring Om} (hw : w ≠ ⊤) :
    resBas4_push t w ≠ ⊤ := by
  intro h
  apply hw
  rw [eq_top_iff]
  intro x _
  have : t x ∈ resBas4_push t w := by rw [h]; exact ValuationSubring.mem_top _
  rw [resBas4_mem, resBas_inv_mul] at this
  exact this

theorem resBas4_comap (t : Om ≃ₐ[K] Om) (w : ValuationSubring Om) :
    (resBas4_push t w).comap (algebraMap K Om) = w.comap (algebraMap K Om) := by
  ext a
  rw [ValuationSubring.mem_comap, ValuationSubring.mem_comap, resBas4_mem, AlgEquiv.commutes]

theorem inO_conj_push (t h : Om ≃ₐ[K] Om) {w : ValuationSubring Om} (hh : InO h w) :
    InO (t * h * t⁻¹) (resBas4_push t w) := by
  refine ⟨fun a => ?_, fun a ha => ?_⟩
  · rw [resBas4_mem, resBas4_mem]
    simp only [AlgEquiv.mul_apply]
    rw [resBas_inv_mul]
    exact hh.1 _
  · rw [resBas4_lt]
    rw [resBas4_mem] at ha
    simp only [AlgEquiv.mul_apply]
    rw [map_sub, resBas_inv_mul]
    exact hh.2 _ ha

theorem resBas4_level (g : Om ≃ₐ[K] Om) (E : IntermediateField K Om) [FiniteDimensional K E] :
    ∃ E' : IntermediateField K Om, FiniteDimensional K E' ∧ E ≤ E' ∧
      ∀ h : Om ≃ₐ[K] Om, (∀ x ∈ E', h x = x) → ∀ x ∈ E, (g * h * g⁻¹) x = x := by
  refine ⟨E ⊔ E.map (g⁻¹ : Om ≃ₐ[K] Om).toAlgHom, inferInstance, le_sup_left, fun h hh x hx => ?_⟩
  have hm : g⁻¹ x ∈ E.map (g⁻¹ : Om ≃ₐ[K] Om).toAlgHom := ⟨x, hx, rfl⟩
  simp only [AlgEquiv.mul_apply]
  rw [hh _ (le_sup_right (a := E) hm), resBas_mul_inv]

end Bas4

end LFunctionModPrime
end G
end PadicSections
