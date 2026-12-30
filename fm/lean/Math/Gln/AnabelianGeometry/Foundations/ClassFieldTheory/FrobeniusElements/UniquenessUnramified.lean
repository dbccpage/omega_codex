import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.FrobeniusElements.ValuationRingLemmas
import Gln.AnabelianGeometry.Foundations.Valuations.InertiaCriterion.NonInertialElement

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

open Polynomial

theorem frobenius_element_unique_of_unramified {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]
    (L : IntermediateField K (HE.Cl K)) [FiniteDimensional K L]
    (x : (L ≃ₐ[K] L) → L) (hx : ∀ τ : L ≃ₐ[K] L, τ ≠ 1 → τ (x τ) ≠ x τ)
    (w : ValuationSubring L)
    (h1 : ∀ τ : L ≃ₐ[K] L, ∀ m, (minpoly K (x τ)).coeff m ∈ w.comap (algebraMap K L))
    (h2 : ∀ τ : L ≃ₐ[K] L, ∀ m,
      (minpoly K (τ (x τ) - x τ)⁻¹).coeff m ∈ w.comap (algebraMap K L))
    (σ F : L ≃ₐ[K] L) (q n : ℕ) (hq : q = p ^ n)
    (hk : ∀ a, σ a ∈ w ↔ a ∈ w) (hf : ∀ a ∈ w, w.valuation (σ a - a ^ q) < 1)
    (hFw : ∀ a, F a ∈ w ↔ a ∈ w) (hFv : ∀ a ∈ w, w.valuation (F a - a ^ q) < 1) : F = σ := by
  have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  have hτ : σ⁻¹ * F = 1 := by
    by_contra hne
    set τ := σ⁻¹ * F with hτdef
    refine NonInertialElement.not_inert w τ (x τ) (hx τ hne) (h1 τ) (h2 τ) ?_
    intro a ha
    have hσb : σ (τ a) = F a := by
      rw [hτdef, AlgEquiv.mul_apply]
      exact σ.apply_symm_apply _
    have hb : τ a ∈ w := (hk (τ a)).mp (hσb ▸ (hFw a).mpr ha)
    have e1 := hf (τ a) hb
    have e2 := hFv a ha
    rw [hσb] at e1
    have h3 : w.valuation ((τ a - a) ^ q) < 1 := by
      have : (τ a - a) ^ q = (F a - a ^ q) - (F a - (τ a) ^ q) := by
        rw [hq, sub_pow_char_pow]; ring
      rw [this]
      exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt e2 e1)
    rw [map_pow] at h3
    by_contra hc
    push Not at hc
    exact absurd h3 (not_lt.mpr (one_le_pow₀ hc))
  exact (inv_mul_eq_one.mp hτ).symm

end FunctionFieldLFunctionRoots
end G
end PadicSections
