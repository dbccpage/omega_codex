import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace NonInertialElement

open Polynomial

theorem mem_of_coeff {L : Type} [Field L] (w : ValuationSubring L) (P : L[X]) (hm : P.Monic)
    (hc : ∀ n, P.coeff n ∈ w) {y : L} (hy : aeval y P = 0) : y ∈ w := by
  have hl : P ∈ Polynomial.lifts (algebraMap w L) :=
    (lifts_iff_coeff_lifts P).mpr (fun n => ⟨⟨_, hc n⟩, rfl⟩)
  obtain ⟨Q, hQ, -, hQm⟩ := lifts_and_degree_eq_and_monic hl hm
  have hi : IsIntegral w y := by
    refine ⟨Q, hQm, ?_⟩
    rw [← Polynomial.eval_map, hQ]
    simpa [aeval_def, eval₂_eq_eval_map] using hy
  obtain ⟨z, hz⟩ := (IsIntegrallyClosed.isIntegral_iff (R := w) (K := L)).mp hi
  rw [← hz]; exact z.2

variable {K L : Type} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]

theorem mem_of_minpoly (w : ValuationSubring L) (y : L)
    (hc : ∀ n, (minpoly K y).coeff n ∈ w.comap (algebraMap K L)) : y ∈ w := by
  have hy : IsIntegral K y := Algebra.IsIntegral.isIntegral y
  refine mem_of_coeff w ((minpoly K y).map (algebraMap K L)) ((minpoly.monic hy).map _)
    (fun n => by rw [coeff_map]; exact hc n) ?_
  rw [aeval_map_algebraMap]; exact minpoly.aeval K y

theorem not_inert (w : ValuationSubring L) (τ : L ≃ₐ[K] L) (x : L) (hx : τ x ≠ x)
    (h1 : ∀ n, (minpoly K x).coeff n ∈ w.comap (algebraMap K L))
    (h2 : ∀ n, (minpoly K (τ x - x)⁻¹).coeff n ∈ w.comap (algebraMap K L))
    (hi : ∀ a ∈ w, w.valuation (τ a - a) < 1) : False := by
  have hxw := mem_of_minpoly w x h1
  have hew := mem_of_minpoly w _ h2
  have hlt := hi x hxw
  have hne : τ x - x ≠ 0 := sub_ne_zero.mpr hx
  have he1 := (w.valuation_le_one_iff _).mpr hew
  have hprod : w.valuation ((τ x - x)⁻¹ * (τ x - x)) < 1 := by
    rw [map_mul]
    calc w.valuation (τ x - x)⁻¹ * w.valuation (τ x - x) ≤ 1 * w.valuation (τ x - x) :=
          mul_le_mul_of_nonneg_right he1 zero_le
      _ = w.valuation (τ x - x) := one_mul _
      _ < 1 := hlt
  rw [inv_mul_cancel₀ hne, map_one] at hprod
  exact lt_irrefl _ hprod

end NonInertialElement
end G
end PadicSections
