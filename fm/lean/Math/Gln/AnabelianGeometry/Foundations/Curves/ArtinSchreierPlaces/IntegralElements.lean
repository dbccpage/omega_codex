import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.MainTheorem.FunctionFieldStatement

noncomputable section

namespace PadicSections
namespace G

open Polynomial

section
variable {k Y : Type} [Field k] [Field Y] [Algebra k Y]

theorem mem_valuationSubring_of_monic_relation (V : ValuationSubring Y) (x : Y) (n : ℕ) (c : ℕ → Y)
    (hc : ∀ i, c i ∈ V) (h : x ^ n + ∑ i ∈ Finset.range n, c i * x ^ i = 0) : x ∈ V := by
  by_contra hx
  have hx1 : 1 < V.valuation x := by rw [← not_le, V.valuation_le_one_iff]; exact hx
  have hx0 : V.valuation x ≠ 0 := ne_of_gt (lt_trans zero_lt_one hx1)
  have hlt : V.valuation (∑ i ∈ Finset.range n, c i * x ^ i) < V.valuation (x ^ n) := by
    apply Valuation.map_sum_lt _ (by rw [map_pow]; exact pow_ne_zero _ hx0)
    intro i hi
    rw [Finset.mem_range] at hi
    rw [map_mul, map_pow, map_pow]
    calc V.valuation (c i) * V.valuation x ^ i ≤ V.valuation x ^ i :=
          mul_le_of_le_one_left' ((V.valuation_le_one_iff _).2 (hc i))
      _ < V.valuation x ^ n := pow_lt_pow_right₀ hx1 hi
  have := Valuation.map_add_eq_of_lt_left _ hlt
  rw [h, map_zero, map_pow] at this
  exact pow_ne_zero _ hx0 this.symm

theorem mem_valuationSubring_of_isIntegral_intermediateField (F0 : IntermediateField k Y) (V : ValuationSubring Y)
    (hF : ∀ t : F0, (t : Y) ∈ V) (x : Y) (hx : IsIntegral F0 x) : x ∈ V := by
  obtain ⟨q, hq, hqx⟩ := hx
  refine mem_valuationSubring_of_monic_relation V x q.natDegree (fun i => ((q.coeff i : F0) : Y)) (fun i => hF _) ?_
  have := hq.as_sum
  rw [this] at hqx
  simpa [eval₂_add, eval₂_finsetSum, eval₂_mul, eval₂_X_pow] using hqx

theorem aeval_mem_place₄ (V : B.HPlace k Y) (z : Y) (hz : z ∈ V.1) (g : k[X]) :
    aeval z g ∈ V.1 := by
  induction g using Polynomial.induction_on' with
  | add a b ha hb => rw [map_add]; exact V.1.add_mem _ _ ha hb
  | monomial n c =>
    rw [aeval_monomial]
    exact V.1.mul_mem _ _ (V.2.1 c) (V.1.pow_mem hz n)

theorem place_valuation_le_one_of_mem (V : B.HPlace k Y) (t : Y) (ht : t ∈ V.1) :
    V.1.valuation t ≤ 1 := (V.1.valuation_le_one_iff _).2 ht

end

end G
end PadicSections
