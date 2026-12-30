import Mathlib

namespace PadicSections
namespace G

open Polynomial

variable {K : Type} [Field K]

theorem vEvTayA_root (O : ValuationSubring K) (Q : (↥O)[X]) (b δ : O) (h0 : Q.eval b = 0)
    (h1 : O.valuation ((Q.derivative.eval b : O) : K) = 1) (hδ : O.valuation (δ : K) < 1) :
    O.valuation ((Q.eval (b + δ) : O) : K) = O.valuation (δ : K) := by
  obtain ⟨q, hq⟩ := Q.binomExpansion b δ
  have he : Q.eval (b + δ) = δ * (Q.derivative.eval b + q * δ) := by rw [hq, h0]; ring
  rw [he]
  push_cast
  rw [map_mul]
  have hq1 : O.valuation (q : K) ≤ 1 := O.valuation_le_one q
  have hlt : O.valuation ((q : K) * (δ : K)) < O.valuation ((Q.derivative.eval b : O) : K) := by
    rw [h1, map_mul]
    calc O.valuation (q : K) * O.valuation (δ : K) ≤ 1 * O.valuation (δ : K) :=
          by gcongr
      _ < 1 := by rw [one_mul]; exact hδ
  have hv : O.valuation (((Q.derivative.eval b : O) : K) + (q : K) * (δ : K)) = 1 := by
    rw [← h1]
    first | exact Valuation.map_add_eq_of_lt_right _ hlt | exact Valuation.map_add_eq_of_lt_left _ hlt
  rw [hv, mul_one]

theorem vEvTayA_small (O : ValuationSubring K) (H : (↥O)[X]) (N : ℕ) (hH : X ^ N ∣ H) (x0 : O) :
    O.valuation ((H.eval x0 : O) : K) ≤ O.valuation (x0 : K) ^ N := by
  obtain ⟨H', rfl⟩ := hH
  rw [eval_mul, eval_pow, eval_X]
  push_cast
  rw [map_mul, map_pow]
  calc O.valuation (x0 : K) ^ N * O.valuation ((H'.eval x0 : O) : K)
      ≤ O.valuation (x0 : K) ^ N * 1 := by gcongr; exact O.valuation_le_one _
    _ = _ := mul_one _

theorem vEvTayA_step (O : ValuationSubring K) (Gp : Polynomial (↥O)[X]) (β : (↥O)[X]) (L : ℕ)
    (hdiv : X ^ L ∣ Gp.eval β) (x0 b : O)
    (h0 : (Gp.map (evalRingHom x0)).eval b = 0)
    (h1 : O.valuation (((Gp.map (evalRingHom x0)).derivative.eval b : O) : K) = 1)
    (hδ : O.valuation ((β.eval x0 - b : O) : K) < 1) :
    O.valuation ((β.eval x0 - b : O) : K) ≤ O.valuation (x0 : K) ^ L := by
  have hs := vEvTayA_small O (Gp.eval β) L hdiv x0
  have he : (Gp.eval β).eval x0 = (Gp.map (evalRingHom x0)).eval (β.eval x0) := by
    rw [eval_map, ← coe_evalRingHom, Polynomial.eval, hom_eval₂]
    rfl
  have hr := vEvTayA_root O (Gp.map (evalRingHom x0)) b (β.eval x0 - b) h0 h1 hδ
  rw [add_sub_cancel, ← he] at hr
  rw [← hr]; exact hs

end G
end PadicSections
