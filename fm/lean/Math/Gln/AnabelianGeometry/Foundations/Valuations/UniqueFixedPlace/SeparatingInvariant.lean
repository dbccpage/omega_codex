import Gln.AnabelianGeometry.Foundations.Valuations.UniqueFixedPlace.Statements

namespace PadicSections
namespace G

variable {p : ℕ} {ka E A : Type} [Field ka] [Field E] [Field A] [Algebra E A] [Algebra ka E]

theorem exists_algebraMap_not_mem_of_ne_top₂ (hS : IsFiniteFunctionFieldSetting p ka E A) (W : ValuationSubring A) (hW : W ≠ ⊤) :
    ∃ e : E, algebraMap E A e ∉ W := by
  by_contra h
  push Not at h
  apply hW
  rw [eq_top_iff]
  intro a _
  by_contra ha
  have : Algebra.IsAlgebraic E A := hS.2.2.2.2.isAlgebraic
  have hint : IsIntegral E a := (Algebra.IsAlgebraic.isAlgebraic (R := E) a).isIntegral
  obtain ⟨P, hPm, hP⟩ := hint
  have h1 : 1 < W.valuation a := by
    rw [← not_le, ValuationSubring.valuation_le_one_iff]; exact ha
  have hsum := congrArg (Polynomial.eval₂ (algebraMap E A) a) hPm.as_sum
  rw [hP] at hsum
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum,
    Polynomial.eval₂_mul, Polynomial.eval₂_C] at hsum
  have hne : W.valuation a ^ P.natDegree ≠ 0 := pow_ne_zero _ (ne_of_gt (lt_trans zero_lt_one h1))
  have hlt : W.valuation (∑ i ∈ Finset.range P.natDegree,
      algebraMap E A (P.coeff i) * a ^ i) < W.valuation a ^ P.natDegree := by
    apply Valuation.map_sum_lt _ hne
    intro i hi
    rw [map_mul, map_pow]
    have hc : W.valuation (algebraMap E A (P.coeff i)) ≤ 1 :=
      (ValuationSubring.valuation_le_one_iff _ _).2 (h _)
    calc W.valuation (algebraMap E A (P.coeff i)) * W.valuation a ^ i
        ≤ 1 * W.valuation a ^ i := by gcongr
      _ = W.valuation a ^ i := one_mul _
      _ < W.valuation a ^ P.natDegree := pow_lt_pow_right₀ h1 (Finset.mem_range.1 hi)
  have heq : a ^ P.natDegree = -(∑ i ∈ Finset.range P.natDegree,
      algebraMap E A (P.coeff i) * a ^ i) := by
    rw [eq_neg_iff_add_eq_zero]; exact hsum.symm
  have := congrArg W.valuation heq
  rw [Valuation.map_neg, map_pow] at this
  rw [this] at hlt
  exact lt_irrefl _ hlt


theorem exists_invariant_lt_one_and_sub_one_lt_one (hS : IsFiniteFunctionFieldSetting p ka E A) (hR : ClosurePlacesRankOne p ka E A) (g : GaloisClosureAutGroup E A)
    (W W' : ValuationSubring A) (hW : W ≠ ⊤) (x : A) (hx : g x = x)
    (hxW : x ∈ W) (hxW' : x ∉ W') :
    ∃ a : A, g a = a ∧ W.valuation a < 1 ∧ W'.valuation (a - 1) < 1 := by
  obtain ⟨e, he⟩ := exists_algebraMap_not_mem_of_ne_top₂ hS W hW
  set w := algebraMap E A e with hwdef
  have hW'ne : W' ≠ ⊤ := by
    intro ht; apply hxW'; rw [ht]; exact ValuationSubring.mem_top x
  have hw0 : w ≠ 0 := by intro h0; apply he; rw [h0]; exact W.zero_mem
  have hx0 : x ≠ 0 := by intro h0; apply hxW'; rw [h0]; exact W'.zero_mem
  have hvw : 1 < W.valuation w := by
    rw [← not_le, ValuationSubring.valuation_le_one_iff]; exact he
  have hvwi : W.valuation w⁻¹ < 1 := by
    rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hvw
  have hvx : 1 < W'.valuation x := by
    rw [← not_le, ValuationSubring.valuation_le_one_iff]; exact hxW'
  have hvxi : W'.valuation x⁻¹ < 1 := by
    rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hvx
  obtain ⟨N, hN⟩ := hR hS W' hW'ne x⁻¹ w⁻¹ hvxi (inv_ne_zero hw0)
  set b := x ^ N * w⁻¹ with hbdef
  have hgw : g w = w := g.commutes e
  have hgb : g b = b := by rw [hbdef, map_mul, map_pow, map_inv₀, hx, hgw]
  have hb0 : b ≠ 0 := mul_ne_zero (pow_ne_zero _ hx0) (inv_ne_zero hw0)
  have hvb : W.valuation b < 1 := by
    rw [hbdef, map_mul, map_pow]
    have hx1 : W.valuation x ≤ 1 := (ValuationSubring.valuation_le_one_iff _ _).2 hxW
    calc W.valuation x ^ N * W.valuation w⁻¹ ≤ 1 * W.valuation w⁻¹ := by
          gcongr; exact pow_le_one₀ zero_le hx1
      _ < 1 := by rw [one_mul]; exact hvwi
  have hvbi : W'.valuation b⁻¹ < 1 := by
    have : b⁻¹ = x⁻¹ ^ N * w := by rw [hbdef, mul_inv, inv_pow, inv_inv]
    rw [this, map_mul, map_pow]
    have hpos : (0 : _) < W'.valuation w := by
      rw [zero_lt_iff]; exact (Valuation.ne_zero_iff _).2 hw0
    calc W'.valuation x⁻¹ ^ N * W'.valuation w < W'.valuation w⁻¹ * W'.valuation w :=
          mul_lt_mul_of_pos_right hN hpos
      _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hw0, map_one]
  have h1b : W.valuation (1 + b) = 1 := Valuation.map_one_add_of_lt _ hvb
  have h1b0 : 1 + b ≠ 0 := by
    intro h0; rw [h0, map_zero] at h1b; exact zero_ne_one h1b
  have h1bi : W'.valuation (1 + b⁻¹) = 1 := Valuation.map_one_add_of_lt _ hvbi
  have h1bi0 : 1 + b⁻¹ ≠ 0 := by
    intro h0; rw [h0, map_zero] at h1bi; exact zero_ne_one h1bi
  refine ⟨b * (1 + b)⁻¹, ?_, ?_, ?_⟩
  · rw [map_mul, map_inv₀, map_add, map_one, hgb]
  · rw [map_mul, map_inv₀, h1b, inv_one, mul_one]; exact hvb
  · have e1 : b⁻¹ * (1 + b⁻¹)⁻¹ = (1 + b)⁻¹ := by
      rw [← mul_inv, mul_add, mul_one, mul_inv_cancel₀ hb0, add_comm]
    have e2 : b * (1 + b)⁻¹ - 1 = -(1 + b)⁻¹ := by
      calc b * (1 + b)⁻¹ - 1 = b * (1 + b)⁻¹ - (1 + b) * (1 + b)⁻¹ := by
            rw [mul_inv_cancel₀ h1b0]
        _ = -(1 + b)⁻¹ := by ring
    have : b * (1 + b)⁻¹ - 1 = -(b⁻¹ * (1 + b⁻¹)⁻¹) := by rw [e1, e2]
    rw [this, Valuation.map_neg, map_mul, map_inv₀ _ (1 + b⁻¹), h1bi, inv_one, mul_one]
    exact hvbi

end G
end PadicSections
