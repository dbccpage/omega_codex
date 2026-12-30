import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.PlacesOfLine.OrdersAtFinitePlaces

noncomputable section

namespace PadicSections
namespace G
namespace OrdersAtInfinity

open HE LineArithmeticStep PolynomialValuesNear QuotientConstantValues PlacesOverInfinityValues PolynomialOrderFinitePlace Polynomial

variable (p : ℕ) [Fact p.Prime]

theorem val_inf (W : ValuationSubring (RatFuncZModClosure p)) (hX : cX p ∉ W) {P : Polynomial (RatFuncZModClosure p)}
    (hP : ∀ n, P.coeff n ∈ kA p) (h0 : P ≠ 0) :
    W.valuation (P.eval (cX p)) = W.valuation (cX p) ^ P.natDegree := by
  set a := P.leadingCoeff
  have ha0 : a ≠ 0 := leadingCoeff_ne_zero.2 h0
  have hak : a ∈ kA p := hP _
  have hai : a⁻¹ ∈ kA p := FrobeniusOnConstants.inv_mem_kSet p hak
  set M := C a⁻¹ * P
  have hM : M.Monic := monic_C_mul_of_mul_leadingCoeff_eq_one (inv_mul_cancel₀ ha0)
  have hMc : ∀ n, M.coeff n ∈ kA p := by
    intro n
    rw [coeff_C_mul]
    exact (kS p).mul_mem hai (hP n)
  have hdeg : M.natDegree = P.natDegree := natDegree_C_mul (inv_ne_zero ha0)
  have e := monic_inf p W hX M hM hMc
  have hX0 : cX p ≠ 0 := by intro h; exact hX (h ▸ W.zero_mem)
  have h1 : W.valuation (M.eval (cX p) * (cX p)⁻¹ ^ M.natDegree) = 1 := by
    have : M.eval (cX p) * (cX p)⁻¹ ^ M.natDegree =
        (M.eval (cX p) * (cX p)⁻¹ ^ M.natDegree - 1) + 1 := by ring
    rw [this, Valuation.map_add_eq_of_lt_right _ (by rw [map_one]; exact e), map_one]
  rw [map_mul, map_pow, map_inv₀, hdeg] at h1
  have hpos : 0 < W.valuation (cX p) ^ P.natDegree := pow_pos ((W.valuation.pos_iff).2 hX0) _
  have hMv : W.valuation (M.eval (cX p)) = W.valuation (cX p) ^ P.natDegree := by
    rw [inv_pow] at h1
    exact (mul_inv_eq_one₀ hpos.ne').1 h1
  have hPM : P = C a * M := by
    simp only [M, ← mul_assoc, ← C_mul, mul_inv_cancel₀ ha0, C_1, one_mul]
  rw [hPM, eval_mul, eval_C, map_mul, valuation_eq_one_of_mem_kA p W hak ha0, one_mul, hMv, hPM,
    natDegree_C_mul ha0, hdeg]

theorem mem_iff_inf (W : ValuationSubring (RatFuncZModClosure p)) (hX : cX p ∉ W) {P Q : Polynomial (RatFuncZModClosure p)}
    (hP : ∀ n, P.coeff n ∈ kA p) (hQ : ∀ n, Q.coeff n ∈ kA p) (hQ0 : Q ≠ 0) :
    P.eval (cX p) / Q.eval (cX p) ∈ W ↔ P = 0 ∨ P.natDegree ≤ Q.natDegree := by
  by_cases hP0 : P = 0
  · simp [hP0]
  simp only [hP0, false_or]
  have hX0 : cX p ≠ 0 := by intro h; exact hX (h ▸ W.zero_mem)
  have hg : 1 < W.valuation (cX p) := by
    by_contra h
    exact hX ((W.valuation_le_one_iff _).1 (not_lt.1 h))
  rw [← W.valuation_le_one_iff, map_div₀, val_inf p W hX hP hP0, val_inf p W hX hQ hQ0,
    div_le_one₀ (pow_pos (lt_trans zero_lt_one hg) _)]
  exact pow_le_pow_iff_right₀ hg

end OrdersAtInfinity
end G
end PadicSections
