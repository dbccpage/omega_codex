import Mathlib
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupPTorsion

namespace PadicSections
namespace Z
open PowerSeries AbsoluteGrothendieck.ClassGroupPTorsion

theorem isIntegral_of_eval_inv_eq_zero {K : Type} [Field K] (f : Polynomial ℤ) (h0 : f.coeff 0 = 1) (b : K)
    (hb : b ≠ 0) (hr : Polynomial.eval₂ (Int.castRingHom K) b⁻¹ f = 0) : IsIntegral ℤ b := by
  let _ : Invertible b⁻¹ := invertibleOfNonzero (inv_ne_zero hb)
  have hm : f.reverse.Monic := by
    rw [Polynomial.Monic, Polynomial.reverse_leadingCoeff,
      Polynomial.trailingCoeff_eq_coeff_zero (by rw [h0]; exact one_ne_zero), h0]
  have h2 := (Polynomial.eval₂_reverse_eq_zero_iff (Int.castRingHom K) b⁻¹ f).2 hr
  rw [invOf_eq_inv, inv_inv] at h2
  exact ⟨f.reverse, hm, by rw [algebraMap_int_eq]; exact h2⟩

theorem coeff_card_prod_linear_factors {K : Type} [Field K] (s : Multiset K) :
    (linearFactorProduct s).coeff s.card = (s.map fun b => -b).prod := by
  induction s using Multiset.induction_on with
  | empty => simp [linearFactorProduct]
  | cons b s ih =>
    rw [linearFactorProduct_cons, Multiset.card_cons, Multiset.map_cons, Multiset.prod_cons, sub_mul, one_mul,
      Polynomial.coeff_sub, mul_assoc, Polynomial.coeff_C_mul, mul_comm Polynomial.X,
      Polynomial.coeff_mul_X, ih,
      Polynomial.coeff_eq_zero_of_natDegree_lt ((natDegree_linearFactorProduct_le s).trans_lt (Nat.lt_succ_self _))]
    ring

theorem coeff_two_mul_genus_zeta_numerator {K : Type} [Field K] (Q : K) (hQ : Q ≠ 1) (g : ℕ) (hh : K) (a : ℕ → K)
    (h0 : a 0 = 1)
    (hcls : ∀ n : ℕ, 2 * g ≤ n + 1 → a n * (Q - 1) = hh * (Q ^ (n + 1 - g) - 1))
    (hK : 1 ≤ g → a (2 * g - 2) * (Q - 1) = hh * (Q ^ (g - 1) - 1) + Q ^ g - Q ^ (g - 1)) :
    coeff (2 * g) (mk a * (1 - C Q * X) * (1 - C 1 * X)) = Q ^ g := by
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · simp [h0]
  obtain ⟨k, rfl⟩ : ∃ k, g = k + 1 := ⟨g - 1, by omega⟩
  have e1 : 2 * (k + 1) = (2 * k + 1) + 1 := by ring
  rw [e1, coeff_succ_mul_one_sub_C_mul_X, ← e1, coeff_mul_one_sub_C_mul_X_eq_of_le Q hQ (k + 1) hh a hcls _ le_rfl, coeff_succ_mul_one_sub_C_mul_X, coeff_mk, coeff_mk]
  refine mul_right_cancel₀ (sub_ne_zero.2 hQ) ?_
  have h1 := hcls (2 * k + 1) (by omega)
  have h2 := hK (by omega)
  rw [show 2 * k + 1 + 1 - (k + 1) = k + 1 by omega] at h1
  rw [show 2 * (k + 1) - 2 = 2 * k by omega, show k + 1 - 1 = k by omega] at h2
  rw [pow_succ] at h1 h2 ⊢
  linear_combination (-1 : K) * h1 + Q * h2

end Z
end PadicSections
