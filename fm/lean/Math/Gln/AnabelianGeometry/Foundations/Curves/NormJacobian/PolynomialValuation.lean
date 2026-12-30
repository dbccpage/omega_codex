import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.HenselNormLifting.Defs

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B Polynomial

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem place_valuation_algebraMap_eq_one₆ (Q : HPlace k F) (c : k) (hc : c ≠ 0) :
    Q.1.valuation (algebraMap k F c) = 1 := by
  have h1 := (Q.1.valuation_le_one_iff _).2 (Q.2.1 c)
  have h2 : Q.1.valuation (algebraMap k F c)⁻¹ ≤ 1 := by
    rw [← map_inv₀]; exact (Q.1.valuation_le_one_iff _).2 (Q.2.1 c⁻¹)
  rw [map_inv₀] at h2
  have h0 : Q.1.valuation (algebraMap k F c) ≠ 0 := by
    rw [Ne, Valuation.zero_iff]; exact (map_ne_zero_iff _ (algebraMap k F).injective).2 hc
  exact le_antisymm h1 (by
    by_contra hlt
    push Not at hlt
    have := one_lt_inv_iff₀.2 ⟨zero_lt_iff.2 h0, hlt⟩
    exact absurd h2 (not_le.2 this))

theorem aeval_mem_place₃ (Q : HPlace k F) (t : F) (ht : t ∈ Q.1) (r : k[X]) :
    aeval t r ∈ Q.1 := by
  induction r using Polynomial.induction_on with
  | C c => simpa using Q.2.1 c
  | add p q hp hq => rw [map_add]; exact Q.1.add_mem _ _ hp hq
  | monomial n c _ =>
    rw [map_mul, map_pow, aeval_X, aeval_C]
    exact Q.1.mul_mem _ _ (Q.2.1 c) (Q.1.pow_mem ht _)

theorem valuation_aeval_eq_one_of_eval_ne_zero₂ (Q : HPlace k F) (t : F) (a : k)
    (hQ : Q.1.valuation (t - algebraMap k F a) < 1) (q : k[X]) (hq : q.eval a ≠ 0) :
    Q.1.valuation (aeval t q) = 1 := by
  have ht : t ∈ Q.1 := by
    have h1 : t - algebraMap k F a ∈ Q.1 := (Q.1.valuation_le_one_iff _).1 hQ.le
    have := Q.1.add_mem _ _ h1 (Q.2.1 a)
    simpa using this
  have e := modByMonic_add_div q (X - C a)
  rw [modByMonic_X_sub_C_eq_C_eval] at e
  have e2 : aeval t q = algebraMap k F (q.eval a) + (t - algebraMap k F a) * aeval t (q /ₘ (X - C a)) := by
    conv_lhs => rw [← e]
    simp [map_add, map_mul, aeval_C, aeval_X]
  rw [e2]
  have hs : Q.1.valuation ((t - algebraMap k F a) * aeval t (q /ₘ (X - C a))) < 1 := by
    rw [map_mul]
    have := (Q.1.valuation_le_one_iff _).2 (aeval_mem_place₃ Q t ht (q /ₘ (X - C a)))
    exact lt_of_le_of_lt (mul_le_of_le_one_right' this) hQ
  have hc := place_valuation_algebraMap_eq_one₆ Q _ hq
  have hs' : Q.1.valuation ((t - algebraMap k F a) * aeval t (q /ₘ (X - C a))) <
      Q.1.valuation (algebraMap k F (q.eval a)) := by rw [hc]; exact hs
  exact (Valuation.map_add_eq_of_lt_left _ hs').trans hc

theorem valuation_aeval_eq_pow_rootMultiplicity (Q : HPlace k F) (t : F) (a : k)
    (hQ : Q.1.valuation (t - algebraMap k F a) < 1) (p : k[X]) (hp : p ≠ 0) :
    Q.1.valuation (aeval t p) = Q.1.valuation (t - algebraMap k F a) ^ rootMultiplicity a p := by
  obtain ⟨q, hpq, hnd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp a
  have hq : q.eval a ≠ 0 := by
    intro h; exact hnd (dvd_iff_isRoot.2 h)
  conv_lhs => rw [hpq]
  rw [map_mul, map_pow, map_mul, map_pow, valuation_aeval_eq_one_of_eval_ne_zero₂ Q t a hQ q hq, mul_one]
  simp [map_sub, aeval_X, aeval_C]

end G
end PadicSections
