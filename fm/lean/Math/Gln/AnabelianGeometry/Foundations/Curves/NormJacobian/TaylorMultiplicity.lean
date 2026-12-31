import Mathlib

noncomputable section

namespace PadicSections
namespace G

open Polynomial

variable {k : Type} [Field k]

theorem taylor_X_sub_C_pow (a : k) (m : ℕ) : taylor a ((X - C a) ^ m) = X ^ m := by
  rw [taylor_apply]; simp [pow_comp, sub_comp]

theorem hasseDeriv_eval_rootMultiplicity (p : k[X]) (hp : p ≠ 0) (a : k) :
    ∃ q : k[X], p = (X - C a) ^ rootMultiplicity a p * q ∧ q.eval a ≠ 0 ∧
      (∀ j < rootMultiplicity a p, (hasseDeriv j p).eval a = 0) ∧
      (hasseDeriv (rootMultiplicity a p) p).eval a = q.eval a := by
  obtain ⟨q, hpq, hnd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp a
  have hq : q.eval a ≠ 0 := fun h => hnd (dvd_iff_isRoot.2 h)
  have ht : taylor a p = X ^ rootMultiplicity a p * taylor a q := by
    conv_lhs => rw [hpq]
    rw [taylor_mul, taylor_X_sub_C_pow]
  refine ⟨q, hpq, hq, fun j hj => ?_, ?_⟩
  · rw [← taylor_coeff, ht, coeff_X_pow_mul', if_neg (by omega)]
  · rw [← taylor_coeff, ht, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, taylor_coeff_zero]

theorem exists_eq_X_sub_C_pow_mul_of_hasseDeriv (p : k[X]) (a : k) (m : ℕ) (h : ∀ j < m, (hasseDeriv j p).eval a = 0) :
    ∃ q : k[X], p = (X - C a) ^ m * q := by
  have hX : X ^ m ∣ taylor a p := by
    rw [X_pow_dvd_iff]
    intro d hd
    rw [taylor_coeff]; exact h d hd
  obtain ⟨r, hr⟩ := hX
  refine ⟨taylor (-a) r, ?_⟩
  have e : p = taylor (-a) (taylor a p) := by rw [taylor_taylor, neg_add_cancel, taylor_zero]
  rw [e, hr, taylor_mul]
  congr 1
  rw [taylor_apply]; simp [pow_comp, sub_eq_add_neg]

theorem aeval_sub_taylor {F : Type} [Field F] [Algebra k F] (t : F) (a : k) (q : k[X]) :
    aeval (t - algebraMap k F a) (taylor a q) = aeval t q := by
  rw [taylor_apply, aeval_comp]
  simp

theorem eval_zero_taylor (a : k) (q : k[X]) : (taylor a q).eval 0 = q.eval a := by
  rw [taylor_eval, zero_add]

end G
end PadicSections
