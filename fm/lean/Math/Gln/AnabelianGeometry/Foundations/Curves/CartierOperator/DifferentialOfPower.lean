import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CartierOperator.TowerAlgebra

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O

theorem dd_root_of_pow_eq {k E : Type} [Field k] [Field E] [Algebra k E] {n : ℕ} {y fE : E}
    (hy : y ^ n = fE) (hy0 : y ≠ 0) (hn : (n : E) ≠ 0) :
    dd (k := k) y = (y / ((n : E) * fE)) • dd (k := k) fE := by
  have hn1 : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp at hn
    · exact h
  have hf0 : fE ≠ 0 := by rw [← hy]; exact pow_ne_zero _ hy0
  have e : dd (k := k) fE = ((n : E) * y ^ (n - 1)) • dd (k := k) y := by
    rw [← hy, dd, Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul E, smul_smul]
  rw [e, smul_smul]
  have : y / ((n : E) * fE) * ((n : E) * y ^ (n - 1)) = 1 := by
    have hyn : y * y ^ (n - 1) = fE := by
      rw [← pow_succ', show n - 1 + 1 = n by omega, hy]
    field_simp
    linear_combination hyn
  rw [this, one_smul]

theorem differential_mul_root_pow {k E : Type} [Field k] [Field E] [Algebra k E] {n : ℕ} {y fE : E}
    (hy : y ^ n = fE) (hy0 : y ≠ 0) (hn : (n : E) ≠ 0) (u : E) (j : ℕ) :
    dd (k := k) (u * y ^ j) =
      y ^ j • (dd (k := k) u + (u * (j : E) / ((n : E) * fE)) • dd (k := k) fE) := by
  have hf0 : fE ≠ 0 := by rw [← hy]; exact pow_ne_zero _ hy0
  rw [dd, Derivation.leibniz, Derivation.leibniz_pow, ← dd, ← dd, dd_root_of_pow_eq hy hy0 hn,
    ← Nat.cast_smul_eq_nsmul E]
  rcases j with _ | m
  · simp
  · simp only [Nat.add_sub_cancel, pow_succ, Nat.cast_succ]
    module

end G
end PadicSections

end
