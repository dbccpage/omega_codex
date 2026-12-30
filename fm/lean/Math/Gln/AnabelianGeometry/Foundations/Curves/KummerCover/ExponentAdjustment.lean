import Mathlib

namespace PadicSections
namespace G
namespace CoveringDivisibilityAdjust

theorem dvd_sub_mul_val_of_cast_eq (M : ℕ) [NeZero M] (N : ℕ) (E : ℤ) (z : ZMod M)
    (h : (E : ZMod M) = (N : ZMod M) * z) : (M : ℤ) ∣ E - (N : ℤ) * (z.val : ℤ) := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [h, ZMod.natCast_zmod_val, sub_self]

theorem exists_root_adjust_exponents {L : Type} [Field L] {r : ℕ} (V : Fin r → Lˣ) (E E' : Fin r → ℤ) (M : ℕ)
    (hd : ∀ i, (M : ℤ) ∣ E i - E' i) (a y : L) (hy : y ^ M = a * ↑(∏ i, V i ^ E i)) :
    ∃ m : Fin r → ℤ, (y * ↑(∏ i, V i ^ (-m i))) ^ M = a * ↑(∏ i, V i ^ E' i) := by
  choose m hm using hd
  refine ⟨m, ?_⟩
  rw [mul_pow, hy, ← Units.val_pow_eq_pow_val, mul_assoc, ← Units.val_mul, ← Finset.prod_pow,
    ← Finset.prod_mul_distrib]
  congr 3
  funext i
  rw [← zpow_natCast, ← zpow_mul, ← zpow_add]
  congr 1
  linarith [hm i]

end CoveringDivisibilityAdjust
end G
end PadicSections
