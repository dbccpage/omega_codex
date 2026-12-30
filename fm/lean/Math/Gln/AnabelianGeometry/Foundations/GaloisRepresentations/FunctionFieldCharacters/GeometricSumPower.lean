import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.CharacterExistence.DifferenceUnit

noncomputable section

namespace PadicSections
namespace G
namespace GeometricSumPowers

theorem geom (x j : ℕ) (hx : 1 ≤ x) : (x - 1) * ∑ t ∈ Finset.range j, x ^ t = x ^ j - 1 := by
  have h := geom_sum_mul (x : ℤ) j
  have hj : 1 ≤ x ^ j := Nat.one_le_pow _ _ hx
  zify [hx, hj]
  rw [mul_comm]
  exact_mod_cast h

theorem pow_one_of {F : Type} [Field F] {y : F} {q Q : ℕ} (hq : 2 ≤ q) (hQ : 2 ≤ Q)
    (hy : y ^ q = y) (hy0 : y ≠ 0) (hd : (Q - 1) ∣ (q - 1)) :
    y ^ ((q ^ (Q - 1) - 1) / (Q - 1)) = 1 := by
  obtain ⟨M, hM⟩ := hd
  have hG := geom q (Q - 1) (by omega)
  have hE : (q ^ (Q - 1) - 1) / (Q - 1) = M * ∑ t ∈ Finset.range (Q - 1), q ^ t := by
    rw [← hG, hM, mul_assoc, Nat.mul_div_cancel_left _ (by omega)]
  rw [hE, pow_mul]
  set w := y ^ M with hwdef
  have hw : w ^ q = w := by rw [hwdef, ← pow_mul, mul_comm, pow_mul, hy]
  have hwt : ∀ t : ℕ, w ^ (q ^ t) = w := by
    intro t
    induction t with
    | zero => simp
    | succ t ih => rw [pow_succ, pow_mul, ih, hw]
  rw [← Finset.prod_pow_eq_pow_sum]
  simp_rw [hwt]
  rw [Finset.prod_const, Finset.card_range, hwdef, ← pow_mul, mul_comm, ← hM]
  exact FiniteConstantPowers.unit_of hq hy hy0

end GeometricSumPowers
end G
end PadicSections
