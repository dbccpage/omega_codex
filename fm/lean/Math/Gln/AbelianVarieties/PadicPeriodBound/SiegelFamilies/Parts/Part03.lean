import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.ThetaSeries.ClassicalProperties

namespace MumfordTateTateForms.LG.LevelRing
namespace C
variable {V M : Type} [AddCommGroup V] [CommGroup M] {ρ : V → M}

theorem line (h : ∀ x y, ρ (x + y) * ρ (x - y) = ρ x ^ 2 * ρ y ^ 2) (x y : V) (n : ℕ) :
    ρ (x + n • y) = ρ x * ρ y ^ (n ^ 2) * (ρ (x + y) / (ρ x * ρ y)) ^ n := by
  generalize hb : ρ (x + y) / (ρ x * ρ y) = b
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp [← hb]
  | more n h0 h1 =>
    have e := h (x + (n + 1) • y) y
    rw [show x + (n + 1) • y + y = x + (n + 2) • y by simp only [succ_nsmul]; abel,
      show x + (n + 1) • y - y = x + n • y by simp only [succ_nsmul]; abel, h0, h1] at e
    refine mul_right_cancel (e.trans ?_)
    rw [show (n + 1) ^ 2 = n ^ 2 + n + n + 1 by ring, show (n + 2) ^ 2 = n ^ 2 + n + n + n + n + 1 + 1 + 1 + 1 by ring]
    generalize n ^ 2 = k
    simp only [pow_add, pow_one, pow_two]
    ac_rfl

theorem mul_pt (h0 : ρ 0 = 1) (h : ∀ x y, ρ (x + y) * ρ (x - y) = ρ x ^ 2 * ρ y ^ 2) (y : V) (n : ℕ) :
    ρ (n • y) = ρ y ^ (n ^ 2) := by
  simpa [h0] using line h 0 y n

theorem symm_of (h0 : ρ 0 = 1) (h : ∀ x y, ρ (x + y) * ρ (x - y) = ρ x ^ 2 * ρ y ^ 2) (n : ℕ) (hn : ∀ y, ρ (n • y) = 1) (x y : V) :
    ρ (x + n • y) * ρ y = ρ (y + n • x) * ρ x := by
  rw [line h, line h y x, ← mul_pt h0 h, ← mul_pt h0 h, hn, hn, add_comm y x, mul_comm (ρ y) (ρ x)]
  simp only [mul_one]
  ac_rfl
end C

theorem rhoRow_of : RhoRow := by
  intro V M _ _ Λ ρ h0 hp h y c ν hν hc
  have a : ρ y ^ (ν ^ 2) = 1 := by rw [← C.mul_pt h0 h, ← zero_add (ν • y), hp _ _ hν, h0]
  have b : ρ y ^ (2 * ν) = 1 := by
    have e := C.mul_pt h0 h y (ν + 1)
    rw [succ_nsmul', hp _ _ hν, show (ν + 1) ^ 2 = ν ^ 2 + 2 * ν + 1 by ring, pow_succ, pow_add, a, one_mul] at e
    exact mul_right_cancel (e.symm.trans (one_mul _).symm)
  rw [C.mul_pt h0 h, ← orderOf_dvd_iff_pow_eq_one]
  exact (Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one a) (orderOf_dvd_of_pow_eq_one b)).trans hc

end MumfordTateTateForms.LG.LevelRing
