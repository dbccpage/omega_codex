import Gln.AnabelianGeometry.Foundations.PadicGroups.Logarithm.PrimePowerCongruence

noncomputable section

namespace PadicSections
namespace G
namespace Hzk
namespace PadicLogUniqueness

open PadicDivisibilityPowers

variable {p : ℕ} [hp : Fact p.Prime] {AA : Type} [Ring AA] [Algebra ℤ_[p] AA]
  [Module.Free ℤ_[p] AA] [Module.Finite ℤ_[p] AA]

theorem isPadicLog_unique {g X Y : AA} (hX : IsPadicLog p g X) (hY : IsPadicLog p g Y) : X = Y := by
  rw [← sub_eq_zero]
  apply eq_zero_of_forall_pDiv (p := p); intro m
  have h := pDiv_sub (hY m) (hX m)
  have e : (g ^ (p ^ m) - 1 - ((p : ℤ_[p]) ^ m) • Y) - (g ^ (p ^ m) - 1 - ((p : ℤ_[p]) ^ m) • X) =
      ((p : ℤ_[p]) ^ m) • (X - Y) := by rw [smul_sub]; abel
  rw [e, two_mul] at h
  exact pDiv_of_pDiv_add_pow_smul h

theorem eq_one_of_isPadicLog_zero {g : AA} (h2 : IsDivisibleByPrimePow p 2 (g - 1)) (h : IsPadicLog p g 0) : g = 1 := by
  classical
  by_contra hne
  have hex : ∃ k, ¬ IsDivisibleByPrimePow p k (g - 1) := by
    by_contra hall; push Not at hall; exact hne (sub_eq_zero.1 (eq_zero_of_forall_pDiv (p := p) hall))
  have hk0 : ¬ IsDivisibleByPrimePow p (Nat.find hex) (g - 1) := Nat.find_spec hex
  have hk0' : 3 ≤ Nat.find hex := by
    by_contra hlt; push Not at hlt
    exact hk0 (pDiv_of_le (by omega) h2)
  obtain ⟨a, ha⟩ : ∃ a, Nat.find hex = a + 1 := ⟨Nat.find hex - 1, by omega⟩
  have hpa : IsDivisibleByPrimePow p a (g - 1) := by
    have := Nat.find_min hex (show a < Nat.find hex by omega); push Not at this; exact this
  have claim : ∀ m, IsDivisibleByPrimePow p (a + m + 1) (g ^ (p ^ m) - 1 - ((p : ℤ_[p]) ^ m) • (g - 1)) := by
    intro m
    induction m with
    | zero =>
      simp only [pow_zero, pow_one, one_smul, sub_self]; exact pDiv_zero _
    | succ m ih =>
      have hh : IsDivisibleByPrimePow p (a + m) (g ^ (p ^ m) - 1) := pDiv_add_pow_prime_pow_sub_one (by omega) hpa m
      have h1 := pDiv_one_add_pow_prime_sub hh
      rw [show (1 : AA) + (g ^ (p ^ m) - 1) = g ^ (p ^ m) by abel] at h1
      have e : g ^ (p ^ (m + 1)) - 1 - ((p : ℤ_[p]) ^ (m + 1)) • (g - 1) =
          ((g ^ (p ^ m)) ^ p - 1 - (p : ℤ_[p]) • (g ^ (p ^ m) - 1)) +
          ((p : ℤ_[p]) ^ 1) • (g ^ (p ^ m) - 1 - ((p : ℤ_[p]) ^ m) • (g - 1)) := by
        rw [pow_succ p m, pow_mul, pow_succ' (p : ℤ_[p]) m, mul_smul, pow_one,
          smul_sub (p : ℤ_[p]) (g ^ (p ^ m) - 1)]
        abel
      rw [e]
      refine pDiv_add (pDiv_of_le (by omega) h1) ?_
      have := pDiv_add_pow_smul 1 ih
      exact pDiv_of_le (by omega) this
  have c1 := claim (a + 1)
  have c2 := h (a + 1)
  rw [smul_zero, sub_zero] at c2
  have e : (g ^ (p ^ (a + 1)) - 1) - (g ^ (p ^ (a + 1)) - 1 - ((p : ℤ_[p]) ^ (a + 1)) • (g - 1)) =
      ((p : ℤ_[p]) ^ (a + 1)) • (g - 1) := by abel
  have c4 : IsDivisibleByPrimePow p ((a + 1) + (a + 1)) (((p : ℤ_[p]) ^ (a + 1)) • (g - 1)) := by
    rw [← e]; exact pDiv_sub (pDiv_of_le (by omega) c2) (pDiv_of_le (by omega) c1)
  rw [ha] at hk0
  exact hk0 (pDiv_of_pDiv_add_pow_smul c4)

end PadicLogUniqueness
end Hzk
end G
end PadicSections
