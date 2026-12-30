import Gln.AnabelianGeometry.Foundations.PadicGroups.Logarithm.Completeness

namespace PadicSections
namespace G
namespace Hzk
namespace PadicLogExistence

open PadicDivisibilityBasic PadicDivisibilityCompleteness

variable {p : ℕ} [hp : Fact p.Prime] {AA : Type} [Ring AA] [Algebra ℤ_[p] AA]
  [Module.Free ℤ_[p] AA] [Module.Finite ℤ_[p] AA]

theorem step {t : ℕ} (ht : 1 ≤ t) {g : AA} (h : IsDivisibleByPrimePow p t (g - 1)) : IsDivisibleByPrimePow p (t + 1) (g ^ p - 1) := by
  have hb := binom h p
  have e : g ^ p - 1 = ((1 + (g - 1)) ^ p - 1 - p • (g - 1)) + p • (g - 1) := by
    rw [add_sub_cancel]; abel
  rw [e]
  refine add (mono (by omega) hb) ?_
  rw [← Nat.cast_smul_eq_nsmul ℤ_[p]]
  have := smul_pow (p := p) 1 h
  rw [pow_one, add_comm] at this; exact this

theorem zpow_div {s : ℕ} (hs : 1 ≤ s) {g : AA} (h : IsDivisibleByPrimePow p s (g - 1)) :
    ∀ j, IsDivisibleByPrimePow p (j + s) (g ^ (p ^ j) - 1)
  | 0 => by simpa using h
  | j + 1 => by
    rw [pow_succ, pow_mul, show j + 1 + s = (j + s) + 1 by omega]
    exact step (by omega) (zpow_div hs h j)

theorem exists_isPadicLog_of_one_le {s : ℕ} (hs : 1 ≤ s) {g : AA} (h : IsDivisibleByPrimePow p s (g - 1)) :
    ∃ X : AA, IsPadicLog p g X ∧ IsDivisibleByPrimePow p (2 * s - 1) (X - (g - 1)) := by
  have hZ := zpow_div hs h
  have hX : ∀ j, ∃ x : AA, g ^ (p ^ j) - 1 = ((p : ℤ_[p]) ^ j) • x :=
    fun j => mono (by omega) (hZ j)
  choose X hXe using hX
  have hstep : ∀ j, IsDivisibleByPrimePow p (j + (2 * s - 1)) (X (j + 1) - X j) := by
    intro j
    apply cancel (l := j + 1)
    have e1 : ((p : ℤ_[p]) ^ (j + 1)) • X j = (p : ℤ_[p]) • (g ^ (p ^ j) - 1) := by
      rw [hXe j, smul_smul, pow_succ']
    have e2 : g ^ (p ^ (j + 1)) = (1 + (g ^ (p ^ j) - 1)) ^ p := by
      rw [add_sub_cancel, ← pow_mul, pow_succ]
    rw [show j + 1 + (j + (2 * s - 1)) = 2 * (j + s) by omega, smul_sub, ← hXe (j + 1), e1, e2]
    have hb := binom (hZ j) p
    rw [← Nat.cast_smul_eq_nsmul ℤ_[p]] at hb
    exact hb
  obtain ⟨L, hL⟩ := complete X (2 * s - 1) hstep
  refine ⟨L, fun m => ?_, ?_⟩
  · rw [hXe m, ← smul_sub]
    have := smul_pow m (neg (hL m))
    rw [neg_sub] at this
    exact mono (by omega) this
  · have h0 := hL 0
    have e0 := hXe 0
    simp only [pow_zero, pow_one, one_smul] at e0
    rw [e0]; simpa using h0

end PadicLogExistence
end Hzk
end G
end PadicSections
