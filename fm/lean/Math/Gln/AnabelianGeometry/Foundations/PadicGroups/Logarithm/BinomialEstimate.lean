import Gln.AnabelianGeometry.Foundations.PadicGroups.NonscalarKernel.LogarithmLatticeDefs

namespace PadicSections
namespace G
namespace Hzk
namespace PadicDivisibilityBasic

variable {p : ℕ} [Fact p.Prime] {AA : Type} [Ring AA] [Algebra ℤ_[p] AA]

theorem zero (k : ℕ) : IsDivisibleByPrimePow p k (0 : AA) := ⟨0, by simp⟩

theorem add {k : ℕ} {Y Z : AA} (h1 : IsDivisibleByPrimePow p k Y) (h2 : IsDivisibleByPrimePow p k Z) : IsDivisibleByPrimePow p k (Y + Z) := by
  obtain ⟨y, rfl⟩ := h1; obtain ⟨z, rfl⟩ := h2; exact ⟨y + z, by rw [smul_add]⟩

theorem neg {k : ℕ} {Y : AA} (h1 : IsDivisibleByPrimePow p k Y) : IsDivisibleByPrimePow p k (-Y) := by
  obtain ⟨y, rfl⟩ := h1; exact ⟨-y, by rw [smul_neg]⟩

theorem sub {k : ℕ} {Y Z : AA} (h1 : IsDivisibleByPrimePow p k Y) (h2 : IsDivisibleByPrimePow p k Z) : IsDivisibleByPrimePow p k (Y - Z) := by
  rw [sub_eq_add_neg]; exact add h1 (neg h2)

theorem mono {k l : ℕ} (hkl : k ≤ l) {Y : AA} (h : IsDivisibleByPrimePow p l Y) : IsDivisibleByPrimePow p k Y := by
  obtain ⟨y, rfl⟩ := h
  refine ⟨((p : ℤ_[p]) ^ (l - k)) • y, ?_⟩
  rw [smul_smul, ← pow_add, Nat.add_sub_cancel' hkl]

theorem mul_left {k : ℕ} (A : AA) {Y : AA} (h : IsDivisibleByPrimePow p k Y) : IsDivisibleByPrimePow p k (A * Y) := by
  obtain ⟨y, rfl⟩ := h; exact ⟨A * y, by rw [mul_smul_comm]⟩

theorem mul_right {k : ℕ} (A : AA) {Y : AA} (h : IsDivisibleByPrimePow p k Y) : IsDivisibleByPrimePow p k (Y * A) := by
  obtain ⟨y, rfl⟩ := h; exact ⟨y * A, by rw [smul_mul_assoc]⟩

theorem mul {k l : ℕ} {Y Z : AA} (h1 : IsDivisibleByPrimePow p k Y) (h2 : IsDivisibleByPrimePow p l Z) : IsDivisibleByPrimePow p (k + l) (Y * Z) := by
  obtain ⟨y, rfl⟩ := h1; obtain ⟨z, rfl⟩ := h2
  exact ⟨y * z, by rw [smul_mul_assoc, mul_smul_comm, smul_smul, pow_add]⟩

theorem smul_self (l : ℕ) (Y : AA) : IsDivisibleByPrimePow p l (((p : ℤ_[p]) ^ l) • Y) := ⟨Y, rfl⟩

theorem smul_pow {k : ℕ} (l : ℕ) {Y : AA} (h : IsDivisibleByPrimePow p k Y) : IsDivisibleByPrimePow p (l + k) (((p : ℤ_[p]) ^ l) • Y) := by
  obtain ⟨y, rfl⟩ := h; exact ⟨y, by rw [smul_smul, pow_add]⟩

theorem smul {k : ℕ} (c : ℤ_[p]) {Y : AA} (h : IsDivisibleByPrimePow p k Y) : IsDivisibleByPrimePow p k (c • Y) := by
  obtain ⟨y, rfl⟩ := h; exact ⟨c • y, by rw [smul_comm]⟩

theorem nsmul {k : ℕ} (n : ℕ) {Y : AA} (h : IsDivisibleByPrimePow p k Y) : IsDivisibleByPrimePow p k (n • Y) := by
  rw [← Nat.cast_smul_eq_nsmul ℤ_[p]]; exact smul _ h

theorem pow {k : ℕ} {Y : AA} (h : IsDivisibleByPrimePow p k Y) : ∀ n : ℕ, IsDivisibleByPrimePow p (k * (n + 1)) (Y ^ (n + 1))
  | 0 => by simpa using h
  | n + 1 => by
    rw [pow_succ, show k * (n + 1 + 1) = k * (n + 1) + k by ring]
    exact mul (pow h n) h

theorem sub_pow {k : ℕ} {x y : AA} (h : IsDivisibleByPrimePow p k (x - y)) : ∀ n : ℕ, IsDivisibleByPrimePow p k (x ^ n - y ^ n)
  | 0 => by simpa using zero k
  | n + 1 => by
    have e : x ^ (n + 1) - y ^ (n + 1) = x ^ n * (x - y) + (x ^ n - y ^ n) * y := by
      rw [pow_succ, pow_succ]; noncomm_ring
    rw [e]; exact add (mul_left _ h) (mul_right _ (sub_pow h n))

theorem pow_sub_one {k : ℕ} {g : AA} (h : IsDivisibleByPrimePow p k (g - 1)) (n : ℕ) : IsDivisibleByPrimePow p k (g ^ n - 1) := by
  simpa using sub_pow h n

theorem binom {t : ℕ} {Z : AA} (h : IsDivisibleByPrimePow p t Z) : ∀ n : ℕ, IsDivisibleByPrimePow p (2 * t) ((1 + Z) ^ n - 1 - n • Z)
  | 0 => by simpa using zero _
  | n + 1 => by
    have e : (1 + Z) ^ (n + 1) - 1 - (n + 1) • Z = ((1 + Z) ^ n - 1 - n • Z) * (1 + Z) + n • (Z * Z) := by
      rw [pow_succ, add_smul, one_smul, ← smul_mul_assoc]; simp only [mul_add, sub_mul, mul_one, one_mul]; abel
    rw [e]
    have hz : IsDivisibleByPrimePow p (2 * t) (Z * Z) := by rw [two_mul]; exact mul h h
    exact add (mul_right _ (binom h n)) (nsmul _ hz)

end PadicDivisibilityBasic
end Hzk
end G
end PadicSections
