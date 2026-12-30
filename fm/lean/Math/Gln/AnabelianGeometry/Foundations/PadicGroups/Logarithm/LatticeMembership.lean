import Gln.AnabelianGeometry.Foundations.PadicGroups.Logarithm.PrimePowerCongruence

noncomputable section

namespace PadicSections
namespace G
namespace Hzk
namespace PadicLogExistenceLipschitz

open PadicDivisibilityPowers

variable {p : ℕ} [hp : Fact p.Prime] {AA : Type} [Ring AA] [Algebra ℤ_[p] AA]
  [Module.Free ℤ_[p] AA] [Module.Finite ℤ_[p] AA]

theorem exists_isPadicLog_of_two_le {s : ℕ} (hs : 2 ≤ s) {g : AA} (h : IsDivisibleByPrimePow p s (g - 1)) :
    ∃ X, IsPadicLog p g X ∧ IsDivisibleByPrimePow p (2 * s - 1) (X - (g - 1)) := by
  have hy : ∀ n, ∃ y : AA, g ^ (p ^ n) - 1 = ((p : ℤ_[p]) ^ (s + n)) • y :=
    fun n => pDiv_add_pow_prime_pow_sub_one (by omega) h n
  choose y hy using hy
  set Xn : ℕ → AA := fun n => ((p : ℤ_[p]) ^ s) • y n with hXn_def
  have hXn : ∀ n, ((p : ℤ_[p]) ^ n) • Xn n = g ^ (p ^ n) - 1 := by
    intro n; rw [hy, hXn_def, smul_smul, ← pow_add, add_comm]
  have step : ∀ n, IsDivisibleByPrimePow p (n + (2 * s - 1)) (Xn (n + 1) - Xn n) := by
    intro n
    have e : ((p : ℤ_[p]) ^ (n + 1)) • (Xn (n + 1) - Xn n) =
        (g ^ (p ^ n)) ^ p - 1 - (p : ℤ_[p]) • (g ^ (p ^ n) - 1) := by
      rw [smul_sub, hXn (n + 1), show ((p : ℤ_[p]) ^ (n + 1)) = (p : ℤ_[p]) * (p : ℤ_[p]) ^ n
        from pow_succ' _ _, mul_smul, hXn n, pow_succ p n, pow_mul]
    have h1 := pDiv_one_add_pow_prime_sub (pDiv_add_pow_prime_pow_sub_one (s := s) (by omega) h n)
    rw [show (1 : AA) + (g ^ (p ^ n) - 1) = g ^ (p ^ n) by abel, ← e] at h1
    exact pDiv_of_pDiv_add_pow_smul (pDiv_of_le (le_of_eq (by omega)) h1)
  obtain ⟨X, hX⟩ := exists_lim_of_pDiv_sub step
  refine ⟨X, fun n => ?_, ?_⟩
  · have e : g ^ (p ^ n) - 1 - ((p : ℤ_[p]) ^ n) • X = ((p : ℤ_[p]) ^ n) • (-(X - Xn n)) := by
      rw [← hXn n, smul_neg, smul_sub]; abel
    rw [e]
    exact pDiv_of_le (by omega) (pDiv_add_pow_smul n (pDiv_neg (hX n)))
  · have h0 := hX 0
    have e : Xn 0 = g - 1 := by
      have := hXn 0; rwa [pow_zero, one_smul, pow_zero, pow_one] at this
    rw [e, zero_add] at h0; exact h0

theorem isPadicLog_pow_prime_pow {g X : AA} (hX : IsPadicLog p g X) (d : ℕ) :
    IsPadicLog p (g ^ (p ^ d)) (((p : ℤ_[p]) ^ d) • X) := by
  intro m
  rw [← pow_mul, ← pow_add, smul_smul, ← pow_add, add_comm m d]
  exact pDiv_of_le (by omega) (hX (d + m))

theorem pow_near {r : ℕ} {x y : AA} (hx : IsDivisibleByPrimePow p 1 (x - 1)) (hy : IsDivisibleByPrimePow p 1 (y - 1))
    (h : IsDivisibleByPrimePow p r (x - y)) : ∀ n : ℕ, IsDivisibleByPrimePow p (r + 1) (x ^ n - y ^ n - (n : AA) * (x - y)) := by
  intro n
  induction n with
  | zero => simp only [pow_zero, sub_self, Nat.cast_zero, zero_mul]; exact pDiv_zero _
  | succ n ih =>
    have e : x ^ (n + 1) - y ^ (n + 1) - ((n + 1 : ℕ) : AA) * (x - y) =
        (x - 1) * (x ^ n - y ^ n) + (x ^ n - y ^ n - (n : AA) * (x - y)) + (x - y) * (y ^ n - 1) := by
      push_cast
      rw [pow_succ' x n, pow_succ' y n]
      noncomm_ring
    rw [e]
    have h3 : IsDivisibleByPrimePow p 1 (y ^ n - 1) := by
      have := pDiv_pow_sub_pow hy n; rwa [one_pow] at this
    refine pDiv_add (pDiv_add ?_ ih) ?_
    · have := pDiv_mul hx (pDiv_pow_sub_pow h n); rwa [add_comm] at this
    · exact pDiv_mul h h3

theorem pow_near_p {r : ℕ} {x y : AA} (hx : IsDivisibleByPrimePow p 1 (x - 1)) (hy : IsDivisibleByPrimePow p 1 (y - 1))
    (h : IsDivisibleByPrimePow p r (x - y)) : ∀ n : ℕ, IsDivisibleByPrimePow p (r + n) (x ^ (p ^ n) - y ^ (p ^ n)) := by
  intro n
  induction n with
  | zero => simpa using h
  | succ n ih =>
    have hx' : IsDivisibleByPrimePow p 1 (x ^ (p ^ n) - 1) := by
      have := pDiv_pow_sub_pow hx (p ^ n); rwa [one_pow] at this
    have hy' : IsDivisibleByPrimePow p 1 (y ^ (p ^ n) - 1) := by
      have := pDiv_pow_sub_pow hy (p ^ n); rwa [one_pow] at this
    have h1 := pow_near hx' hy' ih p
    rw [pow_succ p n, pow_mul, pow_mul]
    have e : (x ^ p ^ n) ^ p - (y ^ p ^ n) ^ p = ((x ^ p ^ n) ^ p - (y ^ p ^ n) ^ p -
        (p : AA) * (x ^ p ^ n - y ^ p ^ n)) + ((p : ℤ_[p]) ^ 1) • (x ^ p ^ n - y ^ p ^ n) := by
      rw [pow_one, smul_cast]; abel
    rw [e, ← add_assoc]
    refine pDiv_add h1 ?_
    have := pDiv_add_pow_smul 1 ih; rwa [add_comm 1] at this

theorem pDiv_sub_of_isPadicLog {r : ℕ} {h h' X X' : AA} (hx : IsDivisibleByPrimePow p 1 (h - 1)) (hy : IsDivisibleByPrimePow p 1 (h' - 1))
    (hr : IsDivisibleByPrimePow p r (h - h')) (hX : IsPadicLog p h X) (hX' : IsPadicLog p h' X') : IsDivisibleByPrimePow p r (X - X') := by
  have e : ((p : ℤ_[p]) ^ r) • (X - X') =
      (h' ^ (p ^ r) - 1 - ((p : ℤ_[p]) ^ r) • X') - (h ^ (p ^ r) - 1 - ((p : ℤ_[p]) ^ r) • X) +
        (h ^ (p ^ r) - h' ^ (p ^ r)) := by rw [smul_sub]; abel
  have : IsDivisibleByPrimePow p (r + r) (((p : ℤ_[p]) ^ r) • (X - X')) := by
    rw [e]
    refine pDiv_add (pDiv_sub ?_ ?_) (pow_near_p hx hy hr r)
    · exact pDiv_of_le (by omega) (hX' r)
    · exact pDiv_of_le (by omega) (hX r)
  exact pDiv_of_pDiv_add_pow_smul this

theorem exists_isPadicLog_mem_lattice {Ga : Subgroup AAˣ} {g : AAˣ} (hg : g ∈ Ga) (h2 : IsDivisibleByPrimePow p 2 ((g : AA) - 1)) :
    ∃ X ∈ LL p Ga, IsPadicLog p (g : AA) X := by
  obtain ⟨X, hX, -⟩ := exists_isPadicLog_of_two_le (le_refl 2) h2
  refine ⟨X, ⟨fun m => g ^ (p ^ m), fun m => m, fun m => Ga.pow_mem hg _, Filter.tendsto_id,
    fun m => ?_⟩, hX⟩
  rw [Units.val_pow_eq_pow_val, ← two_mul]; exact hX m

end PadicLogExistenceLipschitz
end Hzk
end G
end PadicSections
