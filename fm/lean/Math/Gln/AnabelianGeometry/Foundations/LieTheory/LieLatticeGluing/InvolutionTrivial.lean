import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open Filter

theorem eq_zero_of_forall_padicInt_pow_smul_via_krull (p : ℕ) [Fact p.Prime] {M : Type*} [AddCommGroup M] [Module ℤ_[p] M]
    [Module.Finite ℤ_[p] M] (x : M) (h : ∀ k : ℕ, ∃ y : M, x = ((p : ℤ_[p]) ^ k) • y) : x = 0 := by
  have hI : (Ideal.span {(p : ℤ_[p])}) ≠ ⊤ := by
    rw [Ne, Ideal.span_singleton_eq_top, PadicInt.isUnit_iff]
    rw [PadicInt.norm_p]
    exact inv_ne_one.2 (by exact_mod_cast (Fact.out : p.Prime).one_lt.ne')
  have hb := Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (M := M) _ hI
  have hx : x ∈ (⨅ i : ℕ, (Ideal.span {(p : ℤ_[p])}) ^ i • ⊤ : Submodule ℤ_[p] M) := by
    rw [Submodule.mem_iInf]
    intro i
    obtain ⟨y, hy⟩ := h i
    rw [hy]
    apply Submodule.smul_mem_smul _ Submodule.mem_top
    rw [Ideal.span_singleton_pow]
    exact Ideal.mem_span_singleton_self _
  rw [hb] at hx
  exact (Submodule.mem_bot _).1 hx

theorem eq_zero_of_forall_pow_smul_map_tendsto (p : ℕ) [Fact p.Prime] {V P : Type*} [AddCommGroup V] [Module ℤ_[p] V]
    [AddCommGroup P] [Module ℤ_[p] P] [Module.Finite ℤ_[p] P] (φ : P →ₗ[ℤ_[p]] V) (v : V)
    (c : ℕ → ℕ) (hc : Tendsto c atTop atTop) (h : ∀ m, ∃ y, v = ((p : ℤ_[p]) ^ (c m)) • φ y) :
    v = 0 := by
  obtain ⟨y0, hy0⟩ := h 0
  have hv : v ∈ LinearMap.range φ := by
    rw [hy0, ← map_smul]; exact LinearMap.mem_range_self _ _
  have key : (⟨v, hv⟩ : LinearMap.range φ) = 0 := by
    apply eq_zero_of_forall_padicInt_pow_smul_via_krull p
    intro k
    obtain ⟨m, hm⟩ := (hc.eventually_ge_atTop k).exists
    obtain ⟨y, hy⟩ := h m
    refine ⟨⟨φ (((p : ℤ_[p]) ^ (c m - k)) • y), LinearMap.mem_range_self _ _⟩, ?_⟩
    apply Subtype.ext
    simp only [SetLike.val_smul]
    rw [hy, map_smul, smul_smul, ← pow_add, Nat.add_sub_cancel' hm]
  exact congrArg Subtype.val key

theorem padicInt_pow_smul_eq_natCast_pow_mul (p : ℕ) [Fact p.Prime] {R0 : Type*} [CommRing R0] [Algebra ℤ_[p] R0]
    (k : ℕ) (x : R0) : ((p : ℤ_[p]) ^ k) • x = (p : R0) ^ k * x := by
  rw [Algebra.smul_def, map_pow, map_natCast]

theorem one_ne_prime_smul (p : ℕ) [Fact p.Prime] {R0 : Type*} [CommRing R0] [IsDomain R0] [Algebra ℤ_[p] R0]
    [Module.Free ℤ_[p] R0] [Module.Finite ℤ_[p] R0] (t : R0) : (1 : R0) ≠ (p : ℤ_[p]) • t := by
  intro h
  have h0 : (1 : R0) = 0 := by
    apply eq_zero_of_forall_padicInt_pow_smul_via_krull p
    intro k
    refine ⟨t ^ k, ?_⟩
    rw [← smul_pow, ← h, one_pow]
  exact one_ne_zero h0

theorem eq_one_of_mul_self_eq_one_of_sub_one_eq_sq_smul (p : ℕ) [Fact p.Prime] {R0 : Type*} [CommRing R0] [IsDomain R0] [Algebra ℤ_[p] R0]
    [Module.Free ℤ_[p] R0] [Module.Finite ℤ_[p] R0] (r s : R0) (h1 : r * r = 1)
    (h2 : r - 1 = ((p : ℤ_[p]) ^ 2) • s) : r = 1 := by
  have hm : (r - 1) * (r + 1) = 0 := by linear_combination h1
  rcases mul_eq_zero.1 hm with h | h
  · exact sub_eq_zero.1 h
  exfalso
  rw [padicInt_pow_smul_eq_natCast_pow_mul] at h2
  have hr : r = -1 := eq_neg_of_add_eq_zero_left h
  rw [hr] at h2
  have hp := (Fact.out : p.Prime)
  by_cases h2p : p = 2
  · subst h2p
    have h3 : (2 : R0) * (2 * s + 1) = 0 := by
      push_cast at h2; linear_combination -h2
    have h20 : (2 : R0) ≠ 0 := by
      intro h0
      have : ((2 : ℤ_[2]) • (1 : R0)) = 0 := by rw [two_smul]; linear_combination h0
      rcases smul_eq_zero.1 this with h' | h'
      · exact two_ne_zero h'
      · exact one_ne_zero h'
    have h4 : 2 * s + 1 = 0 := (mul_eq_zero.1 h3).resolve_left h20
    apply one_ne_prime_smul 2 (R0 := R0) (-s)
    rw [Algebra.smul_def, map_natCast]; push_cast; linear_combination h4
  · have hc : IsCoprime (2 : ℤ) ((p : ℤ) ^ 2) := by
      apply IsCoprime.pow_right
      rw [Int.isCoprime_iff_gcd_eq_one]
      have : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).2 (Ne.symm h2p)
      simpa [Int.gcd] using this
    obtain ⟨a, b, hab⟩ := hc
    have hab' : (a : R0) * 2 + (b : R0) * (p : R0) ^ 2 = 1 := by
      have := congrArg (Int.cast : ℤ → R0) hab
      push_cast at this; exact this
    apply one_ne_prime_smul p (R0 := R0) ((p : R0) * (b - a * s))
    rw [Algebra.smul_def, map_natCast]
    linear_combination (-1 : R0) * hab' - (a : R0) * h2

end Hzk
end G
end PadicSections
