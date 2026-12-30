import Gln.AnabelianGeometry.Foundations.PadicGroups.Logarithm.Existence

namespace PadicSections
namespace G
namespace Hzk
namespace PadicLogTrivialKernel

open PadicDivisibilityBasic PadicDivisibilityCompleteness

variable {p : ℕ} [hp : Fact p.Prime] {AA : Type} [Ring AA] [Algebra ℤ_[p] AA]
  [Module.Free ℤ_[p] AA] [Module.Finite ℤ_[p] AA]

open PadicLogExistence

theorem uniq {g X Y : AA} (hX : IsPadicLog p g X) (hY : IsPadicLog p g Y) : X = Y := by
  rw [← sub_eq_zero]
  apply inter (p := p)
  intro m
  apply cancel (l := m)
  have := sub (hY m) (hX m)
  rw [show m + m = 2 * m by ring, smul_sub]
  convert this using 1; abel

theorem isPadicLog_pow_prime_pow₂ {g X : AA} (hX : IsPadicLog p g X) (a : ℕ) :
    IsPadicLog p (g ^ (p ^ a)) (((p : ℤ_[p]) ^ a) • X) := by
  intro j
  rw [← pow_mul, ← pow_add, smul_smul, ← pow_add, add_comm j a]
  exact mono (by omega) (hX (a + j))

theorem mem_LL_of_isPadicLog (Ga : Subgroup AAˣ) (g : AAˣ) (hg : g ∈ Ga) {X : AA} (hX : IsPadicLog p (g : AA) X) :
    X ∈ LL p Ga := by
  refine ⟨fun m => g ^ (p ^ m), fun m => m, fun m => Ga.pow_mem hg _, Filter.tendsto_id, fun m => ?_⟩
  rw [Units.val_pow_eq_pow_val, show m + m = 2 * m by ring]
  exact hX m

theorem not_dvd_pow_sub_one_of_not_dvd_sub_one {t : ℕ} (ht : 2 ≤ t) {g : AA} (h : IsDivisibleByPrimePow p t (g - 1)) (hn : ¬ IsDivisibleByPrimePow p (t + 1) (g - 1)) :
    ¬ IsDivisibleByPrimePow p (t + 2) (g ^ p - 1) := by
  intro hc
  apply hn
  apply cancel (l := 1)
  have hb := binom h p
  rw [← Nat.cast_smul_eq_nsmul ℤ_[p], add_sub_cancel] at hb
  have := sub hc (mono (by omega) hb)
  rw [pow_one, show 1 + (t + 1) = t + 2 by omega]
  convert this using 1; abel

theorem eq_one_of_pDiv_two_of_isPadicLog_zero {g : AA} (h2 : IsDivisibleByPrimePow p 2 (g - 1)) (h0 : IsPadicLog p g 0) : g = 1 := by
  by_contra hne
  have hne' : g - 1 ≠ 0 := sub_ne_zero.2 hne
  have hex : ∃ k, ¬ IsDivisibleByPrimePow p k (g - 1) := by
    by_contra hh; push Not at hh; exact hne' (inter hh)
  classical
  let k0 := Nat.find hex
  have hk0 : ¬ IsDivisibleByPrimePow p k0 (g - 1) := Nat.find_spec hex
  have hk2 : 3 ≤ k0 := by
    by_contra hlt
    exact hk0 (mono (by omega) h2)
  have hkt : IsDivisibleByPrimePow p (k0 - 1) (g - 1) := by
    have := Nat.find_min hex (show k0 - 1 < k0 by omega)
    push Not at this; exact this
  set t := k0 - 1 with ht
  have hn : ¬ IsDivisibleByPrimePow p (t + 1) (g - 1) := by rw [show t + 1 = k0 by omega]; exact hk0
  have key : ∀ j, IsDivisibleByPrimePow p (t + j) (g ^ (p ^ j) - 1) ∧ ¬ IsDivisibleByPrimePow p (t + j + 1) (g ^ (p ^ j) - 1) := by
    intro j
    induction j with
    | zero => simpa using ⟨hkt, hn⟩
    | succ j ih =>
      rw [pow_succ, pow_mul]
      refine ⟨?_, ?_⟩
      · rw [show t + (j + 1) = (t + j) + 1 by omega]; exact step (by omega) ih.1
      · rw [show t + (j + 1) + 1 = (t + j) + 2 by omega]; exact not_dvd_pow_sub_one_of_not_dvd_sub_one (by omega) ih.1 ih.2
  have := h0 (t + 1)
  rw [smul_zero, sub_zero] at this
  exact (key (t + 1)).2 (mono (by omega) this)

end PadicLogTrivialKernel
end Hzk
end G
end PadicSections
