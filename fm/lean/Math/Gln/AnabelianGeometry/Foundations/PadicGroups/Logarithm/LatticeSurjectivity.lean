import Gln.AnabelianGeometry.Foundations.PadicGroups.Logarithm.PowerRoots

namespace PadicSections
namespace G
namespace Hzk
namespace PadicLogLatticeSurjectivity

open PadicDivisibilityBasic PadicDivisibilityCompleteness

variable {p : ℕ} [hp : Fact p.Prime] {AA : Type} [Ring AA] [Algebra ℤ_[p] AA]
  [Module.Free ℤ_[p] AA] [Module.Finite ℤ_[p] AA]

open PadicLogExistence PadicLogTrivialKernel ResidueFiltrationStabilizes PadicRootApproximation PadicRootLimit PadicCompactSubsequence Filter

variable [TopologicalSpace AA] [IsModuleTopology ℤ_[p] AA]

theorem last_conj (Ga : Subgroup AAˣ) (hc : IsCompact ((fun g : AAˣ => (g : AA)) '' (Ga : Set AAˣ))) :
    ∃ m₀ : ℕ, ∀ X ∈ LL p Ga, ∃ k ∈ Ga, IsDivisibleByPrimePow p 2 ((k : AA) - 1) ∧
      IsPadicLog p (k : AA) (((p : ℤ_[p]) ^ m₀) • X) := by
  obtain ⟨m₀, h2, hr⟩ := roots (p := p) Ga hc
  refine ⟨m₀, fun X hX => ?_⟩
  obtain ⟨gs, c, hgs, hct, hgc⟩ := hX
  have hap : ∀ n, ∃ r ∈ Ga, ∃ Y : AA, IsDivisibleByPrimePow p m₀ ((r : AA) - 1) ∧ IsPadicLog p (r : AA) Y ∧
      IsDivisibleByPrimePow p (m₀ + n) (Y - ((p : ℤ_[p]) ^ m₀) • X) := by
    intro n
    obtain ⟨m, hm1, hm2⟩ : ∃ m, m₀ + n + 1 ≤ m ∧ n ≤ c m :=
      ((eventually_ge_atTop (m₀ + n + 1)).and (hct.eventually (eventually_ge_atTop n))).exists
    have hgm : IsDivisibleByPrimePow p m ((gs m : AA) - 1) := by
      have := add (mono (by omega) (hgc m)) (smul_self (p := p) m X)
      rwa [sub_add_cancel] at this
    obtain ⟨r, hrG, hr1, hrp⟩ := roots_iter Ga hr (m - m₀) (gs m) (hgs m)
      (by rw [show m₀ + (m - m₀) = m by omega]; exact hgm)
    obtain ⟨Y, hY, -⟩ := exists_isPadicLog_of_one_le (show 1 ≤ m₀ by omega) hr1
    obtain ⟨L, hL, hLb⟩ := exists_isPadicLog_of_one_le (show 1 ≤ m by omega) hgm
    have hpow := isPadicLog_pow_prime_pow₂ hY (m - m₀)
    rw [← Units.val_pow_eq_pow_val, hrp] at hpow
    have heq := uniq hpow hL
    refine ⟨r, hrG, Y, hr1, hY, ?_⟩
    apply cancel (l := m - m₀)
    have e : ((p : ℤ_[p]) ^ (m - m₀)) • (Y - ((p : ℤ_[p]) ^ m₀) • X) =
        (L - ((gs m : AA) - 1)) + ((gs m : AA) - 1 - ((p : ℤ_[p]) ^ m) • X) := by
      rw [smul_sub, heq, smul_smul, ← pow_add, show m - m₀ + m₀ = m by omega]; abel
    rw [e]
    exact add (mono (by omega) hLb) (mono (by omega) (hgc m))
  choose r hrG Y hr1 hY hYX using hap
  obtain ⟨γ, hγ, φ, hφ, hev⟩ := subseq (p := p) Ga hc r hrG
  refine ⟨γ, hγ, ?_, fun j => ?_⟩
  · obtain ⟨n, hn⟩ := (hev m₀).exists
    have := sub (hr1 (φ n)) hn
    rw [sub_sub_sub_cancel_left] at this
    exact mono h2 this
  · obtain ⟨n, hn, hnj⟩ := ((hev (2 * j)).and (eventually_ge_atTop j)).exists
    have hφn : j ≤ φ n := hnj.trans (hφ.id_le n)
    have ha := sub_pow hn (p ^ j)
    have hb := hY (φ n) j
    have hc' := PadicDivisibilityBasic.smul_pow j (hYX (φ n))
    have e : (γ : AA) ^ (p ^ j) - 1 - ((p : ℤ_[p]) ^ j) • (((p : ℤ_[p]) ^ m₀) • X) =
        -((r (φ n) : AA) ^ (p ^ j) - (γ : AA) ^ (p ^ j)) +
          ((r (φ n) : AA) ^ (p ^ j) - 1 - ((p : ℤ_[p]) ^ j) • Y (φ n)) +
          ((p : ℤ_[p]) ^ j) • (Y (φ n) - ((p : ℤ_[p]) ^ m₀) • X) := by
      rw [smul_sub]; abel
    rw [e]
    exact add (add (neg ha) hb) (mono (by omega) hc')

end PadicLogLatticeSurjectivity
end Hzk
end G
end PadicSections
