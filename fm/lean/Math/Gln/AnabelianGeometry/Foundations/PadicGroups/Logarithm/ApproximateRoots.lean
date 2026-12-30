import Gln.AnabelianGeometry.Foundations.PadicGroups.Logarithm.FiltrationStabilizes

namespace PadicSections
namespace G
namespace Hzk
namespace PadicRootApproximation

open PadicDivisibilityBasic PadicDivisibilityCompleteness

variable {p : ℕ} [hp : Fact p.Prime] {AA : Type} [Ring AA] [Algebra ℤ_[p] AA]
  [Module.Free ℤ_[p] AA] [Module.Finite ℤ_[p] AA]

open PadicLogExistence ResidueFiltrationStabilizes Filter

omit [Module.Free ℤ_[p] AA] [Module.Finite ℤ_[p] AA] in
theorem comm_pow {a c : ℕ} {g u : AA} (hg : IsDivisibleByPrimePow p a (g - 1)) (hu : IsDivisibleByPrimePow p c (u - 1)) :
    ∀ k : ℕ, IsDivisibleByPrimePow p (a + c) ((g * u) ^ k - g ^ k * u ^ k)
  | 0 => by simpa using zero _
  | k + 1 => by
    have e : (g * u) ^ (k + 1) - g ^ (k + 1) * u ^ (k + 1) =
        ((g * u) ^ k - g ^ k * u ^ k) * (g * u) +
          g ^ k * ((u ^ k - 1) * (g - 1) - (g - 1) * (u ^ k - 1)) * u := by
      rw [pow_succ, pow_succ, pow_succ]; noncomm_ring
    rw [e]
    have huk := pow_sub_one hu k
    refine add (mul_right _ (comm_pow hg hu k)) (mul_right _ (mul_left _ (sub ?_ (mul hg huk))))
    rw [add_comm]; exact mul huk hg

theorem approx (Ga : Subgroup AAˣ) {m₀ : ℕ} (h2 : 2 ≤ m₀)
    (hst : ∀ m, m₀ ≤ m → LevelResidueSet (p := p) Ga m = LevelResidueSet Ga m₀) {m : ℕ} (hm : m₀ ≤ m)
    (h : AAˣ) (hh : h ∈ Ga) (h1 : IsDivisibleByPrimePow p (m + 1) ((h : AA) - 1)) :
    ∀ n, ∃ g ∈ Ga, IsDivisibleByPrimePow p m ((g : AA) - 1) ∧ IsDivisibleByPrimePow p (n + m + 2) ((g : AA) ^ p - h)
  | 0 => by simpa [zero_add] using root_step Ga h2 hst hm h hh h1
  | n + 1 => by
    obtain ⟨g, hg, hg1, hgp⟩ := approx Ga h2 hst hm h hh h1 n
    set e : AAˣ := (g ^ p)⁻¹ * h with he
    have heG : e ∈ Ga := Ga.mul_mem (Ga.inv_mem (Ga.pow_mem hg _)) hh
    have he1 : IsDivisibleByPrimePow p ((n + m + 1) + 1) ((e : AA) - 1) := by
      have : (e : AA) - 1 = ((↑(g ^ p)⁻¹ : AAˣ) : AA) * ((h : AA) - (g : AA) ^ p) := by
        rw [he, Units.val_mul, mul_sub, ← Units.val_pow_eq_pow_val, Units.inv_mul]
      rw [this]
      have hn := neg hgp
      rw [neg_sub] at hn
      rw [show n + m + 1 + 1 = n + m + 2 by omega]
      exact mul_left _ hn
    obtain ⟨u, hu, hu1, hup⟩ := root_step Ga h2 hst (show m₀ ≤ n + m + 1 by omega) e heG he1
    refine ⟨g * u, Ga.mul_mem hg hu, ?_, ?_⟩
    · rw [Units.val_mul, show (g : AA) * u - 1 = (g : AA) * (u - 1) + (g - 1) by noncomm_ring]
      exact add (mul_left _ (mono (by omega) hu1)) hg1
    · have hge : (g : AA) ^ p * e = h := by
        rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, he, mul_inv_cancel_left]
      have e2 : ((g * u : AAˣ) : AA) ^ p - h = (((g : AA) * u) ^ p - (g : AA) ^ p * (u : AA) ^ p) +
          (g : AA) ^ p * ((u : AA) ^ p - e) := by
        rw [Units.val_mul, mul_sub, hge]; abel
      rw [e2]
      exact add (mono (by omega) (comm_pow hg1 hu1 p))
        (mul_left _ (mono (by omega) hup))

end PadicRootApproximation
end Hzk
end G
end PadicSections
