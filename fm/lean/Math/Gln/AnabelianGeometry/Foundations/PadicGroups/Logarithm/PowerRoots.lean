import Gln.AnabelianGeometry.Foundations.PadicGroups.Logarithm.ApproximateRoots

namespace PadicSections
namespace G
namespace Hzk
namespace PadicRootLimit

open PadicDivisibilityBasic PadicDivisibilityCompleteness

variable {p : ℕ} [hp : Fact p.Prime] {AA : Type} [Ring AA] [Algebra ℤ_[p] AA]
  [Module.Free ℤ_[p] AA] [Module.Finite ℤ_[p] AA]

open PadicLogExistence ResidueFiltrationStabilizes PadicRootApproximation PadicCompactSubsequence Filter

variable [TopologicalSpace AA] [IsModuleTopology ℤ_[p] AA]

theorem limit (Ga : Subgroup AAˣ) (hc : IsCompact ((fun g : AAˣ => (g : AA)) '' (Ga : Set AAˣ)))
    {m : ℕ} (h : AAˣ) (t : ℕ → AAˣ) (ht : ∀ n, t n ∈ Ga) (h1 : ∀ n, IsDivisibleByPrimePow p m ((t n : AA) - 1))
    (h2 : ∀ n, IsDivisibleByPrimePow p n ((t n : AA) ^ p - h)) :
    ∃ γ ∈ Ga, IsDivisibleByPrimePow p m ((γ : AA) - 1) ∧ γ ^ p = h := by
  obtain ⟨γ, hγ, φ, hφ, hev⟩ := subseq (p := p) Ga hc t ht
  refine ⟨γ, hγ, ?_, ?_⟩
  · obtain ⟨n, hn⟩ := (hev m).exists
    have := sub (h1 (φ n)) hn
    rwa [sub_sub_sub_cancel_left] at this
  · apply Units.ext
    rw [Units.val_pow_eq_pow_val, ← sub_eq_zero]
    apply inter (p := p)
    intro N
    obtain ⟨n, hn, hnN⟩ := ((hev N).and (eventually_ge_atTop N)).exists
    have ha := sub_pow hn p
    have hb := mono (show N ≤ φ n from hnN.trans (hφ.id_le n)) (h2 (φ n))
    have := sub hb ha
    rwa [sub_sub_sub_cancel_left] at this

theorem roots (Ga : Subgroup AAˣ) (hc : IsCompact ((fun g : AAˣ => (g : AA)) '' (Ga : Set AAˣ))) :
    ∃ m₀, 2 ≤ m₀ ∧ ∀ m, m₀ ≤ m → ∀ h ∈ Ga, IsDivisibleByPrimePow p (m + 1) ((h : AA) - 1) →
      ∃ g ∈ Ga, IsDivisibleByPrimePow p m ((g : AA) - 1) ∧ g ^ p = h := by
  obtain ⟨m₀, h2, hst⟩ := stab (p := p) Ga
  refine ⟨m₀, h2, fun m hm h hh h1 => ?_⟩
  have ha := approx Ga h2 hst hm h hh h1
  choose t ht ht1 htp using ha
  exact limit Ga hc h t ht ht1 (fun n => mono (by omega) (htp n))

omit [Module.Free ℤ_[p] AA] [Module.Finite ℤ_[p] AA] [TopologicalSpace AA] [IsModuleTopology ℤ_[p] AA] in
theorem roots_iter (Ga : Subgroup AAˣ) {m₀ : ℕ}
    (hr : ∀ m, m₀ ≤ m → ∀ h ∈ Ga, IsDivisibleByPrimePow p (m + 1) ((h : AA) - 1) →
      ∃ g ∈ Ga, IsDivisibleByPrimePow p m ((g : AA) - 1) ∧ g ^ p = h) :
    ∀ j, ∀ h ∈ Ga, IsDivisibleByPrimePow p (m₀ + j) ((h : AA) - 1) →
      ∃ r ∈ Ga, IsDivisibleByPrimePow p m₀ ((r : AA) - 1) ∧ r ^ (p ^ j) = h
  | 0 => fun h hh h1 => ⟨h, hh, by simpa using h1, by simp⟩
  | j + 1 => fun h hh h1 => by
    obtain ⟨g, hg, hg1, hgp⟩ := hr (m₀ + j) (by omega) h hh (by rw [← add_assoc] at h1; exact h1)
    obtain ⟨r, hr', hr1, hrp⟩ := roots_iter Ga hr j g hg hg1
    exact ⟨r, hr', hr1, by rw [pow_succ, pow_mul, hrp, hgp]⟩

end PadicRootLimit
end Hzk
end G
end PadicSections
