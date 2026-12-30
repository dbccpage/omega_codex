import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.ClassicalNewforms.ParameterSteps

open Filter
open Automorphic (IsChar)
open scoped Classical

noncomputable section
namespace GeneralLinearForms.ClassicalNewforms

theorem Base.exists_data (B : Base) {d : ℕ} {φ : B.Z → ℂ} (h : IsChar d φ) : ∃ β μ a ε, B.Data φ β μ a ε := by
  obtain ⟨β, μ, ε, a, h1, h2, h3⟩ := B.cond d φ h
  have hβ : ∀ p : Nat.Primes, (fun n : ℕ => if hn : n.Prime then β ⟨n, hn⟩ else 0) p = β p := fun p => dif_pos p.2
  have ha : ∀ p : Nat.Primes, (fun n : ℕ => if hn : n.Prime then a ⟨n, hn⟩ else 0) p = a p := fun p => dif_pos p.2
  refine ⟨fun n => if hn : n.Prime then β ⟨n, hn⟩ else 0, μ, fun n => if hn : n.Prime then a ⟨n, hn⟩ else 0, ε, ?_, ?_, h2, fun p => ?_⟩
  · simp only [ha]
    exact a.support.eventually_cofinite_notMem.mono fun p hp => Finsupp.notMem_support_iff.1 hp
  · simp only [ha, hβ]
    rw [finprod_eq_prod_of_mulSupport_subset (s := a.support)]
    · exact h1
    · intro p hp
      by_contra hq
      exact hp (by simp [Finsupp.notMem_support_iff.1 (by simpa using hq)])
  · simp only [ha, hβ]
    exact h3 p

end GeneralLinearForms.ClassicalNewforms
