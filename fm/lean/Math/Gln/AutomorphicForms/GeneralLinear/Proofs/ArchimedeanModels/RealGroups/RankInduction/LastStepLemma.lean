import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.RecursiveContinuation

namespace GeneralLinearForms.Proofs₂.RankInductionLastStep
open GeneralLinearForms.ArchimedeanModels

theorem main : St_last := by
  intro T δ σ₀ k k' i s hδ hT h
  have key : ∀ (m : ℕ) (i : ℤ) (s : ℂ), σ₀ - s.re < m * δ → T i s →
      ∃ i₀ s₀, T i₀ s₀ ∧ ¬ T (i₀ + k) (s₀ + δ) ∧ ¬ T (i₀ + k') (s₀ + δ) := by
    intro m
    induction m with
    | zero =>
      intro i s hm h
      exact absurd h (hT i s (by simpa using hm))
    | succ m ih =>
      intro i s hm h
      have hre : σ₀ - (s + (δ : ℂ)).re < m * δ := by
        have : (s + (δ : ℂ)).re = s.re + δ := by simp
        rw [this]; push_cast at hm; linarith
      by_cases h1 : T (i + k) (s + δ)
      · exact ih _ _ hre h1
      · by_cases h2 : T (i + k') (s + δ)
        · exact ih _ _ hre h2
        · exact ⟨i, s, h, h1, h2⟩
  obtain ⟨m, hm⟩ := exists_nat_gt ((σ₀ - s.re) / δ)
  exact key m i s (by rwa [div_lt_iff₀ hδ] at hm) h

end GeneralLinearForms.Proofs₂.RankInductionLastStep
