import Gln.AutomorphicForms.GeneralLinear.ArchimedeanParameters.Poles

open Filter Complex
open scoped Topology

namespace GeneralLinearForms.Proofs₂.InductivePolynomialMajorant
open GeneralLinearForms.ArchimedeanParameters

theorem main : PoleIndependentOfEntireQuotient := by
  intro Z s₁ p σ D E hP hD hE h hDt
  obtain ⟨σ₀, D₀, E₀, hD₀, hE₀, h₀, hne, hle⟩ := hP
  have key : (fun s => E₀ s * D s) = fun s => E s * D₀ s := by
    have a1 : AnalyticOnNhd ℂ (fun s => E₀ s * D s) Set.univ := fun z _ => (hE₀.mul hD).analyticAt z
    have a2 : AnalyticOnNhd ℂ (fun s => E s * D₀ s) Set.univ := fun z _ => (hE.mul hD₀).analyticAt z
    refine a1.eq_of_eventuallyEq a2 (z₀ := ((max σ σ₀ + 1 : ℝ) : ℂ)) ?_
    have ho : IsOpen {s : ℂ | max σ σ₀ < s.re} := isOpen_lt continuous_const Complex.continuous_re
    have hm : ((max σ σ₀ + 1 : ℝ) : ℂ) ∈ {s : ℂ | max σ σ₀ < s.re} := by
      simp only [Set.mem_setOf_eq, Complex.ofReal_re]; linarith
    filter_upwards [ho.mem_nhds hm] with s hs
    have h1 : σ < s.re := lt_of_le_of_lt (le_max_left _ _) hs
    have h2 : σ₀ < s.re := lt_of_le_of_lt (le_max_right _ _) hs
    rw [← h₀ s h2, ← h s h1]; ring
  have o1 : analyticOrderAt (fun s => E₀ s * D s) s₁ = analyticOrderAt E₀ s₁ + analyticOrderAt D s₁ :=
    analyticOrderAt_mul (hE₀.analyticAt s₁) (hD.analyticAt s₁)
  have o2 : analyticOrderAt (fun s => E s * D₀ s) s₁ = analyticOrderAt E s₁ + analyticOrderAt D₀ s₁ :=
    analyticOrderAt_mul (hE.analyticAt s₁) (hD₀.analyticAt s₁)
  rw [key, o2] at o1
  generalize analyticOrderAt E s₁ = e at *
  generalize analyticOrderAt D₀ s₁ = d₀ at *
  generalize analyticOrderAt E₀ s₁ = e₀ at *
  generalize analyticOrderAt D s₁ = d at *
  lift e₀ to ℕ using hne
  lift d to ℕ using hDt
  have he : e ≠ ⊤ := by
    intro t; rw [t, top_add] at o1; exact ENat.coe_ne_top _ (by rw [← Nat.cast_add] at o1; exact o1.symm)
  have hd : d₀ ≠ ⊤ := by
    intro t; rw [t, add_top] at o1; exact ENat.coe_ne_top _ (by rw [← Nat.cast_add] at o1; exact o1.symm)
  lift e to ℕ using he
  lift d₀ to ℕ using hd
  refine ⟨ENat.coe_ne_top _, ?_⟩
  norm_cast at *
  omega

end GeneralLinearForms.Proofs₂.InductivePolynomialMajorant
