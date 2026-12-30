import Gln.AutomorphicForms.GeneralLinear.Proofs.HeckeCharacterExistence.ModulusOneCase

open NumberField NumberField.InfinitePlace NumberField.Units NumberField.Units.dirichletUnitTheorem Complex
open scoped ComplexConjugate Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.InfiniteOrderArchimedeanCharacter

theorem main : GeneralLinearForms.Hk.CharacterTrivialOnUnitsInfiniteOrder := by
  intro K _ _ β hβ hnu
  by_cases hA : ∑ w : InfinitePlace K, (mult w : ℝ) * Real.log (w β) ≠ 0
  · set c : ℝ := (∑ w : InfinitePlace K, (mult w : ℝ) * Real.log (w β))⁻¹
    refine ⟨0, fun ι => (fun _ : InfinitePlace K => c) (mk ι), fun u => ?_, ?_⟩
    · rw [ac0 (fun _ : InfinitePlace K => c)]
      have h : ∑ w : InfinitePlace K, (fun _ : InfinitePlace K => c) w * (mult w : ℝ) * Real.log (w ((u : 𝓞 K) : K)) = 0 := by
        simp_rw [mul_assoc]
        rw [← Finset.mul_sum]
        have := sum_mult_mul_log u
        rw [show ∑ w : InfinitePlace K, (mult w : ℝ) * Real.log (w ((u : 𝓞 K) : K)) = 0 from this, mul_zero]
      rw [h]
      simp
    · rw [ac0 (fun _ : InfinitePlace K => c)]
      have h : ∑ w : InfinitePlace K, (fun _ : InfinitePlace K => c) w * (mult w : ℝ) * Real.log (w β) = 1 := by
        simp_rw [mul_assoc]
        rw [← Finset.mul_sum]
        exact inv_mul_cancel₀ hA
      rw [h]
      exact not_fin_one
  push Not at hA
  by_cases hB : ∃ i, Irrational ((B : Module.Basis _ ℝ (logSpace K)).repr (G β) i)
  · obtain ⟨i, hi⟩ := hB
    set l : logSpace K →ₗ[ℝ] ℝ := (2 * Real.pi) • (B : Module.Basis _ ℝ (logSpace K)).coord i
    refine ⟨0, fun ι => aL l (mk ι), fun u => ?_, ?_⟩
    · rw [ac0, lam]
      obtain ⟨z, hz⟩ := B_int u i
      have : l (G ((u : 𝓞 K) : K)) = 2 * Real.pi * z := by
        simp only [l, LinearMap.smul_apply, Module.Basis.coord_apply, smul_eq_mul]
        rw [hz]
      rw [this]
      push_cast
      rw [show 2 * (Real.pi : ℂ) * (z : ℂ) * I = z * (2 * Real.pi * I) by ring]
      exact Complex.exp_int_mul_two_pi_mul_I z
    · rw [ac0, lam]
      simp only [l, LinearMap.smul_apply, Module.Basis.coord_apply, smul_eq_mul]
      exact not_fin_irr _ hi
  · push Not at hB
    have hq : ∀ i, ∃ q : ℚ, (q : ℝ) = (B : Module.Basis _ ℝ (logSpace K)).repr (G β) i := by
      intro i
      have h := hB i
      unfold Irrational at h
      push Not at h
      obtain ⟨q, hq⟩ := h
      exact ⟨q, hq⟩
    obtain ⟨N, u, hN, hG0, hn1⟩ := flat β hβ hA hq
    exact flat_char β hβ hnu N u hN hG0 hn1

end GeneralLinearForms.Proofs₂.InfiniteOrderArchimedeanCharacter
