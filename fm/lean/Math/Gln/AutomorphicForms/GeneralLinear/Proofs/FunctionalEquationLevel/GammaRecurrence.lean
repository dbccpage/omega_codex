import Gln.AutomorphicForms.GeneralLinear.StandardFunctionalEquation.Statement

open Complex

namespace GeneralLinearForms.Proofs₂.LevelGammaRecurrence
open GeneralLinearForms.ArchimedeanWhittaker

theorem inv_gammaReal_add_two_mul (s : ℂ) : (Gammaℝ (s + 2))⁻¹ * s = (2 * Real.pi : ℂ) * (Gammaℝ s)⁻¹ := by
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  by_cases hs : s = 0
  · subst hs
    have : Gammaℝ 0 = 0 := by simp [Gammaℝ_def]
    simp [this]
  · rw [Gammaℝ_add_two hs]
    by_cases hg : Gammaℝ s = 0
    · simp [hg]
    · field_simp

theorem core (z w : ℂ) (hw : w = 0 ∨ w = 1) :
    (Gammaℝ (1 - (z + 2) + w))⁻¹ * (Gammaℝ (z + w))⁻¹ =
      -(z * (z + 1)) / (2 * Real.pi) ^ 2 * ((Gammaℝ (1 - z + w))⁻¹ * (Gammaℝ (z + 2 + w))⁻¹) := by
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by
    have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    simpa using this
  have e1 := inv_gammaReal_add_two_mul (z + w)
  have e2 := inv_gammaReal_add_two_mul (1 - (z + 2) + w)
  rw [show 1 - (z + 2) + w + 2 = 1 - z + w by ring] at e2
  rw [show z + w + 2 = z + 2 + w by ring] at e1
  have h : ((2 * Real.pi : ℂ) * (Gammaℝ (1 - (z + 2) + w))⁻¹) * ((2 * Real.pi : ℂ) * (Gammaℝ (z + w))⁻¹)
      = -(z * (z + 1)) * ((Gammaℝ (1 - z + w))⁻¹ * (Gammaℝ (z + 2 + w))⁻¹) := by
    rw [← e1, ← e2]
    rcases hw with rfl | rfl <;> ring
  field_simp
  linear_combination h

theorem dd1 : dd ℝ = 1 := by simp [dd]

theorem weightAux (i : ℤ) : wt ℝ (-i) = wt ℝ i ∧ ((wt ℝ i : ℂ) = 0 ∨ (wt ℝ i : ℂ) = 1) := by
  simp only [wt, dd1, if_true]
  rcases Int.emod_two_eq_zero_or_one i with h | h
  · have h' : (-i) % 2 = 0 := by omega
    simp [h, h']
  · have h' : (-i) % 2 = 1 := by omega
    simp [h, h']

theorem main : GeneralLinearForms.FunctionalEquationLevel.St_rec := by
  intro L s
  unfold GaussianGammaProductRight GaussianGammaProductLeft
  rw [← Multiset.prod_map_mul, ← Multiset.prod_map_mul, ← Multiset.prod_map_mul]
  congr 1
  refine Multiset.map_congr rfl fun x _ => ?_
  obtain ⟨h1, h2⟩ := weightAux x.1
  simp only [iR, iL, dd1, if_true, h1]
  have c := core (s + x.2) (wt ℝ x.1) h2
  rw [show s + 2 + x.2 = s + x.2 + 2 by ring]
  linear_combination (exp ((s + x.2 + 2) ^ 2) * exp ((s + x.2) ^ 2) * I ^ (-(wt ℝ x.1 : ℤ))) * c

end GeneralLinearForms.Proofs₂.LevelGammaRecurrence
