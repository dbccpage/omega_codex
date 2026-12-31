import Gln.AutomorphicForms.GeneralLinear.Proofs.DeepCharacters.EvenCharacter

open Complex
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.DeepCharacterExistence

theorem coprime_of {M j i : ℕ} (n : ℤ) (hM : 2 ≤ M) (hj : 2 ≤ j)
    (hn : 2 * Real.pi * I / M = (((M ^ (j - 1) : ℕ) : ℤ) : ℂ) * (2 * Real.pi * I * (i / ((M ^ j : ℕ) : ℂ)))
      + n * (2 * Real.pi * I)) : IsCoprime (i : ℤ) (M : ℤ) := by
  have hM0 : (M : ℂ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
  have hpi : (2 * Real.pi * I : ℂ) ≠ 0 := two_pi_I_ne_zero
  have hMj : ((M ^ j : ℕ) : ℂ) = (M : ℂ) ^ (j - 1) * M := by
    push_cast
    rw [← pow_succ]
    congr 1
    omega
  rw [hMj] at hn
  push_cast at hn
  have hA : (M : ℂ) ^ (j - 1) ≠ 0 := pow_ne_zero _ hM0
  field_simp at hn
  have key : ((1 : ℤ) : ℂ) = ((i + n * M : ℤ) : ℂ) := by
    push_cast
    linear_combination hn
  have key' : (1 : ℤ) = i + n * M := by exact_mod_cast key
  exact ⟨1, n, by linear_combination -key'⟩

end GeneralLinearForms.Proofs₂.DeepCharacterExistence
