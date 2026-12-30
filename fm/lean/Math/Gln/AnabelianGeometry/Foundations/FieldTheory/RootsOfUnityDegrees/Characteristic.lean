import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.ProLReconstruction.AbsoluteGaloisGroup

noncomputable section

namespace PadicSections
namespace G

open HE in
theorem natCast_prime_eq_zero {K : Type} [Field K] (p l : ℕ) [CharP (Cl K) p] (D : Datum K)
    (hR : DensityEvaluationRootConditions p l D) : (p : D.Om) = 0 := by
  by_contra h
  obtain ⟨hDen, -, hEv, -, -⟩ := hR
  obtain ⟨-, hcov, -, -, hAA⟩ := hEv
  obtain ⟨j, hj⟩ := hcov (p : D.Om)⁻¹
  obtain ⟨S, hS, hP⟩ := hAA j
  obtain ⟨-, -, hD⟩ := hDen
  obtain ⟨u, hu, hbu, -⟩ := hD ⊤ (by simp) inferInstance 1 S hS
  obtain ⟨h1, hadd, -, -, -⟩ := hP u hu hbu
  have h0 : D.ev j u 0 = 0 := by
    have := (hadd 0 (zero_mem _) 0 (zero_mem _)).1
    rw [add_zero] at this
    simpa using this
  have hnat : ∀ n : ℕ, D.ev j u (n : D.Om) = n := by
    intro n
    induction n with
    | zero => simpa using h0
    | succ n ih =>
      have := (hadd n (natCast_mem _ n) 1 (one_mem _)).1
      push_cast
      rw [this, ih, h1]
  have := (hadd p (natCast_mem _ p) _ hj).2
  rw [mul_inv_cancel₀ h, h1, hnat, CharP.cast_eq_zero, zero_mul] at this
  exact one_ne_zero this

end G
end PadicSections

end
