import Gln.AutomorphicForms.GeneralLinear.RecurrencesAndSeparation.WhittakerRecurrences

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

namespace GeneralLinearForms.Proofs₂.MinimalRecurrence
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.RecurrencesAndSeparation

theorem shf_add_polynomial (P Q : ℂ[X]) (a : ℕ → ℂ) (j : ℕ) : auxiliaryTransform (P + Q) a j = auxiliaryTransform P a j + auxiliaryTransform Q a j :=
  Polynomial.sum_add_index P Q _ (by intro; simp) (by intros; ring)
theorem shf_monomial (n : ℕ) (c : ℂ) (a : ℕ → ℂ) (j : ℕ) : auxiliaryTransform (monomial n c) a j = c * a (j + n) :=
  Polynomial.sum_monomial_index c _ (by simp)
theorem shf_mul_X_pow_eq_shf_add (P : ℂ[X]) (m : ℕ) (a : ℕ → ℂ) (j : ℕ) : auxiliaryTransform (P * X ^ m) a j = auxiliaryTransform P a (j + m) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [add_mul, shf_add_polynomial, shf_add_polynomial, hp, hq]
  | monomial n c => rw [Polynomial.monomial_mul_X_pow, shf_monomial, shf_monomial]; congr 2; omega

theorem main : RecurrencesAndSeparation.St_min := by
  intro ι a L₀ hL₀ h₀
  have ex : ∃ d : ℕ, ∃ L : ℂ[X], L ≠ 0 ∧ L.natDegree = d ∧ ∀ i j, auxiliaryTransform L (a i) j = 0 := ⟨_, L₀, hL₀, rfl, h₀⟩
  obtain ⟨L, hL, hd, hrec⟩ := Nat.find_spec ex
  refine ⟨L, hL, hrec, fun α hα => ?_⟩
  obtain ⟨P, hP⟩ := Polynomial.dvd_iff_isRoot.2 hα
  have P0 : P ≠ 0 := fun e => hL (by rw [hP, e, mul_zero])
  have deg : P.natDegree < Nat.find ex := by
    rw [← hd, hP, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero α) P0, Polynomial.natDegree_X_sub_C]; omega
  have := Nat.find_min ex deg
  push Not at this
  obtain ⟨i, j, hij⟩ := this P P0 rfl
  refine ⟨P * X ^ j, fun i' j' => ?_, i, ?_⟩
  · have : P * X ^ j * (X - C α) = L * X ^ j := by rw [hP]; ring
    rw [this, shf_mul_X_pow_eq_shf_add]; exact hrec _ _
  · rw [shf_mul_X_pow_eq_shf_add, zero_add]; exact hij

end GeneralLinearForms.Proofs₂.MinimalRecurrence
