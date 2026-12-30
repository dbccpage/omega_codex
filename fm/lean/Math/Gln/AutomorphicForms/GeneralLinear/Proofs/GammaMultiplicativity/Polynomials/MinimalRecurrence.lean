import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.ExponentRemoval

open Polynomial
open GeneralLinearForms.RecurrencesAndSeparation GeneralLinearForms.GammaMultiplicativity

namespace GeneralLinearForms.Proofs₂.MinimalShiftPolynomial

theorem shiftAction_eq_sum_range (P : ℂ[X]) (a : ℕ → ℂ) (j : ℕ) : auxiliaryTransform P a j = ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * a (j + i) := by
  unfold auxiliaryTransform
  exact Polynomial.sum_over_range _ (fun i => by simp)

theorem shf_C_eq_mul (c : ℂ) (a : ℕ → ℂ) (j : ℕ) : auxiliaryTransform (C c) a j = c * a j := by
  unfold auxiliaryTransform
  rw [Polynomial.sum_C_index (by simp)]
  simp

theorem shf_mul_X (P : ℂ[X]) (hP : P ≠ 0) (a : ℕ → ℂ) (j : ℕ) : auxiliaryTransform (P * X) a j = auxiliaryTransform P a (j + 1) := by
  rw [shiftAction_eq_sum_range, shiftAction_eq_sum_range, natDegree_mul_X hP, Finset.sum_range_succ']
  simp only [coeff_mul_X, mul_coeff_zero, coeff_X_zero, mul_zero, zero_mul, add_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 2
  ring

theorem main : MinimalEventualRecurrence := by
  intro ι a
  have key : ∀ (n : ℕ) (p : ℂ[X]), p.natDegree = n → p ≠ 0 → (∀ i, ∃ k₀, ∀ j ≥ k₀, auxiliaryTransform p (a i) j = 0) → (∀ i, ∃ k₀, ∀ j ≥ k₀, a i j = 0) ∨
      ∃ (P : ℂ[X]) (ρ : ℂ), ρ ≠ 0 ∧ (∀ i, ∃ k₀, ∀ j ≥ k₀, auxiliaryTransform (P * (X - C ρ)) (a i) j = 0) ∧ ¬ ∀ i, ∃ k₀, ∀ j ≥ k₀, auxiliaryTransform P (a i) j = 0 := by
    intro n
    induction n with
    | zero =>
      intro p hd hp hev
      left
      rw [eq_C_of_natDegree_eq_zero hd] at hev hp
      have hc : p.coeff 0 ≠ 0 := fun h => hp (by rw [h, C_0])
      intro i
      obtain ⟨k₀, hk⟩ := hev i
      refine ⟨k₀, fun j hj => ?_⟩
      have := hk j hj
      rw [shf_C_eq_mul] at this
      exact (mul_eq_zero.mp this).resolve_left hc
    | succ n ih =>
      intro p hd hp hev
      have hdeg : p.degree ≠ 0 := by
        rw [degree_eq_natDegree hp, hd]; exact_mod_cast Nat.succ_ne_zero n
      obtain ⟨ρ, hρ⟩ := IsAlgClosed.exists_root p hdeg
      obtain ⟨P, hP⟩ := dvd_iff_isRoot.mpr hρ
      have hP0 : P ≠ 0 := fun h => hp (by rw [hP, h, mul_zero])
      have hdP : P.natDegree = n := by
        have := congrArg natDegree hP
        rw [natDegree_mul (X_sub_C_ne_zero ρ) hP0, natDegree_X_sub_C, hd] at this
        omega
      have hP' : p = P * (X - C ρ) := by rw [hP, mul_comm]
      by_cases h0 : ρ = 0
      · apply ih P hdP hP0
        intro i
        obtain ⟨k₀, hk⟩ := hev i
        refine ⟨k₀ + 1, fun j hj => ?_⟩
        have := hk (j - 1) (by omega)
        rw [hP', h0, C_0, sub_zero, shf_mul_X P hP0] at this
        rwa [Nat.sub_add_cancel (by omega)] at this
      · by_cases hE : ∀ i, ∃ k₀, ∀ j ≥ k₀, auxiliaryTransform P (a i) j = 0
        · exact ih P hdP hP0 hE
        · right
          exact ⟨P, ρ, h0, by rw [← hP']; exact hev, hE⟩
  intro p hp hev
  exact key _ p rfl hp hev

end GeneralLinearForms.Proofs₂.MinimalShiftPolynomial
