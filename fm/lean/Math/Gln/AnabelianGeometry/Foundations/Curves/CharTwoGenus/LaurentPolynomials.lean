import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CharTwoGenus.DenominatorRoot

noncomputable section

namespace PadicSections
namespace G

open Polynomial PadicSections.B

variable {K Y : Type} [Field K] [Field Y] [Algebra K Y]

theorem laurent_of_integralWhereUnit_step [IsAlgClosed K] (hF : IsFunField K Y) {z : Y} (hz : Transcendental K z) :
    ∀ n : ℕ, ∀ u : Y, IsIntegralWhereUnit K z u → ∀ p q : K[X], q.natDegree ≤ n → aeval z q ≠ 0 →
      u * aeval z q = aeval z p → ∃ (N : ℕ) (r : K[X]), z ^ N * u = aeval z r := by
  intro n
  induction n with
  | zero =>
    intro u _ p q hq hq0 he
    have hqc := eq_C_of_natDegree_eq_zero (Nat.le_zero.1 hq)
    rw [hqc, aeval_C] at hq0 he
    have hc : q.coeff 0 ≠ 0 := by intro h; rw [h, map_zero] at hq0; exact hq0 rfl
    refine ⟨0, C (q.coeff 0)⁻¹ * p, ?_⟩
    rw [map_mul, aeval_C, ← he, pow_zero, one_mul, ← mul_assoc, mul_comm _ u, mul_assoc,
      ← map_mul, inv_mul_cancel₀ hc, map_one, mul_one]
  | succ m ih =>
    intro u hu p q hq hq0 he
    by_cases hd : q.natDegree = 0
    · have hqc := eq_C_of_natDegree_eq_zero hd
      rw [hqc, aeval_C] at hq0 he
      have hc : q.coeff 0 ≠ 0 := by intro h; rw [h, map_zero] at hq0; exact hq0 rfl
      refine ⟨0, C (q.coeff 0)⁻¹ * p, ?_⟩
      rw [map_mul, aeval_C, ← he, pow_zero, one_mul, ← mul_assoc, mul_comm _ u, mul_assoc,
        ← map_mul, inv_mul_cancel₀ hc, map_one, mul_one]
    have hdeg : q.degree ≠ 0 := by
      intro h; apply hd; exact natDegree_eq_of_degree_eq_some h
    obtain ⟨α, hα⟩ := IsAlgClosed.exists_root q hdeg
    have hq' : q = (X - C α) * (q /ₘ (X - C α)) := (mul_divByMonic_eq_iff_isRoot.2 hα).symm
    have hdivByMonicNeZero : q /ₘ (X - C α) ≠ 0 := by
      intro h; rw [h, mul_zero] at hq'; rw [hq', map_zero] at hq0; exact hq0 rfl
    have hdq : (q /ₘ (X - C α)).natDegree ≤ m := by
      have := natDegree_mul (X_sub_C_ne_zero α) hdivByMonicNeZero
      rw [← hq', natDegree_X_sub_C] at this
      omega
    have hxa : aeval z (X - C α) = z - algebraMap K Y α := by simp
    have hq0' := hq0
    rw [hq', map_mul (aeval z), hxa] at hq0'
    have hza : z - algebraMap K Y α ≠ 0 := left_ne_zero_of_mul hq0'
    have hq1z : aeval z (q /ₘ (X - C α)) ≠ 0 := right_ne_zero_of_mul hq0'
    by_cases hα0 : α = 0
    · subst hα0
      have hu' : IsIntegralWhereUnit K z (z * u) := fun V h1 h2 => V.1.mul_mem _ _ h1 (hu V h1 h2)
      have he' : (z * u) * aeval z (q /ₘ (X - C 0)) = aeval z p := by
        have hqz : aeval z q = z * aeval z (q /ₘ (X - C 0)) := by
          conv_lhs => rw [hq']
          rw [map_mul (aeval z), hxa, map_zero, sub_zero]
        rw [← he, hqz]; ring
      obtain ⟨N, r, hr⟩ := ih (z * u) hu' p _ hdq hq1z he'
      exact ⟨N + 1, r, by rw [← hr]; ring⟩
    · by_cases hpα : p.IsRoot α
      · have hp' : p = (X - C α) * (p /ₘ (X - C α)) := (mul_divByMonic_eq_iff_isRoot.2 hpα).symm
        have he' : u * aeval z (q /ₘ (X - C α)) = aeval z (p /ₘ (X - C α)) := by
          have h2 := he
          rw [hq', hp', map_mul (aeval z), map_mul (aeval z), hxa] at h2
          apply mul_left_cancel₀ hza
          rw [← h2]; ring
        exact ih u hu _ _ hdq hq1z he'
      · exact (false_of_isRoot_denom_not_isRoot_num hF hz hu hα0 hα hpα he).elim

theorem laurent_of_integralWhereUnit [IsAlgClosed K] (hF : IsFunField K Y) {z : Y} (hz : Transcendental K z)
    {u : Y} (hu : IsIntegralWhereUnit K z u) (hmem : u ∈ IntermediateField.adjoin K ({z} : Set Y)) :
    ∃ (N : ℕ) (r : K[X]), z ^ N * u = aeval z r := by
  obtain ⟨p, q, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff K u).1 hmem
  by_cases hq : aeval z q = 0
  · exact ⟨0, 0, by rw [hq, div_zero, mul_zero, map_zero]⟩
  · exact laurent_of_integralWhereUnit_step hF hz q.natDegree _ hu p q le_rfl hq (div_mul_cancel₀ _ hq)

end G
end PadicSections
