import Gln.AutomorphicForms.GeneralLinear.IwahoriForms.MultisetFromDifferences

open Complex
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Proofs₂.IwahoriFixedVectors₃
open GeneralLinearForms.IwahoriForms GeneralLinearForms.SatakeSystemBackground

theorem low (s : Multiset ℂ) : (0 : ℂ) ∉ s → ∃ ε : ℝ, 0 < ε ∧ ∀ w ∈ s, ε ≤ ‖w‖ := by
  induction s using Multiset.induction_on with
  | empty => intro _; exact ⟨1, one_pos, by simp⟩
  | cons a s ih =>
    intro h
    rw [Multiset.mem_cons, not_or] at h
    obtain ⟨ε, h0, h1⟩ := ih h.2
    have ha : 0 < ‖a‖ := norm_pos_iff.2 (Ne.symm h.1)
    refine ⟨min ε ‖a‖, lt_min h0 ha, fun w hw => ?_⟩
    rcases Multiset.mem_cons.1 hw with rfl | hw
    · exact min_le_right _ _
    · exact le_trans (min_le_left _ _) (h1 w hw)

theorem main : St_fix := by
  intro Q α β hQ hα hβ H
  have hQ0 : (Q : ℂ) ≠ 0 := by exact_mod_cast (by linarith : Q ≠ 0)
  have step : ∀ (N : ℕ) (z : ℂ), z ≠ 0 → (α.count z : ℤ) - β.count z = α.count (z / (Q : ℂ) ^ N) - β.count (z / (Q : ℂ) ^ N) := by
    intro N
    induction N with
    | zero => intro z _; simp
    | succ N ih =>
      intro z hz
      have h1 := ih z hz
      have h2 := H (z / (Q : ℂ) ^ N) (div_ne_zero hz (pow_ne_zero _ hQ0))
      rw [div_div, ← pow_succ] at h2
      linarith
  ext z
  by_cases hz : z = 0
  · rw [hz, Multiset.count_eq_zero_of_notMem hα, Multiset.count_eq_zero_of_notMem hβ]
  obtain ⟨ε, h0, h1⟩ := low (α + β) (by rw [Multiset.mem_add]; tauto)
  have nz : 0 < ‖z‖ := norm_pos_iff.2 hz
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos h0 nz) (by rw [inv_lt_one₀ (by linarith)]; exact hQ : Q⁻¹ < 1)
  have hsm : ‖z / (Q : ℂ) ^ N‖ < ε := by
    rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by linarith), div_eq_mul_inv, ← inv_pow]
    rw [lt_div_iff₀ nz] at hN
    linarith
  have n1 : z / (Q : ℂ) ^ N ∉ α := fun h => absurd (h1 _ (Multiset.mem_add.2 (Or.inl h))) (not_le.2 hsm)
  have n2 : z / (Q : ℂ) ^ N ∉ β := fun h => absurd (h1 _ (Multiset.mem_add.2 (Or.inr h))) (not_le.2 hsm)
  have := step N z hz
  rw [Multiset.count_eq_zero_of_notMem n1, Multiset.count_eq_zero_of_notMem n2] at this
  have h3 : (α.count z : ℤ) = β.count z := by simpa [sub_eq_zero] using this
  exact_mod_cast h3

end GeneralLinearForms.Proofs₂.IwahoriFixedVectors₃
