import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Examples.Statement

namespace AbsoluteGrothendieck.ResiduesAndForms.C.NondegenerateWitnesses

theorem existsProperSubringData_bot_aux : (⊥ : Subring ℚ_[2]) ≠ ⊤ := by
  intro h
  have hm : (2⁻¹ : ℚ_[2]) ∈ (⊥ : Subring ℚ_[2]) := h ▸ Subring.mem_top _
  obtain ⟨n, hn⟩ := Subring.mem_bot.1 hm
  have h1 : ‖((n : ℤ) : ℚ_[2])‖ ≤ 1 := Padic.norm_int_le_one n
  rw [hn, norm_inv] at h1
  have h2 : ‖(2 : ℚ_[2])‖ = 2⁻¹ := by
    have := Padic.norm_p (p := 2)
    simpa using this
  rw [h2] at h1
  norm_num at h1

theorem existsProperSubringData_thm :
    ∃ (S : Type) (_ : NormedCommRing S) (_ : IsUltrametricDist S) (A : Subring S) (π : S)
      (N : ℕ) (b : ℕ → S),
      0 < ‖π‖ ∧ ‖π‖ ≤ 1 ∧ (∀ i < N, b i ∈ A) ∧
      (∀ i < N, ‖π‖ ^ i * ‖b i‖ ≤ ‖∑ i ∈ Finset.range N, π ^ i * b i‖) ∧
      ‖π‖ < 1 ∧ 2 ≤ N ∧ A ≠ ⊤ ∧ ∀ i < N, b i ≠ 0 := by
  have h2 : ‖(2 : ℚ_[2])‖ = 2⁻¹ := by
    have := Padic.norm_p (p := 2)
    simpa using this
  have hsum : ∑ i ∈ Finset.range 2, (2 : ℚ_[2]) ^ i * (if i = 0 then -1 else 1) = 1 := by
    simp [Finset.sum_range_succ]; norm_num
  refine ⟨ℚ_[2], inferInstance, inferInstance, ⊥, 2, 2, fun i => if i = 0 then -1 else 1,
    ?_, ?_, ?_, ?_, ?_, le_rfl, existsProperSubringData_bot_aux, ?_⟩
  · rw [h2]; norm_num
  · rw [h2]; norm_num
  · intro i _
    dsimp only
    split_ifs
    · exact Subring.neg_mem _ (Subring.one_mem _)
    · exact Subring.one_mem _
  · intro i hi
    rw [hsum, norm_one, h2]
    interval_cases i <;> norm_num
  · rw [h2]; norm_num
  · intro i _
    dsimp only
    split_ifs <;> norm_num

example : existsProperSubringData := @existsProperSubringData_thm

end AbsoluteGrothendieck.ResiduesAndForms.C.NondegenerateWitnesses
