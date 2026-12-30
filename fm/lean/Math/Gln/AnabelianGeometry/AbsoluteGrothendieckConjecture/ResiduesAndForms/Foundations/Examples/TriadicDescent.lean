import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Examples.Statement

namespace AbsoluteGrothendieck.ResiduesAndForms.C.NondegenerateWitnesses

def coordSwapRingEquiv : (Fin 2 → ℚ_[3]) ≃+* (Fin 2 → ℚ_[3]) where
  toFun x := fun i => x (Equiv.swap 0 1 i)
  invFun x := fun i => x (Equiv.swap 0 1 i)
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

def diagonalSubring : Subring (Fin 2 → ℚ_[3]) where
  carrier := {x | x 0 = x 1}
  mul_mem' {a b} ha hb := by
    have ha' : a 0 = a 1 := ha
    have hb' : b 0 = b 1 := hb
    show a 0 * b 0 = a 1 * b 1
    rw [ha', hb']
  one_mem' := rfl
  add_mem' {a b} ha hb := by
    have ha' : a 0 = a 1 := ha
    have hb' : b 0 = b 1 := hb
    show a 0 + b 0 = a 1 + b 1
    rw [ha', hb']
  zero_mem' := rfl
  neg_mem' {a} ha := by
    have ha' : a 0 = a 1 := ha
    show -a 0 = -a 1
    rw [ha']

noncomputable def coordMean : (Fin 2 → ℚ_[3]) →+ (Fin 2 → ℚ_[3]) where
  toFun x := fun _ => (x 0 + x 1) / 2
  map_zero' := by funext i; simp
  map_add' x y := by funext i; simp only [Pi.add_apply]; ring

theorem existsSwapDescentData_two : ‖(2 : ℚ_[3])‖ = 1 := by
  have h : ‖((2 : ℕ) : ℚ_[3])‖ = 1 := Padic.norm_natCast_eq_one_iff.mpr (by norm_num)
  simpa using h

theorem existsSwapDescentData_three : ‖(3 : ℚ_[3])‖ = 3⁻¹ := by
  have h := Padic.norm_p (p := 3)
  simpa using h

theorem coordSwapRingEquiv_norm (x : Fin 2 → ℚ_[3]) : ‖coordSwapRingEquiv x‖ = ‖x‖ := by
  apply le_antisymm
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg x)).2 fun i => ?_
    exact norm_le_pi_norm x _
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
    have h : x i = coordSwapRingEquiv x (Equiv.swap 0 1 i) := by
      show x i = x (Equiv.swap 0 1 (Equiv.swap 0 1 i))
      simp
    rw [h]
    exact norm_le_pi_norm _ _

theorem existsSwapDescentData_thm :
    ∃ (M : Type) (_ : NormedRing M) (_ : NormOneClass M) (_ : IsUltrametricDist M)
      (_ : CompleteSpace M) (γ : M ≃+* M) (Mm : Subring M) (R : M →+ M) (C₂ C₃ β : ℝ) (U : M),
      (∀ x, ‖γ x‖ = ‖x‖) ∧ IsClosed (Mm : Set M) ∧
      (∀ x, R x ∈ Mm) ∧ (∀ x, ‖R x‖ ≤ C₂ * ‖x‖) ∧
      (∀ x, ∃ V, x - R x = V - γ V ∧ ‖V‖ ≤ C₂ * C₃ * ‖x‖) ∧
      1 ≤ C₂ ∧ 1 ≤ C₃ ∧ 0 ≤ β ∧ C₂ ^ 2 * C₃ ^ 2 * β < 1 ∧ ‖U - 1‖ ≤ β ∧
      U ∉ Mm ∧ ∃ x, γ x ≠ x := by
  have hU : (fun i : Fin 2 => if i = 0 then (1 : ℚ_[3]) else 4) 0 ≠
      (fun i : Fin 2 => if i = 0 then (1 : ℚ_[3]) else 4) 1 := by
    simp only [Fin.isValue, if_true, one_ne_zero, if_false]
    norm_num
  refine ⟨Fin 2 → ℚ_[3], inferInstance, inferInstance, inferInstance, inferInstance,
    coordSwapRingEquiv, diagonalSubring, coordMean, 1, 1, 3⁻¹,
    fun i => if i = 0 then 1 else 4, coordSwapRingEquiv_norm, ?_, fun x => rfl, ?_, ?_, le_rfl, le_rfl,
    by norm_num, by norm_num, ?_, hU, ⟨fun i => if i = 0 then 1 else 4, ?_⟩⟩
  · exact isClosed_eq (continuous_apply 0) (continuous_apply 1)
  · intro x
    rw [one_mul]
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg x)).2 fun i => ?_
    show ‖(x 0 + x 1) / 2‖ ≤ ‖x‖
    rw [norm_div, existsSwapDescentData_two, div_one]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (norm_le_pi_norm x 0) (norm_le_pi_norm x 1))
  · intro x
    refine ⟨fun i => if i = 0 then (x 0 - x 1) / 2 else 0, ?_, ?_⟩
    · funext i
      fin_cases i
      · show x 0 - (x 0 + x 1) / 2 = (x 0 - x 1) / 2 - 0
        ring
      · show x 1 - (x 0 + x 1) / 2 = 0 - (x 0 - x 1) / 2
        ring
    · rw [one_mul, one_mul]
      refine (pi_norm_le_iff_of_nonneg (norm_nonneg x)).2 fun i => ?_
      fin_cases i
      · show ‖(x 0 - x 1) / 2‖ ≤ ‖x‖
        rw [norm_div, existsSwapDescentData_two, div_one]
        have h := IsUltrametricDist.norm_add_le_max (x 0) (-x 1)
        rw [← sub_eq_add_neg, norm_neg] at h
        exact h.trans (max_le (norm_le_pi_norm x 0) (norm_le_pi_norm x 1))
      · show ‖(0 : ℚ_[3])‖ ≤ ‖x‖
        rw [norm_zero]; exact norm_nonneg x
  · refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i => ?_
    fin_cases i
    · show ‖(1 : ℚ_[3]) - 1‖ ≤ 3⁻¹
      simp
    · show ‖(4 : ℚ_[3]) - 1‖ ≤ 3⁻¹
      norm_num [existsSwapDescentData_three]
  · intro h
    have := congrFun h 0
    exact hU this.symm

example : existsSwapDescentData := @existsSwapDescentData_thm

end AbsoluteGrothendieck.ResiduesAndForms.C.NondegenerateWitnesses
