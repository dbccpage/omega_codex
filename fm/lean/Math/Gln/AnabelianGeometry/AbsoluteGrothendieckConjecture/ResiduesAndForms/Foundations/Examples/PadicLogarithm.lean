import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Examples.Statement

namespace AbsoluteGrothendieck.ResiduesAndForms.C.NondegenerateWitnesses

theorem existsGainData_thm (p : ℕ) [hp : Fact p.Prime] :
    ∃ (δ : ℝ) (n c : ℕ) (E : Type) (_ : AddCommGroup E) (ν : E → ℝ) (ψ : AddMonoid.End E),
      0 < δ ∧ 2 ≤ c ∧ 2 ≤ δ * (p : ℝ) ^ (c - 1) ∧
      (∀ x, 0 ≤ ν x) ∧
      (∀ x y, ν (x + y) ≤ max (ν x) (ν y)) ∧
      (∀ x, ν (p • x) ≤ (p : ℝ)⁻¹ * ν x) ∧
      (∀ x, ν (ψ x) ≤ (p : ℝ) ^ (-(δ / (p : ℝ) ^ n)) * ν x) ∧
      ∃ x, ν (ψ x) ≠ 0 := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.out.two_le
  refine ⟨1, 0, 3, ℚ_[p], inferInstance, fun x => ‖x‖, AddMonoidHom.mulLeft (p : ℚ_[p]),
    one_pos, by norm_num, ?_, fun x => norm_nonneg x,
    fun x y => IsUltrametricDist.norm_add_le_max x y, ?_, ?_, ⟨1, ?_⟩⟩
  · norm_num; nlinarith
  · intro x
    simp [nsmul_eq_mul, norm_mul, Padic.norm_p]
  · intro x
    change ‖(p : ℚ_[p]) * x‖ ≤ _
    rw [norm_mul, Padic.norm_p]
    simp [Real.rpow_neg_one]
  · change ‖(p : ℚ_[p]) * 1‖ ≠ 0
    simp [hp.out.ne_zero]

theorem existsLogarithmData_thm (p : ℕ) [hp : Fact p.Prime] :
    ∃ (𝕜 : Type) (_ : NontriviallyNormedField 𝕜) (_ : IsUltrametricDist 𝕜)
      (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace 𝕜 E) (_ : IsUltrametricDist E)
      (_ : CompleteSpace E) (φ : E →L[𝕜] E),
      ‖(p : 𝕜)‖ = (p : ℝ)⁻¹ ∧ ‖φ‖ ≤ ((p : ℝ) ^ 2)⁻¹ ∧ φ ≠ 0 := by
  refine ⟨ℚ_[p], inferInstance, inferInstance, ℚ_[p], inferInstance, inferInstance, inferInstance,
    inferInstance, ((p : ℚ_[p]) ^ 2) • ContinuousLinearMap.id ℚ_[p] ℚ_[p],
    Padic.norm_p, ?_, ?_⟩
  · refine (norm_smul_le _ _).trans ?_
    have h1 : ‖ContinuousLinearMap.id ℚ_[p] ℚ_[p]‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    have h2 : ‖(p : ℚ_[p]) ^ 2‖ = ((p : ℝ) ^ 2)⁻¹ := by
      rw [norm_pow, Padic.norm_p, inv_pow]
    rw [h2]
    calc ((p : ℝ) ^ 2)⁻¹ * ‖ContinuousLinearMap.id ℚ_[p] ℚ_[p]‖ ≤ ((p : ℝ) ^ 2)⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = ((p : ℝ) ^ 2)⁻¹ := mul_one _
  · intro h
    have := congrArg (fun φ : ℚ_[p] →L[ℚ_[p]] ℚ_[p] => φ 1) h
    simp [hp.out.ne_zero] at this


example : existsGainData := @existsGainData_thm
example : existsLogarithmData := @existsLogarithmData_thm

end AbsoluteGrothendieck.ResiduesAndForms.C.NondegenerateWitnesses
