import Gln.AutomorphicForms.GeneralLinear.ClassicalMaassForms.Adelisation

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology MatrixGroups Matrix.Norms.Operator
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet GeneralLinearForms.ClassicalForms

namespace GeneralLinearForms.Proofs₂.MaassLocalConstancy

section
variable {Gp Q : Type} [Group Gp] [Group Q] {n : ℕ} (rt : Q →* Gp) (r : Gp →* GL (Fin n) ℝ)
  (j : GL (Fin n) ℝ →* Gp) (Y : Gp → Prop) (φ : GL (Fin n) ℝ → ℂ) (Φ : Gp → ℂ)

include rt in
theorem part1 (hmul : ∀ g h, Y g → Y h → Y (g * h)) (hinv : ∀ g, Y g → Y g⁻¹)
    (inv : ∀ γ g, Φ (rt γ * g) = Φ g) (hY : ∀ y, Y y → Φ y = φ (r y))
    (h0 : ∀ g, (∀ γ, ¬ Y (rt γ * g)) → Φ g = 0) (κ g : Gp) (hκ : Y κ) (h1 : r κ = 1) :
    Φ (g * κ) = Φ g := by
  by_cases h : ∃ γ, Y (rt γ * g)
  · obtain ⟨γ, hγ⟩ := h
    rw [← inv γ (g * κ), ← inv γ g, ← mul_assoc, hY _ (hmul _ _ hγ hκ), hY _ hγ, map_mul r, h1, mul_one]
  · push Not at h
    rw [h0 g h, h0]
    intro γ hγ
    apply h γ
    have := hmul _ _ hγ (hinv _ hκ)
    rwa [← mul_assoc, mul_inv_cancel_right] at this

include rt in
theorem half (hmul : ∀ g h, Y g → Y h → Y (g * h)) (hinv : ∀ g, Y g → Y g⁻¹)
    (hj : ∀ x : GL (Fin n) ℝ, 0 < x.val.det → Y (j x)) (hrj : ∀ x, r (j x) = x)
    (hdet : ∀ y, Y y → 0 < (r y).val.det)
    (inv : ∀ γ g, Φ (rt γ * g) = Φ g) (hY : ∀ y, Y y → Φ y = φ (r y))
    (h0 : ∀ g, (∀ γ, ¬ Y (rt γ * g)) → Φ g = 0) (g : Gp) :
    ∃ (c : ℂ) (x : GL (Fin n) ℝ), ‖c‖ ≤ 1 ∧ 0 < x.val.det ∧
      ∀ h : GL (Fin n) ℝ, 0 < h.val.det → Φ (g * j h) = c * φ (x * h) := by
  by_cases h : ∃ γ, Y (rt γ * g)
  · obtain ⟨γ, hγ⟩ := h
    refine ⟨1, r (rt γ * g), by simp, hdet _ hγ, fun h hh => ?_⟩
    rw [← inv γ (g * j h), ← mul_assoc, hY _ (hmul _ _ hγ (hj h hh)), map_mul r, hrj, one_mul]
  · push Not at h
    refine ⟨0, 1, by simp, by simp, fun x hx => ?_⟩
    rw [zero_mul, h0]
    intro γ hγ
    apply h γ
    have := hmul _ _ hγ (hinv _ (hj x hx))
    rwa [← mul_assoc, mul_inv_cancel_right] at this

theorem det_val_mul (x h : GL (Fin n) ℝ) : (x * h).val.det = x.val.det * h.val.det := by
  rw [Units.val_mul, Matrix.det_mul]

theorem real_generalLinear_det_ne_zero (h : GL (Fin n) ℝ) : h.val.det ≠ 0 :=
  ((Matrix.isUnit_iff_isUnit_det _).1 h.isUnit).ne_zero

include rt in
theorem part2 (hmul : ∀ g h, Y g → Y h → Y (g * h)) (hinv : ∀ g, Y g → Y g⁻¹)
    (hj : ∀ x : GL (Fin n) ℝ, 0 < x.val.det → Y (j x)) (hrj : ∀ x, r (j x) = x)
    (hdet : ∀ y, Y y → 0 < (r y).val.det)
    (inv : ∀ γ g, Φ (rt γ * g) = Φ g) (hY : ∀ y, Y y → Φ y = φ (r y))
    (h0 : ∀ g, (∀ γ, ¬ Y (rt γ * g)) → Φ g = 0) (g : Gp) :
    ∃ (c₁ c₂ : ℂ) (x₁ x₂ : GL (Fin n) ℝ), ‖c₁‖ ≤ 1 ∧ ‖c₂‖ ≤ 1 ∧
      ∀ h, Φ (g * j h) = c₁ * GeneralLinearForms.ClassicalMaassForms.pl φ (x₁ * h) + c₂ * GeneralLinearForms.ClassicalMaassForms.pl φ (x₂ * h) := by
  obtain ⟨c₁, x₁, hc₁, hx₁, H₁⟩ := half rt r j Y φ Φ hmul hinv hj hrj hdet inv hY h0 g
  by_cases hε : ∃ ε : GL (Fin n) ℝ, ε.val.det < 0
  · obtain ⟨ε, hε⟩ := hε
    obtain ⟨c₂, x₂, hc₂, hx₂, H₂⟩ := half rt r j Y φ Φ hmul hinv hj hrj hdet inv hY h0 (g * j ε)
    have hεi : (ε⁻¹).val.det < 0 := by
      have e : (ε⁻¹).val.det * ε.val.det = 1 := by rw [← det_val_mul, inv_mul_cancel]; simp
      by_contra hc
      push Not at hc
      nlinarith
    refine ⟨c₁, c₂, x₁, x₂ * ε⁻¹, hc₁, hc₂, fun h => ?_⟩
    rcases lt_or_gt_of_ne (real_generalLinear_det_ne_zero h) with hh | hh
    · have a1 : ¬ 0 < (x₁ * h).val.det := by
        rw [det_val_mul]; exact not_lt.2 (mul_nonpos_of_nonneg_of_nonpos hx₁.le hh.le)
      have p0 : 0 < (ε⁻¹ * h).val.det := by rw [det_val_mul]; exact mul_pos_of_neg_of_neg hεi hh
      have a2 : 0 < (x₂ * ε⁻¹ * h).val.det := by
        rw [mul_assoc, det_val_mul]; exact mul_pos hx₂ p0
      have e := H₂ _ p0
      rw [mul_assoc, ← map_mul j, mul_inv_cancel_left] at e
      unfold GeneralLinearForms.ClassicalMaassForms.pl
      rw [if_neg a1, if_pos a2, e, mul_assoc x₂]
      ring
    · have a1 : 0 < (x₁ * h).val.det := by rw [det_val_mul]; exact mul_pos hx₁ hh
      have a2 : ¬ 0 < (x₂ * ε⁻¹ * h).val.det := by
        rw [det_val_mul, det_val_mul]
        exact not_lt.2 (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hx₂.le hεi.le) hh.le)
      unfold GeneralLinearForms.ClassicalMaassForms.pl
      rw [if_pos a1, if_neg a2, H₁ h hh]
      ring
  · push Not at hε
    refine ⟨c₁, 0, x₁, 1, hc₁, by simp, fun h => ?_⟩
    have hh : 0 < h.val.det := lt_of_le_of_ne (hε h) (real_generalLinear_det_ne_zero h).symm
    have a1 : 0 < (x₁ * h).val.det := by rw [det_val_mul]; exact mul_pos hx₁ hh
    unfold GeneralLinearForms.ClassicalMaassForms.pl
    rw [if_pos a1, H₁ h hh]
    ring
end

theorem main : GeneralLinearForms.ClassicalMaassForms.St_q0 → GeneralLinearForms.ClassicalMaassForms.St_y1 → GeneralLinearForms.ClassicalMaassForms.St_loc := by
  intro hq hy n τ e R N φ Φ hX
  obtain ⟨-, hmul, hinv, hj, -⟩ := hy n τ e R N
  obtain ⟨hI, hY, h0⟩ := hX
  have inv : ∀ γ g, Φ (rat γ * g) = Φ g := fun γ g => hI γ g (fun a _ h _ => absurd a.isLt (not_lt.mpr h))
  have hrj := fun x => ((hq n τ e).1 x).1
  have hdet : ∀ y : G ℚ n, GeneralLinearForms.ClassicalMaassForms.MemAdelicCongruenceGroup τ R N y → 0 < (gr τ y).val.det := fun y h => h.1
  exact ⟨fun κ g hκ h1 => part1 rat (gr τ) _ φ Φ hmul hinv inv hY h0 κ g hκ h1,
    fun g => part2 rat (gr τ) (infinitePlaceEmbedding _ e) _ φ Φ hmul hinv hj hrj hdet inv hY h0 g⟩

end GeneralLinearForms.Proofs₂.MaassLocalConstancy
