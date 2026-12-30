import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.HeightsConstantTerms

open MeasureTheory
open scoped ENNReal

noncomputable section
namespace GeneralLinearForms.GodementJacquet.BandIntegralInvariance

def ch (w : ℝ) : ℝ → ℝ≥0∞ := (Set.Ico (0 : ℝ) w).indicator 1

theorem measurable_bandWeight (w : ℝ) : Measurable (ch w) := measurable_one.indicator measurableSet_Ico

theorem tsum_bandWeight_eq_one {w : ℝ} (hw : 0 < w) (b : ℝ) : ∑' j : ℤ, ch w (b + j * w) = 1 := by
  obtain ⟨m, hm, hu⟩ := existsUnique_add_zsmul_mem_Ico hw b 0
  simp only [zero_add, zsmul_eq_mul] at hm hu
  rw [tsum_eq_single m]
  · simp only [ch, Set.indicator_of_mem hm, Pi.one_apply]
  · intro j hj
    simp only [ch]
    apply Set.indicator_of_notMem
    intro h; exact hj (hu j h)

theorem tsum_bandWeight_aux {w : ℝ} (hw : 0 < w) (b : ℝ) : ∑' j : ℤ, ch w (-(b + j * w)) = 1 := by
  obtain ⟨m, hm, hu⟩ := existsUnique_add_zsmul_mem_Ioc hw b (-w)
  simp only [neg_add_cancel, zsmul_eq_mul] at hm hu
  have key : ∀ x : ℝ, -x ∈ Set.Ico (0 : ℝ) w ↔ x ∈ Set.Ioc (-w) 0 := by
    intro x; simp only [Set.mem_Ico, Set.mem_Ioc]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [tsum_eq_single m]
  · simp only [ch, Set.indicator_of_mem ((key _).2 hm), Pi.one_apply]
  · intro j hj
    simp only [ch]
    apply Set.indicator_of_notMem
    intro h; exact hj (hu j ((key _).1 h))

section pure
variable {X : Type} [MeasurableSpace X]

theorem shiftZ (μ : Measure X) (l : X → ℝ) (f : X → ℝ≥0∞) (w : ℝ)
    (H : ∀ φ : ℝ → ℝ≥0∞, Measurable φ → ∫⁻ x, φ (l x - w) * f x ∂μ = ∫⁻ x, φ (l x) * f x ∂μ) :
    ∀ (j : ℤ) (φ : ℝ → ℝ≥0∞), Measurable φ → ∫⁻ x, φ (l x + j * w) * f x ∂μ = ∫⁻ x, φ (l x) * f x ∂μ := by
  have H' : ∀ φ : ℝ → ℝ≥0∞, Measurable φ → ∫⁻ x, φ (l x + w) * f x ∂μ = ∫⁻ x, φ (l x) * f x ∂μ := by
    intro φ hφ
    have := H (fun t => φ (t + w)) (hφ.comp (measurable_add_const w))
    simp only [sub_add_cancel] at this
    exact this.symm
  intro j
  induction j using Int.induction_on with
  | zero => intro φ _; simp
  | succ i ih =>
    intro φ hφ
    have h1 := H' (fun t => φ (t + (i : ℤ) * w)) (hφ.comp (measurable_add_const _))
    rw [← ih φ, ← h1]
    · refine lintegral_congr fun x => ?_
      congr 2; push_cast; ring
    · exact hφ
  | pred i ih =>
    intro φ hφ
    have h1 := H (fun t => φ (t + ((-(i : ℤ) : ℤ) : ℝ) * w)) (hφ.comp (measurable_add_const _))
    rw [← ih φ, ← h1]
    · refine lintegral_congr fun x => ?_
      congr 2; push_cast; ring
    · exact hφ

theorem per (μ : Measure X) (l : X → ℝ) (f : X → ℝ≥0∞) {w : ℝ} (hw : 0 < w) (hl : Measurable l) (hf : Measurable f)
    (H : ∀ φ : ℝ → ℝ≥0∞, Measurable φ → ∫⁻ x, φ (l x - w) * f x ∂μ = ∫⁻ x, φ (l x) * f x ∂μ)
    (φ ψ : ℝ → ℝ≥0∞) (hφ : Measurable φ) (hψ : Measurable ψ)
    (hs : ∀ t, ∑' j : ℤ, φ (t + j * w) = ∑' j : ℤ, ψ (t + j * w)) :
    ∫⁻ x, φ (l x) * f x ∂μ = ∫⁻ x, ψ (l x) * f x ∂μ := by
  have HZ := shiftZ μ l f w H
  have h1 : ∀ t, ∑' j : ℤ, ch w (t - j * w) = 1 := fun t => by
    rw [← (Equiv.neg ℤ).tsum_eq]
    have := tsum_bandWeight_eq_one hw t
    rw [← this]; congr 1; funext j; congr 1; simp [sub_eq_add_neg]
  have key : ∀ φ : ℝ → ℝ≥0∞, Measurable φ →
      ∫⁻ x, φ (l x) * f x ∂μ = ∫⁻ x, (∑' j : ℤ, φ (l x + j * w)) * ch w (l x) * f x ∂μ := by
    intro φ hφ
    have e1 : ∀ x, φ (l x) * f x = ∑' j : ℤ, φ (l x) * ch w (l x - j * w) * f x := by
      intro x; rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, h1, mul_one]
    have e2 : ∀ x, (∑' j : ℤ, φ (l x + j * w)) * ch w (l x) * f x =
        ∑' j : ℤ, φ (l x + j * w) * ch w (l x) * f x := by
      intro x; rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_right]
    calc ∫⁻ x, φ (l x) * f x ∂μ = ∫⁻ x, ∑' j : ℤ, φ (l x) * ch w (l x - j * w) * f x ∂μ :=
          lintegral_congr fun x => e1 x
      _ = ∑' j : ℤ, ∫⁻ x, φ (l x) * ch w (l x - j * w) * f x ∂μ :=
          lintegral_tsum fun j => (((hφ.comp hl).mul ((measurable_bandWeight w).comp (hl.sub_const _))).mul hf).aemeasurable
      _ = ∑' j : ℤ, ∫⁻ x, φ (l x + j * w) * ch w (l x) * f x ∂μ := by
          refine tsum_congr fun j => ?_
          have := HZ j (fun t => φ t * ch w (t - j * w)) (hφ.mul ((measurable_bandWeight w).comp (measurable_sub_const _)))
          simp only [add_sub_cancel_right] at this
          exact this.symm
      _ = ∫⁻ x, ∑' j : ℤ, φ (l x + j * w) * ch w (l x) * f x ∂μ :=
          (lintegral_tsum fun j => (((hφ.comp (hl.add_const _)).mul ((measurable_bandWeight w).comp hl)).mul hf).aemeasurable).symm
      _ = ∫⁻ x, (∑' j : ℤ, φ (l x + j * w)) * ch w (l x) * f x ∂μ := lintegral_congr fun x => (e2 x).symm
  rw [key φ hφ, key ψ hψ]
  refine lintegral_congr fun x => ?_
  rw [hs]

end pure

end GeneralLinearForms.GodementJacquet.BandIntegralInvariance
