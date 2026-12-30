import Mathlib
open MeasureTheory Filter
noncomputable section
namespace RankinSelbergTheory.HeckeEigenvalueBound
theorem exp_le_two' {l a b t : ℝ} (hat : a ≤ t) (htb : t ≤ b) :
    Real.exp (t * l) ≤ Real.exp (a * l) + Real.exp (b * l) := by
  rcases le_total 0 l with h | h
  · exact (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right htb h)).trans (le_add_of_nonneg_left (Real.exp_pos _).le)
  · exact (Real.exp_le_exp.2 (mul_le_mul_of_nonpos_right hat h)).trans (le_add_of_nonneg_right (Real.exp_pos _).le)
theorem ratio_bd {X : Type*} [MeasurableSpace X] (ν : MeasureTheory.Measure X) {f ℓ : X → ℝ} (hf : Measurable f)
    (hf0 : ∀ x, 0 ≤ f x) (hℓ : Measurable ℓ) {ε : ℝ} (ε0 : 0 < ε) (ε1 : ε ≤ 1 / 32)
    (h1 : MeasureTheory.Integrable (fun x => f x * Real.exp ((1 - 2 * ε) * ℓ x)) ν)
    (h2 : MeasureTheory.Integrable (fun x => f x * Real.exp ((2 + ε) * ℓ x)) ν) :
    ∃ M : ℝ, ∀ σ τ : ℝ, 1 < σ → σ ≤ 2 → |τ| ≤ ε →
      MeasureTheory.Integrable (fun x => f x * Real.exp ((σ + τ) * ℓ x)) ν ∧
      ∫ x, f x * Real.exp ((σ + τ) * ℓ x) ∂ν ≤ M * ∫ x, f x * Real.exp (σ * ℓ x) ∂ν := by
  have hs := h1.add h2
  have meas : ∀ t : ℝ, Measurable fun x => f x * Real.exp (t * ℓ x) := fun t =>
    hf.mul ((hℓ.const_mul t).exp)
  have dom : ∀ t : ℝ, 1 - 2 * ε ≤ t → t ≤ 2 + ε → ∀ x, f x * Real.exp (t * ℓ x) ≤
      f x * Real.exp ((1 - 2 * ε) * ℓ x) + f x * Real.exp ((2 + ε) * ℓ x) := fun t ha hb x => by
    rw [← mul_add]; exact mul_le_mul_of_nonneg_left (exp_le_two' ha hb) (hf0 x)
  have intt : ∀ t : ℝ, 1 - 2 * ε ≤ t → t ≤ 2 + ε → Integrable (fun x => f x * Real.exp (t * ℓ x)) ν :=
    fun t ha hb => hs.mono' (meas t).aestronglyMeasurable (Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (mul_nonneg (hf0 x) (Real.exp_pos _).le)]
      exact dom t ha hb x)
  set g : X → ℝ := fun x => f x * min (Real.exp (ℓ x)) (Real.exp (2 * ℓ x))
  have gm : Measurable g := hf.mul (hℓ.exp.min (hℓ.const_mul 2).exp)
  have g0 : ∀ x, 0 ≤ g x := fun x => mul_nonneg (hf0 x) (le_min (Real.exp_pos _).le (Real.exp_pos _).le)
  have gle : ∀ σ : ℝ, 1 ≤ σ → σ ≤ 2 → ∀ x, g x ≤ f x * Real.exp (σ * ℓ x) := fun σ a b x => by
    refine mul_le_mul_of_nonneg_left ?_ (hf0 x)
    rcases le_total 0 (ℓ x) with h | h
    · exact (min_le_left _ _).trans (Real.exp_le_exp.2 (by nlinarith))
    · exact (min_le_right _ _).trans (Real.exp_le_exp.2 (by nlinarith))
  have gi : Integrable g ν := (intt 1 (by linarith) (by linarith)).mono' gm.aestronglyMeasurable
    (Eventually.of_forall fun x => by rw [Real.norm_of_nonneg (g0 x)]; simpa using gle 1 le_rfl (by norm_num) x)
  have a0 : 0 ≤ ∫ x, g x ∂ν := integral_nonneg g0
  have rng : ∀ σ τ : ℝ, 1 < σ → σ ≤ 2 → |τ| ≤ ε → 1 - 2 * ε ≤ σ + τ ∧ σ + τ ≤ 2 + ε := fun σ τ a b c => by
    have := abs_le.1 c; constructor <;> linarith
  rcases a0.lt_or_eq with ha | ha
  · set B := ∫ x, f x * Real.exp ((1 - 2 * ε) * ℓ x) ∂ν + ∫ x, f x * Real.exp ((2 + ε) * ℓ x) ∂ν
    have B0 : 0 ≤ B := add_nonneg (integral_nonneg fun x => mul_nonneg (hf0 x) (Real.exp_pos _).le)
      (integral_nonneg fun x => mul_nonneg (hf0 x) (Real.exp_pos _).le)
    refine ⟨B / ∫ x, g x ∂ν, fun σ τ a b c => ⟨intt _ (rng σ τ a b c).1 (rng σ τ a b c).2, ?_⟩⟩
    have up : ∫ x, f x * Real.exp ((σ + τ) * ℓ x) ∂ν ≤
        ∫ x, f x * Real.exp ((1 - 2 * ε) * ℓ x) ∂ν + ∫ x, f x * Real.exp ((2 + ε) * ℓ x) ∂ν := by
      rw [← integral_add h1 h2]
      exact integral_mono (intt _ (rng σ τ a b c).1 (rng σ τ a b c).2) hs (dom _ (rng σ τ a b c).1 (rng σ τ a b c).2)
    have low : ∫ x, g x ∂ν ≤ ∫ x, f x * Real.exp (σ * ℓ x) ∂ν :=
      integral_mono gi (intt σ (by linarith) (by linarith)) (gle σ a.le b)
    calc ∫ x, f x * Real.exp ((σ + τ) * ℓ x) ∂ν ≤ B := up
      _ = B / (∫ x, g x ∂ν) * ∫ x, g x ∂ν := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left low (div_nonneg B0 a0)
  · refine ⟨0, fun σ τ a b c => ⟨intt _ (rng σ τ a b c).1 (rng σ τ a b c).2, ?_⟩⟩
    have gz : g =ᵐ[ν] 0 := (integral_eq_zero_iff_of_nonneg g0 gi).1 ha.symm
    have fz : ∀ᵐ x ∂ν, f x = 0 := gz.mono fun x hx => by
      have hx : f x * min (Real.exp (ℓ x)) (Real.exp (2 * ℓ x)) = 0 := hx
      rcases mul_eq_zero.1 hx with h | h
      · exact h
      · exact absurd h (lt_min (Real.exp_pos _) (Real.exp_pos _)).ne'
    have : ∫ x, f x * Real.exp ((σ + τ) * ℓ x) ∂ν = 0 :=
      integral_eq_zero_of_ae (fz.mono fun x hx => by simp [hx])
    rw [this, zero_mul]
end RankinSelbergTheory.HeckeEigenvalueBound
