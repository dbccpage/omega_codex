import Mathlib

open Filter MeasureTheory
open scoped ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.WhittakerDyadicConvergence

theorem integrable_of_summable_shell_bound {X : Type} [MeasurableSpace X] (m : Measure X) (G T : X → ℂ) (S : ℤ → X → X) (K c : ℤ → ℝ) (hG : Integrable G m)
    (hT : AEStronglyMeasurable T m) (hS : ∀ j, Measurable (S j)) (hmap : ∀ j, m.map (S j) = ENNReal.ofReal (c j) • m)
    (hK : ∀ j, 0 ≤ K j) (hc : ∀ j, 0 ≤ c j) (hsum : Summable fun j => K j * c j)
    (hb : ∀ p, ∃ j, ‖T p‖ ≤ K j * ‖G (S j p)‖) : Integrable T m := by
  refine ⟨hT, ?_⟩
  have h1 : ∀ p, ‖T p‖ₑ ≤ ∑' j, ENNReal.ofReal (K j) * ‖G (S j p)‖ₑ := by
    intro p
    obtain ⟨j, hj⟩ := hb p
    refine le_trans ?_ (ENNReal.le_tsum j)
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (hK j)]
    exact ENNReal.ofReal_le_ofReal hj
  have hGm : ∀ j, AEMeasurable (fun q => ‖G q‖ₑ) (m.map (S j)) := by
    intro j
    rw [hmap j]
    exact hG.1.enorm.smul_measure _
  have hGc : ∀ j, AEMeasurable (fun p => ‖G (S j p)‖ₑ) m := fun j => (hGm j).comp_measurable (hS j)
  have h2 : ∀ j, ∫⁻ p, ENNReal.ofReal (K j) * ‖G (S j p)‖ₑ ∂m = ENNReal.ofReal (K j * c j) * ∫⁻ p, ‖G p‖ₑ ∂m := by
    intro j
    rw [lintegral_const_mul'' _ (hGc j)]
    have := lintegral_map' (hGm j) (hS j).aemeasurable
    rw [← this, hmap j, lintegral_smul_measure, ENNReal.ofReal_mul (hK j), smul_eq_mul, mul_assoc]
  have h3 : ∫⁻ p, ‖T p‖ₑ ∂m ≤ ∑' j, ENNReal.ofReal (K j * c j) * ∫⁻ p, ‖G p‖ₑ ∂m := by
    refine (lintegral_mono h1).trans ?_
    rw [lintegral_tsum fun j => (hGc j).const_mul _]
    exact le_of_eq (tsum_congr h2)
  refine lt_of_le_of_lt h3 ?_
  rw [ENNReal.tsum_mul_right]
  exact ENNReal.mul_lt_top hsum.tsum_ofReal_lt_top hG.2

theorem summable_inv_one_add_exp_pow_mul_exp (θ l : ℝ) (A : ℕ) (hθ : 0 < θ) (hA : θ < A * l) :
    Summable fun j : ℤ => ((1 + Real.exp (j * l)) ^ A)⁻¹ * Real.exp (θ * j) := by
  have hpos : ∀ j : ℤ, 0 ≤ ((1 + Real.exp (j * l)) ^ A)⁻¹ * Real.exp (θ * j) := fun j => by positivity
  refine Summable.of_nat_of_neg ?_ ?_
  · refine Summable.of_nonneg_of_le (fun k => hpos _) (fun k => ?_) (Real.summable_exp_nat_mul_iff.2 (show θ - A * l < 0 by linarith))
    have h1 : Real.exp (((k : ℤ) : ℝ) * l) ^ A ≤ (1 + Real.exp (((k : ℤ) : ℝ) * l)) ^ A :=
      pow_le_pow_left₀ (Real.exp_pos _).le (by linarith) _
    have h2 : ((1 + Real.exp (((k : ℤ) : ℝ) * l)) ^ A)⁻¹ ≤ Real.exp (-(A * (k * l))) := by
      rw [Real.exp_neg, Real.exp_nat_mul]
      exact inv_anti₀ (by positivity) (by simpa using h1)
    calc _ ≤ Real.exp (-(A * (k * l))) * Real.exp (θ * ((k : ℤ) : ℝ)) := mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; push_cast; ring
  · refine Summable.of_nonneg_of_le (fun k => hpos _) (fun k => ?_) (Real.summable_exp_nat_mul_iff.2 (show -θ < 0 by linarith))
    have h2 : ((1 + Real.exp (((-(k : ℤ) : ℤ) : ℝ) * l)) ^ A)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith [Real.exp_pos (((-(k : ℤ) : ℤ) : ℝ) * l)]))
    calc _ ≤ 1 * Real.exp (θ * ((-(k : ℤ) : ℤ) : ℝ)) := mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
      _ = _ := by rw [one_mul]; congr 1; push_cast; ring

theorem shell (u : ℝ) (hu : 0 < u) : ∃ j : ℤ, Real.exp (j * Real.log 2) ≤ u ∧ 1 ≤ Real.exp (-(j * Real.log 2)) * u ∧ Real.exp (-(j * Real.log 2)) * u ≤ 2 := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨⌊Real.log u / Real.log 2⌋, ?_⟩
  set j := ⌊Real.log u / Real.log 2⌋
  have h1 : (j : ℝ) * Real.log 2 ≤ Real.log u := by
    have := Int.floor_le (Real.log u / Real.log 2)
    rwa [le_div_iff₀ hl] at this
  have h2 : Real.log u ≤ ((j : ℝ) + 1) * Real.log 2 := by
    have := (Int.lt_floor_add_one (Real.log u / Real.log 2)).le
    rwa [div_le_iff₀ hl] at this
  have e : ∀ a : ℝ, Real.exp a * u = Real.exp (a + Real.log u) := fun a => by rw [Real.exp_add, Real.exp_log hu]
  refine ⟨?_, ?_, ?_⟩
  · calc _ ≤ Real.exp (Real.log u) := Real.exp_le_exp.2 h1
      _ = u := Real.exp_log hu
  · rw [e]; exact Real.one_le_exp (by linarith)
  · rw [e]
    calc _ ≤ Real.exp (Real.log 2) := Real.exp_le_exp.2 (by linarith)
      _ = 2 := Real.exp_log (by norm_num)

end GeneralLinearForms.Proofs₂.WhittakerDyadicConvergence
