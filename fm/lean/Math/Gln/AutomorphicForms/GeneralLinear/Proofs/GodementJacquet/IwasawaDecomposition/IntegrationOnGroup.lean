import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.IwasawaDecomposition.InvariantMeasures

open MeasureTheory Measure Set
open scoped ENNReal

namespace GeneralLinearForms.GodementJacquet.IwasawaIntegrationFormula₂

theorem main : IntegrationFormulaCompactFactor := by
  intro Γ _ _ _ _ _ _ _ _ m lam ν _ _ _ P J hJc hm hlam hPJ hl hν hJ hP
  have hφM : Measurable fun x : Γ × Γ => x.1 * x.2 := by fun_prop
  have hφN : Measurable fun x : Γ × Γ => x.1⁻¹ * x.2⁻¹ := by fun_prop
  have hρ0 : (lam.prod ν) univ ≠ 0 := by
    rw [← univ_prod_univ, Measure.prod_prod, measure_univ (μ := ν), mul_one]
    simpa using hlam
  have hM0 : (lam.prod ν).map (fun x : Γ × Γ => x.1 * x.2) ≠ 0 := by
    intro h0
    apply hρ0
    have := congrArg (fun μ : Measure Γ => μ univ) h0
    simpa [Measure.map_apply hφM MeasurableSet.univ] using this
  have hN0 : (lam.prod ν).map (fun x : Γ × Γ => x.1⁻¹ * x.2⁻¹) ≠ 0 := by
    intro h0
    apply hρ0
    have := congrArg (fun μ : Measure Γ => μ univ) h0
    simpa [Measure.map_apply hφN MeasurableSet.univ] using this
  have hMf : ∀ C, IsCompact C → (lam.prod ν).map (fun x : Γ × Γ => x.1 * x.2) C ≠ ⊤ := fun C hC =>
    fin_cpt lam ν J hJc hν _ (fun y => y.1 * y.2⁻¹) hφM (by fun_prop) (fun x => by simp) C hC
  have hNf : ∀ C, IsCompact C → (lam.prod ν).map (fun x : Γ × Γ => x.1⁻¹ * x.2⁻¹) C ≠ ⊤ := fun C hC =>
    fin_cpt lam ν J hJc hν _ (fun y => (y.1 * y.2)⁻¹) hφN (by fun_prop) (fun x => by simp) C hC
  have key : ∀ A B D : Set Γ, MeasurableSet A → MeasurableSet B → MeasurableSet D →
      m A * (lam.prod ν).map (fun x : Γ × Γ => x.1⁻¹ * x.2⁻¹) D * (lam.prod ν).map (fun x : Γ × Γ => x.1 * x.2) B
        = m B * (lam.prod ν).map (fun x : Γ × Γ => x.1⁻¹ * x.2⁻¹) D * (lam.prod ν).map (fun x : Γ × Γ => x.1 * x.2) A := by
    intro A B D hA hB hD
    have hi : ∀ S : Set Γ, MeasurableSet S → Measurable (S.indicator (1 : Γ → ℝ≥0∞)) := fun S hS =>
      measurable_one.indicator hS
    have st := fun S (hS : MeasurableSet S) => star m lam ν P J hPJ hl hν (fun κ hκ => ⟨(hJ κ hκ).2.1, (hJ κ hκ).2.2⟩)
      (fun p hp => ⟨(hP p hp).1, (hP p hp).2.1⟩) _ _ (hi S hS) (hi D hD)
    have eN : ∫⁻ x, D.indicator (1 : Γ → ℝ≥0∞) (x.1⁻¹ * x.2⁻¹) ∂(lam.prod ν) = (lam.prod ν).map (fun x : Γ × Γ => x.1⁻¹ * x.2⁻¹) D := by
      rw [← lintegral_indicator_one hD, lintegral_map (hi D hD) hφN]
    have eM : ∀ S, MeasurableSet S →
        ∫⁻ x, S.indicator (1 : Γ → ℝ≥0∞) (x.1 * x.2) ∂(lam.prod ν) = (lam.prod ν).map (fun x : Γ × Γ => x.1 * x.2) S := by
      intro S hS
      rw [← lintegral_indicator_one hS, lintegral_map (hi S hS) hφM]
    have hD' : ∀ S, MeasurableSet S → Measurable fun g => D.indicator (1 : Γ → ℝ≥0∞) g *
        ∫⁻ x, S.indicator (1 : Γ → ℝ≥0∞) (x.1 * g * x.2) ∂(lam.prod ν) := by
      intro S hS
      refine (hi D hD).mul ?_
      have : Measurable (Function.uncurry fun (g : Γ) (x : Γ × Γ) => S.indicator (1 : Γ → ℝ≥0∞) (x.1 * g * x.2)) := by
        unfold Function.uncurry
        exact (hi S hS).comp (by fun_prop)
      exact this.lintegral_prod_right'
    have sA := st A hA
    have sB := st B hB
    rw [lintegral_indicator_one hA, eN] at sA
    rw [lintegral_indicator_one hB, eN] at sB
    rw [← sA, ← sB, ← eM A hA, ← eM B hB, ← lintegral_mul_const _ (hD' A hA), ← lintegral_mul_const _ (hD' B hB)]
    refine lintegral_congr fun g => ?_
    obtain ⟨p, hp, κ, hκ, rfl⟩ := hPJ g
    obtain ⟨c, -, -, hc⟩ := (hP p hp).2.2
    rw [dil lam ν p κ c hc (hJ κ hκ).1 _ (hi A hA), dil lam ν p κ c hc (hJ κ hκ).1 _ (hi B hB)]
    ring
  obtain ⟨D, hDc, hD0⟩ := exists_cpt _ hN0
  obtain ⟨C1, hC1, h10⟩ := exists_cpt _ hm
  obtain ⟨C2, hC2, h20⟩ := exists_cpt _ hM0
  have hC := hC1.union hC2
  set C := C1 ∪ C2
  have hmC0 : m C ≠ 0 := fun h => h10 (measure_mono_null subset_union_left h)
  have hMC0 : (lam.prod ν).map (fun x : Γ × Γ => x.1 * x.2) C ≠ 0 := fun h => h20 (measure_mono_null subset_union_right h)
  have hmCf : m C ≠ ⊤ := hC.measure_lt_top.ne
  have hMCf := hMf C hC
  refine ⟨((lam.prod ν).map (fun x : Γ × Γ => x.1 * x.2) C / m C).toReal, ?_, ?_⟩
  · exact ENNReal.toReal_pos (ENNReal.div_ne_zero.2 ⟨hMC0, hmCf⟩) (ENNReal.div_ne_top hMCf hmC0)
  · rw [ENNReal.ofReal_toReal (ENNReal.div_ne_top hMCf hmC0)]
    ext A hA
    have k := key A C D hA hC.measurableSet hDc.measurableSet
    rw [mul_right_comm, mul_right_comm (m C)] at k
    have k2 := (ENNReal.mul_left_inj hD0 (hNf D hDc)).1 k
    rw [Measure.smul_apply, smul_eq_mul, ENNReal.div_eq_inv_mul]
    calc (lam.prod ν).map (fun x : Γ × Γ => x.1 * x.2) A
        = (m C)⁻¹ * (m C * (lam.prod ν).map (fun x : Γ × Γ => x.1 * x.2) A) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hmC0 hmCf, one_mul]
      _ = (m C)⁻¹ * (m A * (lam.prod ν).map (fun x : Γ × Γ => x.1 * x.2) C) := by rw [k2]
      _ = _ := by ring

end GeneralLinearForms.GodementJacquet.IwasawaIntegrationFormula₂
