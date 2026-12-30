import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.GroupIntegrals.FourfoldFubini

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.IteratedGeneralLinearIntegral
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanRankinSelberg

variable {𝕜 : Type} [RCLike 𝕜] {i l n : ℕ}

theorem modulus_mul_eq (x y : 𝕜) : md (x * y) = md x * md y := by simp [md, mul_pow]
theorem zero_le_modulus₂ (x : 𝕜) : 0 ≤ md x := by unfold md; positivity
theorem modulus_ne_zero₃ {x : 𝕜} (h : x ≠ 0) : md x ≠ 0 := by unfold md; exact pow_ne_zero _ (norm_ne_zero_iff.2 h)
theorem modulus_continuous_rclike : Continuous (md : 𝕜 → ℝ) := by unfold md; fun_prop

theorem zeroExtension_of_eq_val (F : GL (Fin n) 𝕜 → ℂ) (x : Mx n 𝕜) (X : GL (Fin n) 𝕜) (hx : of x = X.val) : ex0 F x = F X := by
  have h : IsUnit (of x) := hx ▸ X.isUnit
  unfold ex0
  rw [dif_pos h]
  congr 1
  exact Units.ext (h.unit_spec.trans hx)

theorem zeroExtension_of_det_eq_zero (F : GL (Fin n) 𝕜 → ℂ) (x : Mx n 𝕜) (hx : (of x).det = 0) : ex0 F x = 0 := by
  unfold ex0
  rw [dif_neg]
  intro h
  exact ((isUnit_iff_isUnit_det _).1 h).ne_zero hx

theorem cont_cL : Continuous (fun p : Mx i 𝕜 × (Fin i → Fin l → 𝕜) × (Fin l → Fin i → 𝕜) × Mx l 𝕜 => cL p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  have : Continuous (fun p : Mx i 𝕜 × (Fin i → Fin l → 𝕜) × (Fin l → Fin i → 𝕜) × Mx l 𝕜 =>
      (reindex finSumFinEquiv finSumFinEquiv (fromBlocks (of p.1) (of p.2.1) 0 (of p.2.2.2)) *
        reindex finSumFinEquiv finSumFinEquiv (fromBlocks 1 0 (of p.2.2.1) 1) : Matrix (Fin (i + l)) (Fin (i + l)) 𝕜)) := by
    refine Continuous.matrix_mul (Continuous.matrix_reindex ?_ _ _) (Continuous.matrix_reindex ?_ _ _)
    · exact Continuous.matrix_fromBlocks continuous_fst (continuous_fst.comp continuous_snd) continuous_const
        (continuous_snd.comp (continuous_snd.comp continuous_snd))
    · exact Continuous.matrix_fromBlocks continuous_const continuous_const
        (continuous_fst.comp (continuous_snd.comp continuous_snd)) continuous_const
  exact this

theorem continuous_cR : Continuous (fun p : Mx i 𝕜 × (Fin i → Fin l → 𝕜) × (Fin l → Fin i → 𝕜) × Mx l 𝕜 => cR p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  have : Continuous (fun p : Mx i 𝕜 × (Fin i → Fin l → 𝕜) × (Fin l → Fin i → 𝕜) × Mx l 𝕜 =>
      (reindex finSumFinEquiv finSumFinEquiv (fromBlocks 1 0 (-of p.2.2.1) 1) *
        reindex finSumFinEquiv finSumFinEquiv (fromBlocks (of p.1) (of p.2.1) 0 (of p.2.2.2)) : Matrix (Fin (i + l)) (Fin (i + l)) 𝕜)) := by
    refine Continuous.matrix_mul (Continuous.matrix_reindex ?_ _ _) (Continuous.matrix_reindex ?_ _ _)
    · exact Continuous.matrix_fromBlocks continuous_const continuous_const
        (continuous_fst.comp (continuous_snd.comp continuous_snd)).neg continuous_const
    · exact Continuous.matrix_fromBlocks continuous_fst (continuous_fst.comp continuous_snd) continuous_const
        (continuous_snd.comp (continuous_snd.comp continuous_snd))
  exact this

theorem continuous_md_det : Continuous (fun x : Mx n 𝕜 => md (of x).det) :=
  modulus_continuous_rclike.comp (Continuous.matrix_det (A := fun x : Mx n 𝕜 => (of x : Matrix (Fin n) (Fin n) 𝕜)) continuous_id)

theorem iteratedGLIntegral_eq_triple_integral [MeasurableSpace 𝕜] (μ : Measure 𝕜) {U : Type} [MeasurableSpace U] (τ : Measure U) (P : Mx i 𝕜 → U → Mx l 𝕜 → ℂ) (g : GL (Fin i) 𝕜 → GL (Fin l) 𝕜 → ℂ) :
    GeneralLinearIntegral μ (fun m₁ => GeneralLinearIntegral μ fun m₂ => (∫ u, P m₁.val u m₂.val ∂τ) * g m₁ m₂) =
    ∫ m₁, ∫ m₂, ∫ u, (if h1 : IsUnit (of m₁) then if h2 : IsUnit (of m₂) then
      P m₁ u m₂ * g h1.unit h2.unit / md (of m₂).det ^ l / md (of m₁).det ^ i else 0 else 0) ∂τ ∂muM μ l l ∂muM μ i i := by
  unfold GeneralLinearIntegral
  congr 1; funext m₁
  by_cases h1 : IsUnit (of m₁)
  · simp only [ex0, dif_pos h1]
    rw [← integral_div]
    congr 1; funext m₂
    by_cases h2 : IsUnit (of m₂)
    · simp only [dif_pos h2]
      rw [integral_div, integral_div, integral_mul_const]
      rfl
    · simp [dif_neg h2]
  · simp [ex0, dif_neg h1]

end GeneralLinearForms.Proofs₂.IteratedGeneralLinearIntegral
