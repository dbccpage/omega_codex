import Gln.AutomorphicForms.GeneralLinear.ArchimedeanParameters.OpenCellSections
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanWhittakerIntegrals.SchwartzAndHaar

open Filter Complex RamanujanSelberg Matrix MeasureTheory Metric
open scoped Classical ComplexConjugate ENNReal Topology ContDiff

namespace GeneralLinearForms.Proofs₂.BigCellNonvanishing
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters

theorem main : St_cell → ArchimedeanWhittaker.St_lam → ArchimedeanWhittakerIntegrals.UnipotentCoordinatesHaarInvariant → WhittakerAtOneNonvanishing := by
  intro hcell hlam hnh 𝕜 _ _ _ μ hμ n c L hc
  haveI : μ.IsAddHaarMeasure := hμ.1
  obtain ⟨h1, _, hcont, _⟩ := hnh 𝕜 μ hμ.1 n
  let E := {p : Fin n × Fin n // p.1 < p.2} → 𝕜
  let φ : E → ℂ := fun u => ek (-(c * sup 0 (nN u : GL (Fin n) 𝕜)))
  have hsup : Continuous fun g : GL (Fin n) 𝕜 => sup 0 g := by
    unfold sup
    refine continuous_finset_sum _ fun a _ => continuous_finset_sum _ fun b _ => ?_
    split_ifs
    · exact Continuous.matrix_elem (A := fun g : GL (Fin n) 𝕜 => g.val) Units.continuous_val a b
    · exact continuous_const
  have hφ : Continuous φ := by
    have : Continuous fun x : 𝕜 => ek x := by
      unfold ek
      exact Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp RCLike.continuous_re))
    exact this.comp ((continuous_const.mul (hsup.comp hcont)).neg)
  have h0 : φ 0 = 1 := by
    have : sup 0 (nN (0 : E) : GL (Fin n) 𝕜) = 0 := by
      unfold sup
      refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
      split_ifs with h
      · have hab : a < b := by rw [Fin.lt_def]; omega
        have := congrFun (h1 (0 : E)).2 ⟨(a, b), hab⟩
        exact this
      · rfl
    show ek (-(c * sup 0 (nN (0 : E) : GL (Fin n) 𝕜))) = 1
    rw [this]; simp [ek]
  obtain ⟨δ, hδ, hball⟩ := Metric.continuous_iff.1 hφ 0 (1 / 2) (by norm_num)
  have hre : ∀ u ∈ ball (0 : E) δ, 1 / 2 ≤ (φ u).re := by
    intro u hu
    have h2 := hball u hu
    rw [h0, dist_eq_norm] at h2
    have h3 := Complex.abs_re_le_norm (φ u - 1)
    rw [Complex.sub_re, Complex.one_re] at h3
    have := (abs_le.1 (le_trans h3 h2.le)).1
    linarith
  let b : ContDiffBump (0 : E) := ⟨δ / 2, δ, half_pos hδ, half_lt_self hδ⟩
  have cF : ContDiff ℝ ∞ fun u : E => ((b u : ℝ) : ℂ) := Complex.ofRealCLM.contDiff.comp b.contDiff
  have sF : HasCompactSupport fun u : E => ((b u : ℝ) : ℂ) := b.hasCompactSupport.comp_left Complex.ofReal_zero
  obtain ⟨f, hf, hfu⟩ := hcell 𝕜 n L _ cF sF
  refine ⟨f, hf, ?_⟩
  have e1 : (fun x : E => f (wl n * nN x) * ek (-(c * sup 0 (nN x : GL (Fin n) 𝕜)))) = fun x => ((b x : ℝ) : ℂ) * φ x := by
    funext x; rw [hfu x]
  have hint : Integrable (fun x : E => ((b x : ℝ) : ℂ) * φ x) (Measure.pi fun _ => μ) :=
    (cF.continuous.mul hφ).integrable_of_hasCompactSupport sF.mul_right
  have hW : Wf μ c L f 1 = ∫ x : E, ((b x : ℝ) : ℂ) * φ x ∂Measure.pi fun _ => μ := by
    unfold Wf
    simp only [mul_one]
    rw [(hlam 𝕜 μ n c hμ hc).int L f hf (by rw [e1]; exact hint)]
    unfold UnipotentIntegral₂
    rw [e1]
  rw [hW]
  intro hz
  have r1 : ∫ x : E, (((b x : ℝ) : ℂ) * φ x).re ∂(Measure.pi fun _ => μ) = 0 := by
    have := integral_re hint
    simp only [RCLike.re_eq_complex_re] at this
    rw [this, hz]; rfl
  have r2 : ∫ x : E, b x / 2 ∂(Measure.pi fun _ => μ) ≤ ∫ x : E, (((b x : ℝ) : ℂ) * φ x).re ∂(Measure.pi fun _ => μ) := by
    refine integral_mono (b.integrable.div_const 2) hint.re fun x => ?_
    show b x / 2 ≤ (((b x : ℝ) : ℂ) * φ x).re
    rw [Complex.re_ofReal_mul]
    by_cases hx : x ∈ ball (0 : E) δ
    · nlinarith [hre x hx, b.nonneg (x := x)]
    · have : b x = 0 := by
        have hs := b.support_eq
        by_contra hne
        exact hx (hs ▸ (Function.mem_support.2 hne))
      rw [this]; simp
  have r3 : 0 < ∫ x : E, b x ∂(Measure.pi fun _ => μ) := b.integral_pos
  rw [integral_div] at r2
  linarith

end GeneralLinearForms.Proofs₂.BigCellNonvanishing
