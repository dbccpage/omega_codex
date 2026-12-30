import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanBounds.KernelBoundExtension

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ArchimedeanBounds_low
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions GeneralLinearForms.ArchimedeanWhittaker

open GeneralLinearForms.Proofs₂.ArchimedeanConvolutionBound GeneralLinearForms.Proofs₂.ArchimedeanBounds_step
variable {𝕜 : Type} [RCLike 𝕜] {m : ℕ}

theorem near (ν : Measure (GL (Fin m) 𝕜)) [IsFiniteMeasureOnCompacts ν] (α : GL (Fin m) 𝕜 → ℝ) (hα : IsContinuousCompactSupport₅ fun x => (α x : ℂ)) (h0 : ∀ x, 0 ≤ α x) (h1 : ∫ x, α x ∂ν = 1)
    (v : GL (Fin m) 𝕜 → ℂ) (hv : Continuous v) (c : ℂ) (ε : ℝ) (h : ∀ x ∈ tsupport α, ‖v x - c‖ ≤ ε) : ‖∫ x, α x * v x ∂ν - c‖ ≤ ε := by
  have i1 : Integrable (fun x => (α x : ℂ)) ν := hα.1.integrable_of_hasCompactSupport hα.2
  have i2 : Integrable α ν := by simpa using i1.re
  have e : ∫ x, α x * v x ∂ν - c = ∫ x, α x * (v x - c) ∂ν := by
    simp only [mul_sub]
    rw [integral_sub (f := fun x => α x * v x) ((hα.1.mul hv).integrable_of_hasCompactSupport hα.2.mul_right) (i1.mul_const c), integral_mul_const, integral_complex_ofReal, h1]; simp
  rw [e]
  refine (norm_integral_le_of_norm_le (i2.mul_const ε) (Eventually.of_forall fun x => ?_)).trans (by rw [integral_mul_const, h1, one_mul])
  rw [norm_mul, norm_real, Real.norm_of_nonneg (h0 x)]
  by_cases hx : x ∈ tsupport α
  · exact mul_le_mul_of_nonneg_left (h x hx) (h0 x)
  · simp [image_eq_zero_of_notMem_tsupport hx]

theorem main : ReductionTheory.St_mat → PoincareParseval.St_cof → ArchimedeanBounds.HaarMeasureAndTestFunctionsExist → ArchimedeanBounds.St_der → ArchimedeanBounds.CapelliOperatorSmoothEquivariant → ArchimedeanBounds.TestFunctionConvolutionTransfer → ArchimedeanBounds.St_low := by
  intro hm cof hh der cps kp 𝕜 _ m ν lam hν hq h0 a' a u h1 h2 h3 hu
  have := hν.1
  have := scG (𝕜 := 𝕜) (n := m)
  obtain ⟨C, hC, h⟩ := h0 a' a u h1 h2 h3 hu
  refine ⟨C * (4 * ENNReal.ofReal (Real.exp 1) ^ 2), by finiteness, fun ω f hω hs ht hn => ?_⟩
  obtain ⟨U, hU⟩ := (𝓝 (1 : GL (Fin m) 𝕜)).exists_antitone_basis
  have hV : {x : GL (Fin m) 𝕜 | |ld x| < 2} ∈ 𝓝 1 := (isOpen_lt continuous_logDet₂.abs continuous_const).mem_nhds (by simp [logDet_one₂])
  choose α a1 a2 a3 a4 using fun i => (hh 𝕜 m).2 ν hν _ (inter_mem (hU.mem i) hV)
  have hf := cps 𝕜 m u f hs
  have hf' := (cps 𝕜 m [] _ hf.2.1).1
  refine fatou lam (fun i g => (‖cj ν (MonoidHom.id _) (fun x => (α i x : ℂ)) f g‖ₑ * ENNReal.ofReal (ω (ld g))) ^ 2) _ _ _
    (fun i => measurable_weighted_enorm_sq hω.1 (cps 𝕜 _ [] _ ((der 𝕜 _ ν _ hν (a1 i)).1 _ hf.1)).1) (fun g => ?_) (fun i => ?_) tendsto_const_nhds
  · refine ENNReal.Tendsto.pow (ENNReal.Tendsto.mul_const (Tendsto.enorm ?_) (.inr (by simp)))
    rw [Metric.tendsto_nhds]
    intro ε hε
    have c : Continuous fun x => f (g * x) := hf.1.comp (continuous_const.mul continuous_id)
    have : {x | ‖f (g * x) - f g‖ < ε / 2} ∈ 𝓝 1 := (isOpen_lt (c.sub continuous_const).norm continuous_const).mem_nhds (by simpa)
    filter_upwards [hU.eventually_subset this] with i hi
    rw [dist_eq_norm]
    exact (near ν (α i) (a1 i).1 (fun x => (a2 i x).1) (a4 i) _ c _ _ fun x hx => (hi (a3 i hx).1).le).trans_lt (by linarith)
  · obtain ⟨α', b1, b2, b3, -⟩ := kp 𝕜 m ν _ u hν (a1 i)
    refine (kernel_bound_extends_four_mul hm cof der cps ν lam hν hq h1 h2 h3 hω C hC.ne _ α' (a1 i) b1 (fun f => h ω _ α' f hω b2) f hf.1 ht hn.ne).trans ?_
    rw [b3 f hs, mul_assoc, mul_assoc]
    gcongr
    refine (nw_cj_le_KK_sq_mul hm ν lam hq h1 h2 h3 hω _ (a1 i).1 _ hf' fun y g hy => enorm_uni_mul_of_tyN (hf.2.2.1 ht) y g hy).trans ?_
    gcongr
    have i2 : Integrable (α i) ν := by simpa using ((a1 i).1.1.integrable_of_hasCompactSupport (μ := ν) (a1 i).1.2).re
    calc DetWeightedKernelNorm ν _ ≤ ∫⁻ x, ENNReal.ofReal (α i x) * ENNReal.ofReal (Real.exp 1) ∂ν := lintegral_mono fun x => by
          by_cases hx : x ∈ tsupport (α i)
          · have : |ld x| < 2 := (a3 i hx).2
            simp only [← ofReal_norm, norm_real, Real.norm_of_nonneg (a2 i x).1]
            gcongr; linarith
          · simp [image_eq_zero_of_notMem_tsupport hx]
      _ = _ := by rw [lintegral_mul_const' _ _ (by simp), ← ofReal_integral_eq_lintegral_ofReal i2 (Eventually.of_forall fun x => (a2 i x).1), a4 i]; simp

end GeneralLinearForms.Proofs₂.ArchimedeanBounds_low
