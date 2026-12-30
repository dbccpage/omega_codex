import Gln.AutomorphicForms.GeneralLinear.Proofs.TwistsAndSmoothing.ConvolutionDifferences

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ConvolutionSmoothingProof
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.TwistsAndSmoothing GeneralLinearForms.Proofs₂.SmoothVectorInvariantSpace

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem bump [AdeleTopologyProperties k] (C : AdelicGLComponentProperties k n) {φ : G k n → ℂ} (hφ : Continuous φ) {g0 : G k n} (h0 : φ g0 ≠ 0) :
    ∃ β : Matrix (Fin n) (Fin n) (EE k) → ℂ, ContDiff ℝ ∞ β ∧ HasCompactSupport β ∧ (∀ Y, 1 / 4 < ‖Y - 1‖ → β Y = 0) ∧
      cv Measure.haar (fun y => β y.val) φ g0 ≠ 0 := by
  have hU : {y : GL (Fin n) (EE k) | ‖φ (g0 * jE y) - φ g0‖ < ‖φ g0‖ / 2} ∈ 𝓝 1 :=
    (isOpen_lt ((hφ.comp (continuous_const.mul C.cont.2.1)).sub continuous_const).norm continuous_const).mem_nhds
      (by simpa using h0)
  obtain ⟨t, ht, htU⟩ := mem_comap.1 ((Units.isOpenEmbedding_val.isInducing.nhds_eq_comap (1 : GL (Fin n) (EE k))).ge hU)
  rw [Units.val_one] at ht
  obtain ⟨r, r0, hr⟩ := Metric.mem_nhds_iff.1 ht
  have m0 : 0 < min r (1 / 4) := lt_min r0 (by norm_num)
  let f : ContDiffBump (1 : Matrix (Fin n) (Fin n) (EE k)) := ⟨min r (1 / 4) / 2, min r (1 / 4), by positivity, by linarith⟩
  have fz : ∀ Y, min r (1 / 4) ≤ ‖Y - 1‖ → f Y = 0 := fun Y h => f.zero_of_le_dist (by rwa [dist_eq_norm])
  have hr' : ∀ Y, 1 / 4 < ‖Y - 1‖ → ((f Y : ℝ) : ℂ) = 0 := fun Y h => by rw [fz Y ((min_le_right _ _).trans h.le), ofReal_zero]
  refine ⟨fun Y => (f Y : ℂ), ofRealCLM.contDiff.comp f.contDiff, f.hasCompactSupport.comp_left ofReal_zero, hr', fun hz => ?_⟩
  have hw := w_cont (β := fun Y => (f Y : ℂ)) (continuous_ofReal.comp f.continuous)
  have hs := w_supp hr'
  have cR : Continuous fun y : GL (Fin n) (EE k) => f y.val := f.continuous.comp Units.continuous_val
  have sR : HasCompactSupport fun y : GL (Fin n) (EE k) => f y.val :=
    HasCompactSupport.intro (kc (r := 1 / 4) (by norm_num)) fun y hy => fz _ ((min_le_right _ _).trans (not_le.1 hy).le)
  have iw : Integrable (fun y : GL (Fin n) (EE k) => f y.val) Measure.haar := cR.integrable_of_hasCompactSupport sR
  have I0 : 0 < ∫ y : GL (Fin n) (EE k), f y.val ∂Measure.haar :=
    cR.integral_pos_of_hasCompactSupport_nonneg_nonzero sR (fun y => f.nonneg) (x := 1)
      (by rw [Units.val_one, f.one_of_mem_closedBall (Metric.mem_closedBall_self f.rIn_pos.le)]; exact one_ne_zero)
  have e1 : cv Measure.haar (fun y => ((f y.val : ℝ) : ℂ)) φ g0 - φ g0 * ((∫ y : GL (Fin n) (EE k), f y.val ∂Measure.haar : ℝ) : ℂ) =
      ∫ y : GL (Fin n) (EE k), (φ (g0 * jE y) - φ g0) * (f y.val : ℂ) ∂Measure.haar := by
    rw [cv, ← integral_complex_ofReal, ← integral_const_mul]
    refine (integral_sub (itg _ C hw hs hφ g0) ((hw.integrable_of_hasCompactSupport hs).const_mul (φ g0))).symm.trans ?_
    refine integral_congr_ae (.of_forall fun y => ?_)
    simp only []
    ring
  have e2 : ‖∫ y : GL (Fin n) (EE k), (φ (g0 * jE y) - φ g0) * (f y.val : ℂ) ∂Measure.haar‖ ≤
      ∫ y : GL (Fin n) (EE k), ‖φ g0‖ / 2 * f y.val ∂Measure.haar := by
    refine norm_integral_le_of_norm_le (iw.const_mul _) (.of_forall fun y => ?_)
    rw [norm_mul, norm_real, Real.norm_of_nonneg f.nonneg]
    by_cases h : ‖y.val - 1‖ < min r (1 / 4)
    · exact mul_le_mul_of_nonneg_right (le_of_lt (htU (hr (by
        rw [Metric.mem_ball, dist_eq_norm]; exact h.trans_le (min_le_left _ _))))) f.nonneg
    · rw [fz _ (not_lt.1 h)]; simp
  rw [← e1, hz, zero_sub, norm_neg, norm_mul, norm_real, Real.norm_of_nonneg I0.le, integral_const_mul] at e2
  have := mul_pos (norm_pos_iff.2 h0) I0
  linarith

theorem main : NumberFieldPlaces.St_q1 → TwistsAndConjugates.UniformiserAndDetCompatibility → AdelicAnalysis.St_bas → AdelicAnalysis.St_box → AdelicAnalysis.St_cmp → SymmetricFunctions.St_cos → AdelicAnalysis.St_avg → ReductionTheory.St_mat → SmoothingByConvolution := by
  intro _ _ _ _ hC hc ha _ k _ _ _ n η S a φ M hφ h0 hI hL
  have C := hC k n
  obtain ⟨g0, hg0⟩ : ∃ g, φ g ≠ 0 := by
    by_contra h
    exact h0 (funext fun g => not_not.1 fun e => h ⟨g, e⟩)
  obtain ⟨β, b1, b2, b3, b4⟩ := bump C hφ hg0
  have hw := w_cont b1.continuous
  have hs := w_supp b3
  exact ⟨cv Measure.haar (fun y => β y.val) φ, InvertibleBallAtOne k n (1 / 2), ep k n, continuous_cv₃ _ C hw hs hφ, fun h => b4 (by rw [h]; rfl),
    In_convolution_of_In _ C hw hs hφ hc ha hI, Lev_convolution_of_Lev _ C hw hs hφ hL, kc (by norm_num), neighbourhoodEpsilon_pos, fun N => diff C b1 b2 b3 hφ N⟩

end GeneralLinearForms.Proofs₂.ConvolutionSmoothingProof
