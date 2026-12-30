import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetShalikaBound.SmallDeterminantUnfolding

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.JacquetShalikaSmallDeterminant
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.RankinSelbergIntegrals GeneralLinearForms.JacquetShalikaBound

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_box → AdelicAnalysis.St_sa → AdelicAnalysis.AllIdeleLogNormProperties → AdelicAnalysis.St_char → ReductionTheory.St_mat → ReductionTheory.ReductionTheoryDef3 → ReductionTheory.St_sl → CuspidalWhittakerSquareUnfolding → ThetaSumIntegralSmallDeterminant →
    SmallDeterminantPartPole := by
  intro hbas hbox hsa _hln hchar _hmat hom hsl hchE hconT k _ _ _ n η φ M F hn hη hφ hcc hM hF
  have hb := hbas k
  obtain ⟨C, c, hc, hC⟩ := hconT k n ℂ (fun x => (F x : ℂ)) hn
    (by simpa [Function.comp_def] using ofRealCLM.contDiff.comp hF.sm) (hF.cpt.comp_left ofReal_zero) (by simp [hF.zero])
  obtain ⟨J, hJb, hJ2⟩ := hC M (SmulNormSq φ) 0 hM fun x => ⟨fun γ g hγ => by rw [Lp_apply, Lp_apply, hφ.1 γ g hγ],
    fun y g => by rw [Lp_apply', Lp_apply', hcc, norm_mul, hη.abs, one_mul]; simp⟩
  refine ⟨2 * (C * ‖SmulNormSq φ‖ * Real.exp (-C * ln M)),
    c * Real.exp (n * ln M) * (∫ x, F x) * (per 0 fun g => φ g * conj (φ g)).re, ?_, ?_⟩
  · intro hφ0 hA
    obtain ⟨B, hB⟩ := hsl k n hn
    obtain ⟨u, hu⟩ := (hchar k).2 η hη
    have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    have := (hB (u / n) ‖φ‖ φ φ.continuous.measurable hφ.1 (fun g => φ.norm_coe_le_norm g) (fun x g => by
      rw [hcc, hu]; congr 1; congr 1; push_cast; field_simp)).2.2.2.2 φ.continuous
      (fun h => hφ0 (BoundedContinuousFunction.ext fun g => congrFun h g))
    exact mul_pos (mul_pos (mul_pos hc (Real.exp_pos _)) hA) this
  · intro σ hσ _hσ2
    have hs : 1 < ((σ : ℂ)).re := by simpa using hσ
    obtain ⟨hI, hEq⟩ := hJ2 σ hs
    simp only [Gc_eq] at hI hEq
    rw [Iq_eq_ofReal_setIntegral hb hbox hsa (hom k n) hchE hn φ hφ M hM.2.1 F hF σ hI]
    have hR : (∫ g in {g | lnd g < 0}, S M F g * ‖φ g‖ ^ 2 * Real.exp (σ * lnd g) ∂qm k n n) =
        (J σ).re + c * Real.exp (n * ln M) * (∫ x, F x) * (per 0 fun g => φ g * conj (φ g)).re / (σ - 1) := by
      rw [integral_complex_ofReal, per_Lp, integral_complex_ofReal] at hEq
      have := congrArg Complex.re hEq
      rw [ofReal_re, re_calc] at this
      exact this
    rw [hR]
    have hb1 := hJb σ (by simp; linarith)
    simp only [ofReal_re] at hb1
    have hre := abs_re_le_norm (J σ)
    set B := C * ‖SmulNormSq φ‖ * Real.exp (-C * ln M)
    have h1σ : 1 / σ < 1 := by rw [div_lt_one (by linarith)]; exact hσ
    have h0σ : 0 < 1 / σ := by positivity
    have hB0 : 0 ≤ B := by
      by_contra hneg
      have : B * (1 + 1 / σ) < 0 := mul_neg_of_neg_of_pos (not_le.1 hneg) (by linarith)
      linarith [norm_nonneg (J σ)]
    have h2B : B * (1 + 1 / σ) ≤ 2 * B := by
      have := mul_le_of_le_one_right hB0 h1σ.le
      linarith [mul_add B 1 (1 / σ), mul_one B]
    have hK : |(J σ).re| ≤ 2 * B := by linarith
    rw [abs_le] at hK
    exact ⟨ENNReal.ofReal_le_ofReal (by linarith), ENNReal.ofReal_le_ofReal (by linarith)⟩

end GeneralLinearForms.Proofs₂.JacquetShalikaSmallDeterminant
